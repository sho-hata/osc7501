package osc7501

import (
	"bytes"
	"context"
	"errors"
	"io"
	"time"
)

// ErrUnsupported means the terminal answered primary device attributes
// without answering the OSC 7501 query first.
var ErrUnsupported = errors.New("osc7501: terminal does not support program status")

// Detect writes [Query] followed by CSI c (primary device attributes) to rw,
// then reads until the device attributes reply arrives, so that reply does
// not show up in the program's later input. Every terminal answers CSI c.
// Without an OSC 7501 reply before it, Detect returns [ErrUnsupported].
//
// rw is normally the controlling terminal in raw mode; putting it there is
// the caller's job. Bytes that are neither reply are discarded.
//
// When ctx ends first, Detect returns ctx.Err(), unless the replies had
// already been read. No read is left pending in these cases:
//
//   - rw supports SetReadDeadline, as files Go can poll do (pipes, and ttys
//     on Linux). Detect sets a deadline to stop the read, waits for it to
//     return, and clears the deadline again.
//   - On macOS and Linux, rw has Fd, as every *os.File does. This covers
//     os.Stdin, and on macOS /dev/tty, which report [os.ErrNoDeadline].
//     Detect waits in select(2) and reads only once a byte has arrived.
//
// Otherwise the read stays blocked and consumes the next bytes that arrive.
func Detect(ctx context.Context, rw io.ReadWriter) (Support, error) {
	if _, err := rw.Write(append(Query[:len(Query):len(Query)], "\x1b[c"...)); err != nil {
		return Support{}, err
	}
	d, hasDeadline := rw.(interface{ SetReadDeadline(time.Time) error })
	if !hasDeadline || d.SetReadDeadline(time.Time{}) != nil {
		if r, ok := selectReader(ctx, rw); ok {
			return readReplies(&pushback{r: r})
		}
		hasDeadline = false
	}
	type result struct {
		s   Support
		err error
	}
	done := make(chan result, 1)
	go func() {
		s, err := readReplies(&pushback{r: byteReader{rw}})
		done <- result{s, err}
	}()
	select {
	case res := <-done:
		return res.s, res.err
	case <-ctx.Done():
	}
	// select picks at random when both are ready; prefer replies already read.
	select {
	case res := <-done:
		return res.s, res.err
	default:
	}
	if !hasDeadline || d.SetReadDeadline(time.Now()) != nil {
		return Support{}, ctx.Err()
	}
	res := <-done
	_ = d.SetReadDeadline(time.Time{})
	if res.err == nil || errors.Is(res.err, ErrUnsupported) {
		return res.s, res.err
	}
	return Support{}, ctx.Err()
}

func readReplies(r *pushback) (Support, error) {
	var support *Support
	for {
		b, err := r.ReadByte()
		if err != nil {
			return Support{}, err
		}
		if b != 0x1b {
			continue
		}
		if b, err = r.ReadByte(); err != nil {
			return Support{}, err
		}
		switch b {
		case 0x1b:
			r.unread(b) // the first ESC was stray; this one may start a reply
		case ']':
			payload, ok, err := readOSC(r)
			if err != nil {
				return Support{}, err
			}
			if !ok {
				continue
			}
			if params, ok := bytes.CutPrefix(payload, []byte("7501;")); ok {
				if s, ok := ParseReply(params); ok {
					support = &s
				}
			}
		case '[':
			params, final, ok, err := readCSI(r)
			if err != nil {
				return Support{}, err
			}
			if ok && final == 'c' && bytes.HasPrefix(params, []byte("?")) {
				if support == nil {
					return Support{}, ErrUnsupported
				}
				return *support, nil
			}
		}
	}
}

// readOSC reads up to BEL or ESC \ and returns what came before it. An ESC
// followed by anything else aborts the OSC: ok is false and both bytes are
// put back, so they are read again as the start of a new sequence.
func readOSC(r *pushback) (payload []byte, ok bool, err error) {
	var buf []byte
	for {
		b, err := r.ReadByte()
		if err != nil {
			return nil, false, err
		}
		switch {
		case b == 0x07:
			return buf, true, nil
		case b == 0x1b:
			if b, err = r.ReadByte(); err != nil {
				return nil, false, err
			}
			if b == '\\' {
				return buf, true, nil
			}
			r.unread(b)
			r.unread(0x1b)
			return nil, false, nil
		case len(buf) < MaxSequence:
			buf = append(buf, b)
		}
	}
}

// readCSI reads parameter and intermediate bytes up to the final byte. An
// ESC aborts the CSI: ok is false and the ESC is put back.
func readCSI(r *pushback) (params []byte, final byte, ok bool, err error) {
	for {
		b, err := r.ReadByte()
		if err != nil {
			return nil, 0, false, err
		}
		if b == 0x1b {
			r.unread(b)
			return nil, 0, false, nil
		}
		if 0x40 <= b && b <= 0x7e {
			return params, b, true, nil
		}
		if len(params) < MaxSequence {
			params = append(params, b)
		}
	}
}

// pushback lets the parser put back bytes it has already read.
type pushback struct {
	r     io.ByteReader
	stack []byte
}

func (p *pushback) ReadByte() (byte, error) {
	if n := len(p.stack); n > 0 {
		b := p.stack[n-1]
		p.stack = p.stack[:n-1]
		return b, nil
	}
	return p.r.ReadByte()
}

func (p *pushback) unread(b byte) { p.stack = append(p.stack, b) }

// byteReader reads one byte per call, so nothing after the replies is
// taken from the terminal.
type byteReader struct{ r io.Reader }

func (b byteReader) ReadByte() (byte, error) {
	var buf [1]byte
	_, err := io.ReadFull(b.r, buf[:])
	return buf[0], err
}
