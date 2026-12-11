//go:build darwin || linux

package osc7501

import (
	"context"
	"io"
	"syscall"
	"time"
	"unsafe"
)

// selectSlice bounds each select(2) so that a cancel without a deadline is
// noticed within this long.
const selectSlice = 50 * time.Millisecond

// selectReader returns a reader that waits in select(2) before each read,
// for files Go cannot poll: os.Stdin, and on macOS also /dev/tty. A read
// starts only once a byte is there, so none is left pending when ctx ends.
func selectReader(ctx context.Context, rw io.Reader) (io.ByteReader, bool) {
	f, ok := rw.(interface{ Fd() uintptr })
	if !ok {
		return nil, false
	}
	fd := int(f.Fd())
	if fd < 0 || fd >= fdSetSize {
		return nil, false
	}
	return &selectByteReader{ctx: ctx, fd: fd, r: byteReader{rw}}, true
}

// FdSet.Bits holds int32 on macOS and int64 on Linux.
const (
	fdBits    = int(unsafe.Sizeof(syscall.FdSet{}.Bits[0])) * 8
	fdSetSize = len(syscall.FdSet{}.Bits) * fdBits
)

type selectByteReader struct {
	ctx context.Context
	fd  int
	r   byteReader
}

func (s *selectByteReader) ReadByte() (byte, error) {
	for {
		if err := s.ctx.Err(); err != nil {
			return 0, err
		}
		wait := selectSlice
		if dl, ok := s.ctx.Deadline(); ok {
			wait = min(wait, max(time.Until(dl), 0))
		}
		var set syscall.FdSet
		set.Bits[s.fd/fdBits] |= 1 << (s.fd % fdBits)
		tv := syscall.NsecToTimeval(wait.Nanoseconds())
		switch err := sysSelect(s.fd+1, &set, &tv); err {
		case nil:
		case syscall.EINTR:
			continue
		default:
			return 0, err
		}
		if set.Bits[s.fd/fdBits]&(1<<(s.fd%fdBits)) != 0 {
			return s.r.ReadByte()
		}
	}
}
