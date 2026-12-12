package osc7501

import (
	"bytes"
	"encoding/base64"
	"fmt"
	"strconv"
	"strings"
)

// IsQuery reports whether params, the bytes after "7501;", are a
// feature-detection query. Answer it with [Support.Encode].
func IsQuery(params []byte) bool {
	return string(trimSpace(params)) == "?"
}

// Parse reads params, the bytes after "7501;" and before ST, the way the
// specification tells a terminal to.
//
// A malformed pair or an unknown key is skipped, and a repeated key keeps
// its last value. Kind outside state=blocked, progress outside
// state=working or state=blocked, an unknown kind, a progress that is not an
// integer from 0 to 100 and an app with characters outside its set are
// treated as absent.
//
// The whole report is discarded, with an error wrapping [ErrInvalid], when
// state is missing or unknown, id does not match the grammar, a limit is
// exceeded, base64 fails to decode, or decoded text contains a control
// character or is not valid UTF-8. The specification only says the text is
// UTF-8, so rejecting invalid UTF-8 is this package's choice.
func Parse(params []byte) (Report, error) {
	if len(introducer)+len(params)+1 > MaxSequence {
		return Report{}, fmt.Errorf("%w: sequence exceeds %d bytes", ErrInvalid, MaxSequence)
	}

	var (
		state, kind, progress, title, msg string
		id                                *string
		r                                 Report
	)
	for pair := range bytes.SplitSeq(params, []byte(":")) {
		k, v, ok := bytes.Cut(pair, []byte("="))
		if !ok {
			continue
		}
		k, v = trimSpace(k), trimSpace(v)
		if !isKey(k) {
			continue
		}
		if !isValue(v) {
			// Skipping a bad id would leave the report addressed to Root,
			// which the specification forbids.
			if string(k) == "id" {
				return Report{}, fmt.Errorf("%w: id %q", ErrInvalid, v)
			}
			continue
		}
		if len(k) > MaxKey {
			return Report{}, fmt.Errorf("%w: key exceeds %d bytes", ErrInvalid, MaxKey)
		}
		switch string(k) {
		case "state":
			state = string(v)
		case "id":
			s := string(v)
			id = &s
		case "kind":
			kind = string(v)
		case "progress":
			progress = string(v)
		case "app":
			if len(v) > MaxApp {
				return Report{}, fmt.Errorf("%w: app exceeds %d bytes", ErrInvalid, MaxApp)
			}
			r.App = ""
			if isApp(v) {
				r.App = string(v)
			}
		case "title":
			if len(v) > MaxTitleEncoded {
				return Report{}, fmt.Errorf("%w: title exceeds %d encoded bytes", ErrInvalid, MaxTitleEncoded)
			}
			title = string(v)
		case "msg":
			if len(v) > MaxMsgEncoded {
				return Report{}, fmt.Errorf("%w: msg exceeds %d encoded bytes", ErrInvalid, MaxMsgEncoded)
			}
			msg = string(v)
		}
	}

	r.State = State(state)
	if !r.State.known() {
		return Report{}, fmt.Errorf("%w: missing or unknown state %q", ErrInvalid, state)
	}
	if id != nil {
		// "id=" fails the grammar, so it is discarded rather than read as Root.
		if r.ID = ID(*id); r.ID == Root || !r.ID.Valid() {
			return Report{}, fmt.Errorf("%w: id %q", ErrInvalid, *id)
		}
	}
	var err error
	if r.Title, err = decodeText("title", title, MaxTitleDecoded); err != nil {
		return Report{}, err
	}
	if r.Msg, err = decodeText("msg", msg, MaxMsgDecoded); err != nil {
		return Report{}, err
	}
	if k := Kind(kind); r.State == Blocked && k.known() {
		r.Kind = k
	}
	if r.State.takesProgress() {
		if n, ok := parsePercent(progress); ok {
			r.Progress = Percent(n)
		}
	}
	return r, nil
}

// Support is what a terminal accepts, as listed in its detection reply.
type Support struct {
	States []State
	Kinds  []Kind
}

// DefaultSupport is what a reply without states or kinds means. The
// specification fixes these lists for every later revision.
func DefaultSupport() Support {
	return Support{
		States: []State{Idle, Working, Done, Blocked, Error},
		Kinds:  []Kind{Permission, Question, Auth},
	}
}

// Encode returns the detection reply, terminated with ESC \. Empty lists are
// left out, which tells the program the defaults apply.
func (s Support) Encode() []byte {
	b := []byte(introducer + "?")
	if len(s.States) > 0 {
		b = append(b, ":states="...)
		b = append(b, join(s.States)...)
	}
	if len(s.Kinds) > 0 {
		b = append(b, ":kinds="...)
		b = append(b, join(s.Kinds)...)
	}
	return append(b, terminator...)
}

// ParseReply reads params, the bytes after "7501;" in a detection reply.
// It returns false when params are not a reply. Unknown pairs are ignored.
// An empty list means the defaults, matching [Support.Encode]. The
// specification does not define it.
func ParseReply(params []byte) (Support, bool) {
	fields := bytes.Split(params, []byte(":"))
	if string(trimSpace(fields[0])) != "?" {
		return Support{}, false
	}
	s := DefaultSupport()
	for _, pair := range fields[1:] {
		k, v, ok := bytes.Cut(pair, []byte("="))
		if !ok {
			continue
		}
		switch string(trimSpace(k)) {
		case "states":
			if l := split[State](v); len(l) > 0 {
				s.States = l
			}
		case "kinds":
			if l := split[Kind](v); len(l) > 0 {
				s.Kinds = l
			}
		}
	}
	return s, true
}

func decodeText(key, v string, maxDecoded int) (string, error) {
	if v == "" {
		return "", nil
	}
	enc := base64.RawStdEncoding
	if len(v)%4 == 0 {
		enc = base64.StdEncoding
	}
	b, err := enc.DecodeString(v)
	if err != nil {
		return "", fmt.Errorf("%w: %s is not base64: %v", ErrInvalid, key, err)
	}
	if err := checkText(key, string(b), maxDecoded); err != nil {
		return "", err
	}
	return string(b), nil
}

func parsePercent(v string) (int, bool) {
	if v == "" || len(v) > 3 {
		return 0, false
	}
	for i := 0; i < len(v); i++ {
		if v[i] < '0' || v[i] > '9' {
			return 0, false
		}
	}
	n, _ := strconv.Atoi(v)
	return n, n <= 100
}

func isKey(k []byte) bool {
	if len(k) == 0 {
		return false
	}
	for _, c := range k {
		if c < 'a' || c > 'z' {
			return false
		}
	}
	return true
}

func trimSpace(b []byte) []byte { return bytes.Trim(b, " \t") }

func join[T ~string](vs []T) string {
	ss := make([]string, len(vs))
	for i, v := range vs {
		ss[i] = string(v)
	}
	return strings.Join(ss, ",")
}

func split[T ~string](v []byte) []T {
	var out []T
	for f := range bytes.SplitSeq(v, []byte(",")) {
		if f = trimSpace(f); len(f) > 0 {
			out = append(out, T(f))
		}
	}
	return out
}
