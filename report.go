// Package osc7501 implements the Program Status Protocol (OSC 7501),
// revision 0.4 (2026-10-10):
// https://www.superlogical.com/rex/docs/build/program-status
//
// Programs use [Encode], [Write] and [Detect] to report their state.
// Terminals use [Parse], [IsQuery], [Support.Encode] and [Store] to read
// reports and keep the records.
package osc7501

import (
	"errors"
	"strings"
)

// ErrInvalid is wrapped by errors from [Encode] and [Parse] for a report that
// cannot be encoded or that a terminal must discard.
var ErrInvalid = errors.New("osc7501: invalid report")

// Limits from the "Limits" section of the specification.
const (
	MaxSequence     = 4096
	MaxKey          = 16
	MaxMsgEncoded   = 2732
	MaxMsgDecoded   = 2048
	MaxTitleEncoded = 256
	MaxTitleDecoded = 192
	MaxApp          = 32
	MaxID           = 128
	MaxSegment      = 32
	MaxDepth        = 8
	DefaultRecords  = 256
	MinRecords      = 64
)

// State is the value of the state key. [Clear] is an action, not a state.
type State string

const (
	Idle    State = "idle"
	Working State = "working"
	Done    State = "done"
	Blocked State = "blocked"
	Error   State = "error"
	Clear   State = "clear"
)

func (s State) known() bool {
	switch s {
	case Idle, Working, Done, Blocked, Error, Clear:
		return true
	}
	return false
}

func (s State) takesProgress() bool { return s == Working || s == Blocked }

// Kind says why a [Blocked] program waits on the user.
type Kind string

const (
	Permission Kind = "permission"
	Question   Kind = "question"
	Auth       Kind = "auth"
)

func (k Kind) known() bool {
	switch k {
	case Permission, Question, Auth:
		return true
	}
	return false
}

// Progress is a percentage from 0 to 100. The zero value is indeterminate.
type Progress struct {
	pct uint8
	set bool
}

// Percent returns a determinate progress, clamping n to 0..100.
func Percent(n int) Progress {
	return Progress{pct: uint8(min(max(n, 0), 100)), set: true}
}

// Value returns the percentage, and false when progress is indeterminate.
func (p Progress) Value() (int, bool) { return int(p.pct), p.set }

// ID addresses a record. [Root] is the record a report without id updates.
type ID string

const Root ID = ""

// Valid reports whether id is Root or matches the id grammar and limits.
func (id ID) Valid() bool {
	if id == Root {
		return true
	}
	if len(id) > MaxID {
		return false
	}
	segs := strings.Split(string(id), "/")
	if len(segs) > MaxDepth {
		return false
	}
	for _, seg := range segs {
		if len(seg) == 0 || len(seg) > MaxSegment {
			return false
		}
		for i := 0; i < len(seg); i++ {
			if !isSegmentByte(seg[i]) {
				return false
			}
		}
	}
	return true
}

// Parent returns the nearest ancestor of id, and false for Root.
func (id ID) Parent() (ID, bool) {
	if id == Root {
		return Root, false
	}
	i := strings.LastIndexByte(string(id), '/')
	if i < 0 {
		return Root, true
	}
	return id[:i], true
}

// Contains reports whether other is id itself or a record beneath it.
func (id ID) Contains(other ID) bool {
	if id == Root || id == other {
		return true
	}
	return strings.HasPrefix(string(other), string(id)+"/")
}

// Report is one OSC 7501 report. Title and Msg hold decoded text.
type Report struct {
	State    State
	ID       ID
	Kind     Kind
	Progress Progress
	App      string
	Title    string
	Msg      string
}

func isSegmentByte(c byte) bool {
	return isAlnum(c) || c == '_' || c == '.' || c == '+' || c == '-'
}

func isValueByte(c byte) bool {
	return isAlnum(c) || strings.IndexByte("_.,+/=-", c) >= 0
}

func isAlnum(c byte) bool {
	return 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' || '0' <= c && c <= '9'
}

func isControl(r rune) bool {
	return r < 0x20 || r == 0x7f || 0x80 <= r && r <= 0x9f
}
