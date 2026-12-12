package osc7501

import (
	"encoding/base64"
	"fmt"
	"io"
	"unicode/utf8"
)

const (
	introducer = "\x1b]7501;"
	terminator = "\x1b\\"
)

// Query is the feature-detection query, OSC 7501 ; ? ST.
var Query = []byte(introducer + "?" + terminator)

// Encode returns the full escape sequence for r, terminated with ESC \.
// It rejects anything a terminal would discard or ignore, so a report that
// encodes is applied as written.
func Encode(r Report) ([]byte, error) {
	if !r.State.known() {
		return nil, fmt.Errorf("%w: unknown state %q", ErrInvalid, r.State)
	}
	if !r.ID.Valid() {
		return nil, fmt.Errorf("%w: id %q", ErrInvalid, r.ID)
	}
	if r.Kind != "" {
		if r.State != Blocked {
			return nil, fmt.Errorf("%w: kind is only valid with state=blocked", ErrInvalid)
		}
		if !r.Kind.known() {
			return nil, fmt.Errorf("%w: unknown kind %q", ErrInvalid, r.Kind)
		}
	}
	pct, hasProgress := r.Progress.Value()
	if hasProgress && !r.State.takesProgress() {
		return nil, fmt.Errorf("%w: progress is only valid with state=working or state=blocked", ErrInvalid)
	}
	if r.App != "" && !isApp(r.App) {
		return nil, fmt.Errorf("%w: app %q", ErrInvalid, r.App)
	}
	if err := checkText("title", r.Title, MaxTitleDecoded); err != nil {
		return nil, err
	}
	if err := checkText("msg", r.Msg, MaxMsgDecoded); err != nil {
		return nil, err
	}

	b := append([]byte(introducer), "state="...)
	b = append(b, r.State...)
	pair := func(k, v string) {
		b = append(b, ':')
		b = append(b, k...)
		b = append(b, '=')
		b = append(b, v...)
	}
	if r.ID != Root {
		pair("id", string(r.ID))
	}
	if r.Kind != "" {
		pair("kind", string(r.Kind))
	}
	if hasProgress {
		pair("progress", fmt.Sprint(pct))
	}
	if r.App != "" {
		pair("app", r.App)
	}
	if r.Title != "" {
		pair("title", base64.StdEncoding.EncodeToString([]byte(r.Title)))
	}
	if r.Msg != "" {
		pair("msg", base64.StdEncoding.EncodeToString([]byte(r.Msg)))
	}
	b = append(b, terminator...)
	if len(b) > MaxSequence {
		return nil, fmt.Errorf("%w: sequence is %d bytes, limit %d", ErrInvalid, len(b), MaxSequence)
	}
	return b, nil
}

// Write encodes r and writes it to w in a single Write call.
func Write(w io.Writer, r Report) error {
	b, err := Encode(r)
	if err != nil {
		return err
	}
	_, err = w.Write(b)
	return err
}

func checkText(key, s string, maxDecoded int) error {
	if len(s) > maxDecoded {
		return fmt.Errorf("%w: %s is %d bytes, limit %d", ErrInvalid, key, len(s), maxDecoded)
	}
	if !utf8.ValidString(s) {
		return fmt.Errorf("%w: %s is not valid UTF-8", ErrInvalid, key)
	}
	for _, r := range s {
		if isControl(r) {
			return fmt.Errorf("%w: %s contains control character %U", ErrInvalid, key, r)
		}
	}
	return nil
}

func isValue[T string | []byte](v T) bool {
	for i := 0; i < len(v); i++ {
		if !isValueByte(v[i]) {
			return false
		}
	}
	return true
}

// isApp reports whether v matches the app set, [A-Za-z0-9_.+-]{1,32}. It is
// narrower than the value set, which also has "/", "," and "=".
func isApp[T string | []byte](v T) bool {
	if len(v) == 0 || len(v) > MaxApp {
		return false
	}
	for i := 0; i < len(v); i++ {
		if !isSegmentByte(v[i]) {
			return false
		}
	}
	return true
}
