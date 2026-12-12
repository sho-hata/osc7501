package osc7501

import (
	"bytes"
	"context"
	"errors"
	"io"
	"os"
	"strings"
	"testing"
	"time"
)

func params(t *testing.T, seq []byte) []byte {
	t.Helper()
	p, ok := bytes.CutPrefix(seq, []byte(introducer))
	if !ok {
		t.Fatalf("sequence %q lacks introducer", seq)
	}
	p, ok = bytes.CutSuffix(p, []byte(terminator))
	if !ok {
		t.Fatalf("sequence %q lacks ST", seq)
	}
	return p
}

func TestEncodeParseRoundTrip(t *testing.T) {
	in := Report{
		State: Blocked, ID: "build/test", Kind: Permission, Progress: Percent(40),
		App: "terraform", Title: "Deploy → prod", Msg: "Apply 3 changes?",
	}
	seq, err := Encode(in)
	if err != nil {
		t.Fatal(err)
	}
	got, err := Parse(params(t, seq))
	if err != nil {
		t.Fatal(err)
	}
	if got != in {
		t.Fatalf("round trip\n got %+v\nwant %+v", got, in)
	}
}

func TestEncodeRejectsWhatTerminalsWouldDrop(t *testing.T) {
	for name, r := range map[string]Report{
		"unknown state":      {State: "running"},
		"kind with working":  {State: Working, Kind: Question},
		"unknown kind":       {State: Blocked, Kind: "sudo"},
		"progress with done": {State: Done, Progress: Percent(100)},
		"bad id":             {State: Done, ID: "a//b"},
		"deep id":            {State: Done, ID: "1/2/3/4/5/6/7/8/9"},
		"app charset":        {State: Done, App: "my app"},
		"app with value set": {State: Done, App: "a/b"},
		"newline in msg":     {State: Done, Msg: "a\nb"},
		"C1 in title":        {State: Done, Title: "a\u0085b"},
		"msg too long":       {State: Done, Msg: strings.Repeat("x", MaxMsgDecoded+1)},
	} {
		if _, err := Encode(r); !errors.Is(err, ErrInvalid) {
			t.Errorf("%s: err = %v, want ErrInvalid", name, err)
		}
	}
}

func TestParseLenientRules(t *testing.T) {
	for _, tc := range []struct {
		name, in string
		want     Report
	}{
		{"spec example", "state=blocked:kind=permission:app=terraform:msg=QXBwbHk=",
			Report{State: Blocked, Kind: Permission, App: "terraform", Msg: "Apply"}},
		{"whitespace", " state = working : progress = 7 ", Report{State: Working, Progress: Percent(7)}},
		{"malformed pairs skipped", "junk:state=done:APP=x:app=a b:id", Report{State: Done}},
		{"unknown key ignored", "state=idle:color=red", Report{State: Idle}},
		{"app outside its set absent", "state=done:app=a/b", Report{State: Done}},
		{"last app outside its set absent", "state=done:app=ok:app=a=b", Report{State: Done}},
		{"last value wins", "state=working:state=done", Report{State: Done}},
		{"kind ignored unless blocked", "state=working:kind=auth", Report{State: Working}},
		{"unknown kind absent", "state=blocked:kind=sudo", Report{State: Blocked}},
		{"progress ignored on done", "state=done:progress=50", Report{State: Done}},
		{"progress over 100 absent", "state=working:progress=101", Report{State: Working}},
		{"progress non-integer absent", "state=working:progress=5.5", Report{State: Working}},
		{"unpadded base64", "state=done:title=QQ", Report{State: Done, Title: "A"}},
		{"clear with id", "state=clear:id=a/b", Report{State: Clear, ID: "a/b"}},
	} {
		got, err := Parse([]byte(tc.in))
		if err != nil {
			t.Errorf("%s: %v", tc.name, err)
			continue
		}
		if got != tc.want {
			t.Errorf("%s:\n got %+v\nwant %+v", tc.name, got, tc.want)
		}
	}
}

func TestParseDiscardsWholeReport(t *testing.T) {
	for name, in := range map[string]string{
		"missing state":       "app=cargo",
		"unknown state":       "state=paused:app=cargo",
		"invalid id":          "state=done:id=a//b",
		"empty id":            "state=done:id=",
		"id outside charset":  "state=done:id=job@1",
		"key too long":        "state=done:abcdefghijklmnopq=1",
		"app too long":        "state=done:app=" + strings.Repeat("a", MaxApp+1),
		"bad base64":          "state=done:msg=Q",
		"control char in msg": "state=done:msg=YQpi",
		"sequence too long":   "state=done:x=" + strings.Repeat("a", MaxSequence),
	} {
		if _, err := Parse([]byte(in)); !errors.Is(err, ErrInvalid) {
			t.Errorf("%s: err = %v, want ErrInvalid", name, err)
		}
	}
}

func TestDetectionReply(t *testing.T) {
	if !IsQuery(params(t, Query)) {
		t.Fatal("Query is not recognized by IsQuery")
	}
	got, ok := ParseReply(params(t, Support{States: []State{Idle, Done}}.Encode()))
	if !ok {
		t.Fatal("reply not recognized")
	}
	if strings.Join(toStrings(got.States), ",") != "idle,done" {
		t.Errorf("states = %v", got.States)
	}
	if strings.Join(toStrings(got.Kinds), ",") != "permission,question,auth" {
		t.Errorf("kinds without list = %v, want defaults", got.Kinds)
	}
	empty, _ := ParseReply([]byte("?:states=:kinds="))
	if len(empty.States) != 5 || len(empty.Kinds) != 3 {
		t.Errorf("empty lists = %+v, want defaults as Encode implies", empty)
	}
	if _, ok := ParseReply([]byte("state=done")); ok {
		t.Error("a report was accepted as a reply")
	}
}

func TestStore(t *testing.T) {
	s := NewStore(0)
	apply := func(in string) {
		t.Helper()
		r, err := Parse([]byte(in))
		if err != nil {
			t.Fatal(err)
		}
		s.Apply(r)
	}
	ids := func() string {
		var out []string
		for _, r := range s.Records() {
			out = append(out, string(r.ID)+"="+string(r.State))
		}
		return strings.Join(out, " ")
	}

	apply("state=working:app=deploy")
	apply("state=working:id=us/east")
	apply("state=done:id=us/west")
	apply("state=error:id=eu")
	if r, _ := s.Get("us/east"); r.App != "deploy" {
		t.Errorf("inherited app = %q, want deploy", r.App)
	}

	apply("state=working:id=us/east:title=QQ")
	if r, _ := s.Get("us/east"); r.Title != "A" || r.App != "deploy" {
		t.Errorf("replace = %+v", r)
	}

	apply("state=clear:id=us")
	if got := ids(); got != "=working eu=error" {
		t.Errorf("after clear us: %s", got)
	}

	apply("state=blocked:id=us")
	s.EndActive()
	if got := ids(); got != "eu=error" {
		t.Errorf("after EndActive: %s", got)
	}

	apply("state=clear")
	if got := ids(); got != "" {
		t.Errorf("after clear all: %s", got)
	}
}

func TestStoreEvictsLeastRecentlyUpdated(t *testing.T) {
	s := NewStore(MinRecords)
	for i := range MinRecords {
		s.Apply(Report{State: Idle, ID: ID(rune('A'+i%26)) + ID(strings.Repeat("x", i/26))})
	}
	s.Apply(Report{State: Done, ID: "A"})
	s.Apply(Report{State: Done, ID: "new"})
	if len(s.Records()) != MinRecords {
		t.Fatalf("records = %d, want %d", len(s.Records()), MinRecords)
	}
	if _, ok := s.Get("A"); !ok {
		t.Error("recently updated A was evicted")
	}
	if _, ok := s.Get("B"); ok {
		t.Error("least recently updated B survived")
	}
}

type fakeTTY struct {
	io.Reader
	written bytes.Buffer
}

func (f *fakeTTY) Write(p []byte) (int, error) { return f.written.Write(p) }

func TestDetect(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()

	tty := &fakeTTY{Reader: strings.NewReader("x\x1b]7501;?:kinds=auth\x07\x1b[?62;22cKEY")}
	got, err := Detect(ctx, tty)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(tty.written.Bytes(), append(bytes.Clone(Query), "\x1b[c"...)) {
		t.Errorf("wrote %q", tty.written.Bytes())
	}
	if len(got.Kinds) != 1 || got.Kinds[0] != Auth || len(got.States) != 5 {
		t.Errorf("support = %+v", got)
	}
	rest, _ := io.ReadAll(tty.Reader)
	if string(rest) != "KEY" {
		t.Errorf("Detect consumed input after the replies; left %q", rest)
	}

	tty = &fakeTTY{Reader: strings.NewReader("\x1b[?1;2c")}
	if _, err := Detect(ctx, tty); !errors.Is(err, ErrUnsupported) {
		t.Errorf("err = %v, want ErrUnsupported", err)
	}
}

func TestDetectHonoursContext(t *testing.T) {
	r, w := io.Pipe()
	defer w.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel()
	if _, err := Detect(ctx, &fakeTTY{Reader: r}); !errors.Is(err, context.DeadlineExceeded) {
		t.Errorf("err = %v, want DeadlineExceeded", err)
	}
}

func toStrings[T ~string](vs []T) []string {
	out := make([]string, len(vs))
	for i, v := range vs {
		out[i] = string(v)
	}
	return out
}

func TestDetectStrayEscape(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	for name, tc := range map[string]struct {
		in   string
		want error
	}{
		"before CSI":     {"\x1b\x1b[?62;22c", ErrUnsupported},
		"before OSC":     {"\x1b\x1b]7501;?\x07\x1b[?62c", nil},
		"inside OSC":     {"\x1b]junk\x1b\x1b]7501;?\x07\x1b[?62c", nil},
		"aborts the OSC": {"\x1b]junk\x1b[?62c", ErrUnsupported},
	} {
		if _, err := Detect(ctx, &fakeTTY{Reader: strings.NewReader(tc.in)}); err != tc.want {
			t.Errorf("%s: err = %v, want %v", name, err, tc.want)
		}
	}
}

// pipeTTY reads from an os.Pipe, which supports read deadlines.
type pipeTTY struct {
	*os.File
	written bytes.Buffer
}

func (p *pipeTTY) Write(b []byte) (int, error) { return p.written.Write(b) }

func TestDetectClearsDeadlineAfterTimeout(t *testing.T) {
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	defer r.Close()
	defer w.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel()
	if _, err := Detect(ctx, &pipeTTY{File: r}); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("err = %v, want DeadlineExceeded", err)
	}
	if _, err := w.Write([]byte("KEY")); err != nil {
		t.Fatal(err)
	}
	buf := make([]byte, 3)
	if _, err := io.ReadFull(r, buf); err != nil || string(buf) != "KEY" {
		t.Errorf("read after Detect = %q, %v; want the key, unconsumed", buf, err)
	}
}

// deadlineTTY never blocks, so SetReadDeadline cannot interrupt a read; it
// records the last deadline set.
type deadlineTTY struct {
	fakeTTY
	deadline time.Time
	err      error
}

func (d *deadlineTTY) SetReadDeadline(t time.Time) error { d.deadline = t; return d.err }

func TestDetectPrefersRepliesAlreadyRead(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	for range 200 {
		tty := &deadlineTTY{fakeTTY: fakeTTY{Reader: strings.NewReader("\x1b]7501;?\x07\x1b[?62c")}}
		if _, err := Detect(ctx, tty); err != nil {
			t.Fatalf("err = %v, want the reply that was read", err)
		}
		if !tty.deadline.IsZero() {
			t.Fatalf("deadline left at %v", tty.deadline)
		}
	}
}

func TestDetectReturnsWhenDeadlineUnsupported(t *testing.T) {
	r, w := io.Pipe()
	defer w.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel()
	tty := &deadlineTTY{fakeTTY: fakeTTY{Reader: r}, err: os.ErrNoDeadline}
	if _, err := Detect(ctx, tty); !errors.Is(err, context.DeadlineExceeded) {
		t.Errorf("err = %v, want DeadlineExceeded", err)
	}
}
