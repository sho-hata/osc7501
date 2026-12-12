// Package difftest compares the Go implementation with the Lean model in
// lean/. The tests are skipped unless OSC7501_ORACLE names the built oracle:
//
//	(cd lean && lake build)
//	OSC7501_ORACLE=$PWD/lean/.lake/build/bin/oracle go test ./lean/difftest
package difftest

import (
	"bufio"
	"bytes"
	"encoding/base64"
	"encoding/hex"
	"fmt"
	"io"
	"math/rand"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/sho-hata/osc7501"
)

type oracle struct {
	in  io.Writer
	out *bufio.Reader
}

func start(t testing.TB) *oracle {
	t.Helper()
	path := os.Getenv("OSC7501_ORACLE")
	if path == "" {
		t.Skip("OSC7501_ORACLE is not set")
	}
	cmd := exec.Command(path)
	cmd.Stderr = os.Stderr
	in, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		in.Close()
		if err := cmd.Wait(); err != nil {
			t.Errorf("oracle: %v", err)
		}
	})
	return &oracle{in: in, out: bufio.NewReader(out)}
}

func (o *oracle) ask(t testing.TB, format string, args ...any) string {
	t.Helper()
	if _, err := fmt.Fprintf(o.in, format+"\n", args...); err != nil {
		t.Fatal(err)
	}
	line, err := o.out.ReadString('\n')
	if err != nil {
		t.Fatalf("oracle gave no answer to %q: %v", fmt.Sprintf(format, args...), err)
	}
	return strings.TrimSuffix(line, "\n")
}

func enc(s string) string {
	if s == "" {
		return "-"
	}
	return hex.EncodeToString([]byte(s))
}

func orDash(s string) string {
	if s == "" {
		return "-"
	}
	return s
}

func percent(p osc7501.Progress) string {
	if n, ok := p.Value(); ok {
		return fmt.Sprint(n)
	}
	return "-"
}

func bit(b bool) string {
	if b {
		return "1"
	}
	return "0"
}

func render(s *osc7501.Store) string {
	var b strings.Builder
	for _, r := range s.Records() {
		fmt.Fprintf(&b, "%s,%s,%s,%s,%s,%s,%s;", enc(string(r.ID)), r.State,
			orDash(string(r.Kind)), percent(r.Progress), enc(r.App), enc(r.Title), enc(r.Msg))
	}
	return b.String()
}

func pick[T any](r *rand.Rand, vs ...T) T { return vs[r.Intn(len(vs))] }

// wildID returns a string near the edges of the id grammar, valid or not.
func wildID(r *rand.Rand) string {
	segs := make([]string, pick(r, 1, 2, 3, 4, 7, 8, 9))
	for i := range segs {
		b := make([]byte, pick(r, 1, 1, 2, 3, 15, 16, 31, 32, 33))
		for j := range b {
			b[j] = "azAZ09_.+-"[r.Intn(10)]
		}
		segs[i] = string(b)
	}
	s := []byte(strings.Join(segs, "/"))
	switch r.Intn(4) {
	case 0: // any byte anywhere
		s[r.Intn(len(s))] = byte(r.Intn(256))
	case 1: // a stray separator
		i := r.Intn(len(s) + 1)
		s = append(s[:i:i], append([]byte("/"), s[i:]...)...)
	}
	return string(s)
}

// smallID returns a valid id from a small tree, so that ids repeat and nest.
// Siblings such as a, a.b and aa catch containment that ignores "/".
func smallID(r *rand.Rand) string {
	segs := make([]string, r.Intn(5))
	for i := range segs {
		segs[i] = pick(r, "a", "b", "aa", "a.b", "a-", "A", "0")
	}
	return strings.Join(segs, "/")
}

func TestIDValid(t *testing.T) {
	o := start(t)
	r := rand.New(rand.NewSource(1))
	valid := 0
	check := func(id string) {
		got := bit(osc7501.ID(id).Valid())
		if want := o.ask(t, "valid %s", enc(id)); got != want {
			t.Errorf("ID(%q).Valid() = %s, model says %s", id, got, want)
		}
		if got == "1" {
			valid++
		}
	}
	check("")
	for c := range 256 {
		check(string([]byte{byte(c)}))
	}
	// 128 and 129 bytes, the total limit, without breaking any other limit.
	s31, s32 := strings.Repeat("a", 31), strings.Repeat("a", 32)
	check(strings.Join([]string{s31, s31, s31, s32}, "/"))
	check(strings.Join([]string{s31, s31, s32, s32}, "/"))
	const n = 20000
	for range n {
		check(wildID(r))
	}
	t.Logf("%d valid of %d", valid, n+259)
}

func TestIDContains(t *testing.T) {
	o := start(t)
	r := rand.New(rand.NewSource(2))
	for range 50000 {
		a, b := smallID(r), smallID(r)
		got := bit(osc7501.ID(a).Contains(osc7501.ID(b)))
		if want := o.ask(t, "contains %s %s", enc(a), enc(b)); got != want {
			t.Errorf("ID(%q).Contains(%q) = %s, model says %s", a, b, got, want)
		}
	}
}

// runStore applies steps random operations and compares every record after
// each one. It returns how many reports ran into the cap.
func runStore(t *testing.T, o *oracle, r *rand.Rand, limit, steps int, id func() string) (evictions int) {
	t.Helper()
	var log []string
	ask := func(format string, args ...any) string {
		log = append(log, fmt.Sprintf(format, args...))
		return o.ask(t, "%s", log[len(log)-1])
	}
	s := osc7501.NewStore(limit)
	want := ask("new %d", limit)
	for range steps {
		switch n := r.Intn(200); {
		case n == 0:
			s.Reset()
			want = ask("reset")
		case n == 1:
			s.EndActive()
			want = ask("end")
		case n < 6:
			id := id()
			s.Apply(osc7501.Report{State: osc7501.Clear, ID: osc7501.ID(id)})
			want = ask("clear %s", enc(id))
		default:
			rep := osc7501.Report{
				State: pick(r, osc7501.Idle, osc7501.Working, osc7501.Done, osc7501.Blocked, osc7501.Error),
				ID:    osc7501.ID(id()),
				App:   pick(r, "", "", "", "cargo", "deploy", "x"),
				Title: pick(r, "", "Build", "→"),
				Msg:   pick(r, "", "Apply?"),
			}
			if rep.State == osc7501.Blocked {
				rep.Kind = pick(r, "", osc7501.Permission, osc7501.Question, osc7501.Auth)
			}
			if rep.State == osc7501.Blocked || rep.State == osc7501.Working {
				rep.Progress = pick(r, osc7501.Progress{}, osc7501.Percent(r.Intn(101)))
			}
			if _, ok := s.Get(rep.ID); !ok && len(s.Records()) == max(limit, osc7501.MinRecords) {
				evictions++
			}
			s.Apply(rep)
			want = ask("set %s %s %s %s %s %s %s", rep.State, enc(string(rep.ID)),
				orDash(string(rep.Kind)), percent(rep.Progress), enc(rep.App), enc(rep.Title), enc(rep.Msg))
		}
		if got := render(s); got != want {
			t.Fatalf("records differ\n   go %s\nmodel %s\nafter\n%s", got, want, strings.Join(log, "\n"))
		}
	}
	return evictions
}

func TestStore(t *testing.T) {
	o := start(t)
	r := rand.New(rand.NewSource(3))
	for range 100 {
		runStore(t, o, r, pick(r, 0, 1, 64), 200, func() string { return smallID(r) })
	}
	// Enough distinct ids to fill the store between two clears of the root.
	evictions := 0
	for range 20 {
		evictions += runStore(t, o, r, pick(r, 1, 64, 70), 400, func() string {
			return fmt.Sprintf("%s/%d", pick(r, "a", "b", "a/c"), r.Intn(60))
		})
	}
	if evictions == 0 {
		t.Error("no report reached the cap; the generator is too weak")
	}
	t.Logf("%d evictions", evictions)
}

// The default cap is 256.
func TestStoreDefaultCap(t *testing.T) {
	o := start(t)
	s := osc7501.NewStore(0)
	o.ask(t, "new 0")
	for i := range 300 {
		id := fmt.Sprint(i)
		s.Apply(osc7501.Report{State: osc7501.Idle, ID: osc7501.ID(id)})
		if got, want := render(s), o.ask(t, "set idle %s - - - - -", enc(id)); got != want {
			t.Fatalf("after %d reports\n   go %s\nmodel %s", i+1, got, want)
		}
	}
}

// encoded returns base64 of random text. The text may hold characters or bytes
// the specification refuses, and the base64 may be damaged.
func encoded(r *rand.Rand, limit int) string {
	var b []byte
	switch r.Intn(4) {
	case 0: // around the limits
		b = []byte(strings.Repeat("x", pick(r, limit-2, limit-1, limit, limit+1, limit+2, limit+3)))
	default:
		for range r.Intn(12) {
			b = append(b, pick(r, "a", "é", "→", "😀", "\u00a0", "~", " ")...)
		}
		if r.Intn(4) == 0 {
			b = append(b, pick(r, "\n", "\t", "\x00", "\x1b", "\x7f", "\u0080", "\u009f", // control characters
				"\x9f", "\xff", "\xc3", "\xc0\x80", "\xe0\x80\x80", "\xed\xa0\x80", "\xf4\x90\x80\x80")...) // not UTF-8
			b = append(b, pick(r, "", "z")...)
		}
	}
	v := pick(r, base64.StdEncoding, base64.RawStdEncoding).EncodeToString(b)
	if v != "" && r.Intn(6) == 0 {
		i := r.Intn(len(v))
		v = pick(r, v+"=", v[:len(v)-1], v[:i]+"="+v[i:], v[:i]+pick(r, "-", "_", "A", "/")+v[i+1:])
	}
	return v
}

// params returns the body of a report, mostly well formed, with the mistakes
// the specification has a rule for.
func params(r *rand.Rand) string {
	fields := []string{"state=" + pick(r, "idle", "working", "done", "blocked", "error")}
	for range r.Intn(7) {
		k := pick(r, "state", "state", "id", "id", "kind", "kind", "progress", "progress", "app", "app", "app",
			"title", "msg", "color", strings.Repeat("k", pick(r, 1, 15, 16, 16, 17)), "State", "", "id2")
		var v string
		switch k {
		case "state":
			v = pick(r, "idle", "working", "working", "working", "done", "blocked", "blocked", "blocked", "error", "clear",
				pick(r, "working", "blocked", "paused", "Done", ""))
		case "id":
			v = pick(r, "a/"+smallID(r), "a", "b/c", "a.b/aa", "0", wildID(r))
			v = strings.NewReplacer(":", ".").Replace(v)
		case "kind":
			v = pick(r, "permission", "question", "auth", "sudo", "")
		case "progress":
			v = pick(r, fmt.Sprint(r.Intn(130)), "100", "101", "007", "0007", "-1", "+5", "5.5", "", "x")
		case "app":
			v = pick(r, "cargo", "my-app_1.0+x", "", strings.Repeat("a", pick(r, 31, 32, 32, 33)), "a/b", "a=b",
				string([]byte{'a', byte(r.Intn(256))}))
		case "title", "msg":
			v = encoded(r, map[string]int{"title": 192, "msg": 2048}[k])
		default:
			v = pick(r, "", "1", "a=b", "@")
		}
		f := k + pick(r, "=", "=", "=", "=", "=", "=", "=", " = ", "\t=", "= ", "", "==") + v
		fields = append(fields, pick(r, "", "", "", " ", "\t")+f)
	}
	r.Shuffle(len(fields), func(i, j int) { fields[i], fields[j] = fields[j], fields[i] })
	s := []byte(strings.Join(fields, ":"))
	if len(s) > 0 && r.Intn(4) == 0 {
		s[r.Intn(len(s))] = byte(r.Intn(256))
	}
	return string(s)
}

func renderReport(t *testing.T, r osc7501.Report, err error) string {
	t.Helper()
	if err != nil {
		return "discard"
	}
	if r.State == osc7501.Clear {
		return "clear " + enc(string(r.ID))
	}
	return fmt.Sprintf("set %s,%s,%s,%s,%s,%s,%s", enc(string(r.ID)), r.State, orDash(string(r.Kind)),
		percent(r.Progress), enc(r.App), enc(r.Title), enc(r.Msg))
}

func TestParse(t *testing.T) {
	o := start(t)
	r := rand.New(rand.NewSource(4))
	kinds, failures := map[string]int{}, 0
	check := func(in string) {
		rep, err := osc7501.Parse([]byte(in))
		got := renderReport(t, rep, err)
		want := o.ask(t, "parse %s", enc(in))
		word, _, _ := strings.Cut(want, " ")
		kinds[word]++
		if got != want {
			if failures++; failures <= 10 {
				t.Errorf("Parse(%.200q)\n   go %.200s\nmodel %.200s", in, got, want)
			}
		}
	}
	for c := range 256 { // every byte in every kind of value, and in a key
		for _, f := range []string{"state=done:app=a%sb", "state=done:id=a%sb", "state=done:x%s=1:app=z",
			"state=done:app=z:app=%s", "state=working:progress=1%s", "state=do%sne"} {
			check(fmt.Sprintf(f, string([]byte{byte(c)})))
		}
	}
	for c := range 0x300 { // every character around the control ranges
		check("state=done:title=" + base64.StdEncoding.EncodeToString([]byte(string(rune(c)))))
	}
	for a := 0x78; a < 256; a++ { // every two bytes that could start or break UTF-8
		for b := 0x78; b < 256; b++ {
			check("state=done:msg=" + base64.StdEncoding.EncodeToString([]byte{byte(a), byte(b)}))
		}
	}
	for c := range 256 { // every byte in each place of a group
		for _, f := range []string{"%sQQQ", "Q%sQQ", "QQ%sQ", "QQQ%s", "Q%s", "QQ%s", "QQ%s=", "QUFBQ%s"} {
			check("state=done:title=" + fmt.Sprintf(f, string([]byte{byte(c)})))
		}
	}
	for n := 4080; n <= 4096; n++ { // the limit on the whole sequence
		check("state=done:x=" + strings.Repeat("a", n-len("state=done:x=")))
	}
	for range 8000 {
		check(params(r))
	}
	if failures > 10 {
		t.Errorf("%d mismatches in total", failures)
	}
	t.Logf("%v", kinds)
}

func TestEncode(t *testing.T) {
	o := start(t)
	r := rand.New(rand.NewSource(5))
	sent, rejected, longest := 0, 0, 0
	check := func(rep osc7501.Report) {
		seq, err := osc7501.Encode(rep)
		got := "reject"
		if err == nil {
			got = enc(string(seq))
			sent++
			longest = max(longest, len(seq))
			p := bytes.TrimSuffix(bytes.TrimPrefix(seq, []byte("\x1b]7501;")), []byte("\x1b\\"))
			if back, err := osc7501.Parse(p); err != nil || back != rep {
				t.Errorf("Parse(Encode(%#v)) = %#v, %v", rep, back, err)
			}
		} else {
			rejected++
		}
		var want string
		if rep.State == osc7501.Clear {
			if rep != (osc7501.Report{State: osc7501.Clear, ID: rep.ID}) {
				return // the model has no other keys on a clear
			}
			want = o.ask(t, "encode clear %s", enc(string(rep.ID)))
		} else {
			want = o.ask(t, "encode %s %s %s %s %s %s %s", rep.State, enc(string(rep.ID)), orDash(string(rep.Kind)),
				percent(rep.Progress), enc(rep.App), enc(rep.Title), enc(rep.Msg))
		}
		if got != want {
			t.Errorf("Encode(%#v)\n   go %.300s\nmodel %.300s", rep, got, want)
		}
	}
	states := []osc7501.State{osc7501.Idle, osc7501.Working, osc7501.Done, osc7501.Blocked, osc7501.Error}
	for _, s := range states {
		check(osc7501.Report{State: s, Kind: osc7501.Auth})
		for n := range 101 {
			check(osc7501.Report{State: s, Progress: osc7501.Percent(n)})
		}
	}
	for c := range 256 {
		check(osc7501.Report{State: osc7501.Done, App: string([]byte{byte(c)})})
		check(osc7501.Report{State: osc7501.Done, Title: string([]byte{'a', byte(c), 0xbf})})
	}
	seg := strings.Repeat("a", 32)
	check(osc7501.Report{ // the largest report
		State: osc7501.Blocked, ID: osc7501.ID(strings.Join([]string{seg, seg, seg, seg[:29]}, "/")),
		Kind: osc7501.Permission, Progress: osc7501.Percent(100), App: seg,
		Title: strings.Repeat("x", osc7501.MaxTitleDecoded), Msg: strings.Repeat("x", osc7501.MaxMsgDecoded),
	})
	if longest != 3220 {
		t.Errorf("the largest report is %d bytes, proved to be at most 3220", longest)
	}
	for range 8000 {
		title, _ := base64.RawStdEncoding.DecodeString(strings.TrimRight(encoded(r, 192), "="))
		msg, _ := base64.RawStdEncoding.DecodeString(strings.TrimRight(encoded(r, 2048), "="))
		rep := osc7501.Report{
			State: pick(r, append(states, osc7501.Blocked, osc7501.Blocked, osc7501.Working, osc7501.Clear)...),
			ID:    osc7501.ID(pick(r, "", smallID(r), smallID(r), smallID(r), wildID(r))),
			App:   pick(r, "", "cargo", "my-app_1.0+x", "a/b", strings.Repeat("a", pick(r, 31, 32, 33))),
			Title: pick(r, "", string(title)),
			Msg:   pick(r, "", "", string(msg)),
		}
		if rep.State == osc7501.Blocked || r.Intn(20) == 0 {
			rep.Kind = pick(r, "", osc7501.Permission, osc7501.Question, osc7501.Auth)
		}
		if rep.State == osc7501.Blocked || rep.State == osc7501.Working || r.Intn(20) == 0 {
			rep.Progress = pick(r, osc7501.Progress{}, osc7501.Percent(r.Intn(101)))
		}
		if rep.State == osc7501.Clear && r.Intn(2) == 0 {
			rep = osc7501.Report{State: rep.State, ID: rep.ID}
		}
		check(rep)
	}
	t.Logf("%d sent, %d rejected", sent, rejected)
}
