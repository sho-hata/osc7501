//go:build darwin || linux

package osc7501

import (
	"context"
	"errors"
	"io"
	"os"
	"testing"
	"time"
)

func TestDetectOnTTYWithoutDeadlineDoesNotStealInput(t *testing.T) {
	primary, tty := openPTY(t)
	if err := tty.SetReadDeadline(time.Time{}); !errors.Is(err, os.ErrNoDeadline) {
		t.Fatalf("SetReadDeadline = %v; the test needs a tty without deadlines", err)
	}

	ctx, cancel := context.WithTimeout(context.Background(), 50*time.Millisecond)
	defer cancel()
	if _, err := Detect(ctx, tty); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("err = %v, want DeadlineExceeded", err)
	}
	if _, err := primary.Write([]byte("KEY")); err != nil {
		t.Fatal(err)
	}
	if got := readWithin(tty, 3, time.Second); got != "KEY" {
		t.Errorf("read after Detect = %q; want the key, unconsumed", got)
	}
}

func TestDetectOnTTYWithoutDeadline(t *testing.T) {
	primary, tty := openPTY(t)
	if _, err := primary.Write([]byte("\x1b]7501;?\x07\x1b[?62cKEY")); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	if _, err := Detect(ctx, tty); err != nil {
		t.Fatal(err)
	}
	if got := readWithin(tty, 3, time.Second); got != "KEY" {
		t.Errorf("read after Detect = %q; want the key, unconsumed", got)
	}
}

// readWithin reads n bytes from f, giving up after d. A read Detect left
// pending takes a byte, and the full read would otherwise block for good.
func readWithin(f *os.File, n int, d time.Duration) string {
	got := make(chan string, 1)
	go func() {
		buf := make([]byte, n)
		k, _ := io.ReadFull(f, buf)
		got <- string(buf[:k])
	}()
	select {
	case s := <-got:
		return s
	case <-time.After(d):
		return "(timed out)"
	}
}
