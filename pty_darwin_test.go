package osc7501

import (
	"bytes"
	"os"
	"syscall"
	"testing"
	"unsafe"
)

// openPTY opens a pty pair without cgo, the way posix_openpt, grantpt,
// unlockpt and ptsname do on macOS, and puts the replica in raw mode.
func openPTY(t *testing.T) (primary, replica *os.File) {
	t.Helper()
	const (
		tiocptygrant = 0x20007454
		tiocptyunlk  = 0x20007452
		tiocptygname = 0x40807453
	)
	primary, err := os.OpenFile("/dev/ptmx", os.O_RDWR, 0)
	if err != nil {
		t.Skipf("no pty: %v", err)
	}
	t.Cleanup(func() { primary.Close() })
	ioctl(t, primary, tiocptygrant, 0)
	ioctl(t, primary, tiocptyunlk, 0)
	var name [128]byte
	ioctl(t, primary, tiocptygname, uintptr(unsafe.Pointer(&name)))
	replica = openReplica(t, string(name[:bytes.IndexByte(name[:], 0)]))
	makeRaw(t, replica, syscall.TIOCGETA, syscall.TIOCSETA)
	return primary, replica
}
