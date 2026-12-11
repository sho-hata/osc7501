package osc7501

import (
	"os"
	"strconv"
	"syscall"
	"testing"
	"unsafe"
)

// openPTY opens a pty pair without cgo, the way posix_openpt, unlockpt and
// ptsname do on Linux, and puts the replica in raw mode.
func openPTY(t *testing.T) (primary, replica *os.File) {
	t.Helper()
	primary, err := os.OpenFile("/dev/ptmx", os.O_RDWR, 0)
	if err != nil {
		t.Skipf("no pty: %v", err)
	}
	t.Cleanup(func() { primary.Close() })
	var unlock int32
	ioctl(t, primary, syscall.TIOCSPTLCK, uintptr(unsafe.Pointer(&unlock)))
	var n uint32
	ioctl(t, primary, syscall.TIOCGPTN, uintptr(unsafe.Pointer(&n)))
	replica = openReplica(t, "/dev/pts/"+strconv.Itoa(int(n)))
	makeRaw(t, replica, syscall.TCGETS, syscall.TCSETS)
	return primary, replica
}
