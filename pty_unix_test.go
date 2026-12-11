//go:build darwin || linux

package osc7501

import (
	"os"
	"syscall"
	"testing"
	"unsafe"
)

func ioctl(t *testing.T, f *os.File, req, arg uintptr) {
	t.Helper()
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, f.Fd(), req, arg); e != 0 {
		t.Fatalf("ioctl %#x: %v", req, e)
	}
}

// makeRaw turns off line editing and echo, as a program does before Detect.
func makeRaw(t *testing.T, f *os.File, get, set uintptr) {
	t.Helper()
	var tio syscall.Termios
	ioctl(t, f, get, uintptr(unsafe.Pointer(&tio)))
	tio.Iflag &^= syscall.ICRNL | syscall.IXON | syscall.ISTRIP | syscall.INLCR | syscall.IGNCR
	tio.Oflag &^= syscall.OPOST
	tio.Lflag &^= syscall.ECHO | syscall.ICANON | syscall.ISIG | syscall.IEXTEN
	tio.Cc[syscall.VMIN], tio.Cc[syscall.VTIME] = 1, 0
	ioctl(t, f, set, uintptr(unsafe.Pointer(&tio)))
}

// openReplica opens the pty replica as a blocking fd wrapped by os.NewFile,
// which keeps it out of Go's poller, as with os.Stdin and, on macOS,
// /dev/tty: SetReadDeadline then reports ErrNoDeadline.
func openReplica(t *testing.T, name string) *os.File {
	t.Helper()
	fd, err := syscall.Open(name, syscall.O_RDWR|syscall.O_NOCTTY, 0)
	if err != nil {
		t.Fatal(err)
	}
	f := os.NewFile(uintptr(fd), name)
	t.Cleanup(func() { f.Close() })
	return f
}
