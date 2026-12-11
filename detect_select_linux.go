package osc7501

import "syscall"

func sysSelect(n int, r *syscall.FdSet, tv *syscall.Timeval) error {
	_, err := syscall.Select(n, r, nil, nil, tv)
	return err
}
