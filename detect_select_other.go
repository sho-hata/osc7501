//go:build !darwin && !linux

package osc7501

import (
	"context"
	"io"
)

// selectReader is only implemented on macOS and Linux.
func selectReader(context.Context, io.Reader) (io.ByteReader, bool) { return nil, false }
