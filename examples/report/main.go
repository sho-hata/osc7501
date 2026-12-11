// Command report detects OSC 7501 support and walks through a few states.
// Run it with the terminal in raw mode for detection:
//
//	stty raw -echo; go run ./examples/report; stty sane
package main

import (
	"context"
	"fmt"
	"os"
	"time"

	"github.com/sho-hata/osc7501"
)

func main() {
	tty, err := os.OpenFile("/dev/tty", os.O_RDWR, 0)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	defer tty.Close()

	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	support, err := osc7501.Detect(ctx, tty)
	cancel()
	fmt.Fprintf(tty, "detect: %+v err=%v\r\n", support, err)

	steps := []osc7501.Report{
		{State: osc7501.Working, App: "demo", Title: "Build", Progress: osc7501.Percent(30)},
		{State: osc7501.Blocked, App: "demo", Kind: osc7501.Question, Msg: "Continue?"},
		{State: osc7501.Done, App: "demo", Msg: "Finished"},
	}
	for _, r := range steps {
		if err := osc7501.Write(tty, r); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		fmt.Fprintf(tty, "sent %s\r\n", r.State)
		time.Sleep(2 * time.Second)
	}
}
