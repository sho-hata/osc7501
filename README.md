# osc7501

A Go implementation of the [Program Status Protocol (OSC 7501)](https://www.superlogical.com/rex/docs/build/program-status). A program uses this escape sequence to tell the terminal its state: idle, working, done, blocked, or error. The package covers both the program that sends reports and the terminal that reads them, and it depends only on the standard library.

It implements revision 0.4 (2026-10-10). The specification is still a draft, and this package follows its revisions.

```sh
go get github.com/sho-hata/osc7501
```

## Sending reports from a program

A program can send reports without detecting support first. Terminals ignore OSC sequences they do not know, so an unsupported terminal shows nothing.

```go
tty, err := os.OpenFile("/dev/tty", os.O_WRONLY, 0)
if err != nil {
	return // no terminal, as in CI or behind a pipe
}
defer tty.Close()

osc7501.Write(tty, osc7501.Report{
	State:    osc7501.Working,
	App:      "mytool",
	Title:    "Build",
	Progress: osc7501.Percent(30),
})

// Waiting for the user
osc7501.Write(tty, osc7501.Report{
	State: osc7501.Blocked,
	App:   "mytool",
	Kind:  osc7501.Question,
	Msg:   "Overwrite existing files?",
})

// Right before exiting
osc7501.Write(tty, osc7501.Report{State: osc7501.Done, App: "mytool"})
```

Write to `/dev/tty` rather than `os.Stdout`. When standard output goes to a pipe or a file, the sequences would end up there.

The specification says a program that exits as soon as it finishes SHOULD report `done` or `error` right before exiting. When the user interrupts or cancels, report `idle`.

Each report replaces its record completely. A report without `App` or `Title` leaves the record without them, so repeat them in every report you want them on.

### Multiple records

`ID` splits concurrent work into separate records. A record without `App` takes it from its nearest ancestor that has one.

```go
osc7501.Write(tty, osc7501.Report{State: osc7501.Working, App: "deploy"})
osc7501.Write(tty, osc7501.Report{State: osc7501.Working, ID: "us/east"})
osc7501.Write(tty, osc7501.Report{State: osc7501.Clear, ID: "us"}) // removes us and every record beneath it
```

### Checks before sending

`Encode` and `Write` return an error wrapping `ErrInvalid` for a report that a terminal would discard or ignore:

- an unknown `State`
- `Kind` with a state other than `Blocked`, or `Progress` with a state other than `Working` or `Blocked`
- an `ID` that does not match the grammar, or an `App` with characters outside the allowed set
- control characters, such as a newline, in `Title` or `Msg`
- a value or sequence over its limit

A report that encodes is applied as written.

### Detecting support

`Detect` sends the query followed by `CSI c` (primary device attributes) and reads until the `CSI c` reply arrives. Every terminal answers `CSI c`. If an OSC 7501 reply arrived first, the terminal supports the protocol. Otherwise `Detect` returns `ErrUnsupported`.

The caller puts the terminal in raw mode:

```go
tty, _ := os.OpenFile("/dev/tty", os.O_RDWR, 0)
old, _ := term.MakeRaw(int(tty.Fd())) // golang.org/x/term
ctx, cancel := context.WithTimeout(context.Background(), 500*time.Millisecond)
support, err := osc7501.Detect(ctx, tty)
cancel()
term.Restore(int(tty.Fd()), old)

switch {
case errors.Is(err, osc7501.ErrUnsupported):
	// Fall back to another way of showing status.
case err != nil:
	// A timeout or a read error. Treat it as unsupported.
default:
	// support.States and support.Kinds list what the terminal accepts.
}
```

`Detect` reads one byte at a time, so it never takes input that follows the replies. When `ctx` ends first, `Detect` leaves no read pending in these cases:

- `tty` supports `SetReadDeadline`, as pipes and Linux ttys do. `Detect` sets a deadline to stop the read, waits for it to return, and clears the deadline.
- On macOS and Linux, `tty` has an `Fd` method, as every `*os.File` does. This covers `os.Stdin` and, on macOS, `/dev/tty`, which do not support deadlines. `Detect` waits in `select(2)` and reads only once a byte has arrived.

In any other case, such as an `io.ReadWriter` without `Fd` or another OS, the read stays blocked and consumes the next byte that arrives.

## Reading reports in a terminal

The package has no VT parser. The terminal's own parser extracts each OSC sequence and passes the payload that starts with `7501;`:

```go
store := osc7501.NewStore(0) // 0 means 256 records; values below 64 are raised to 64

// payload is the bytes between "ESC ]" and ST.
func onOSC(payload []byte) {
	params, ok := bytes.CutPrefix(payload, []byte("7501;"))
	if !ok {
		return
	}
	if osc7501.IsQuery(params) {
		pty.Write(osc7501.Support{}.Encode()) // empty lists mean the default states and kinds
		return
	}
	r, err := osc7501.Parse(params)
	if err != nil {
		return // discard the whole report
	}
	store.Apply(r)
	redraw(store.Records())
}
```

`Parse` follows the rules the specification sets for terminals. It skips malformed pairs and unknown keys, and a repeated key keeps its last value. It discards the whole report when state is missing, the id does not match the grammar, a limit is exceeded, base64 fails to decode, or decoded text contains a control character.

Call these methods on terminal events:

| Event | Method |
|---|---|
| The attached process exits, or a new prompt starts (OSC 133 ; A) | `store.EndActive()`, which removes working and blocked records |
| Full reset (RIS) | `store.Reset()` |

A soft reset (DECSTR) leaves the records alone.

To display records, use `store.Records()`, sorted by id with Root first, or `store.Get(id)`. `Record.App` already includes the value inherited from an ancestor. A `Store` is not safe for concurrent use, so lock around it if several goroutines touch it.

## Choices where the specification is silent

- `id=` with an empty value does not match the grammar. `Parse` discards the report instead of treating it as Root.
- `Parse` discards a report whose decoded `title` or `msg` is not valid UTF-8.
- Replacing a parent record leaves its children in place.
- `Support.Encode` writes the reply as `?:states=…:kinds=…` without spaces and ends it with ESC \. `ParseReply` treats an empty list as the default.

## Example

`examples/report` detects support, then reports working, blocked, and done in turn.

```sh
stty raw -echo; go run ./examples/report; stty sane
```
