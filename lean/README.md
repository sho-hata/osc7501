# Lean model of OSC 7501

A specification and an executable model of revision 0.4 (2026-10-10), with
proofs that the model obeys the specification, and a differential test that
compares the Go package with the model.

The proofs are about the model, not about the Go code. That the Go code
agrees with the model is tested, not proved.

```sh
(cd lean && lake build)    # checks every proof; needs elan
OSC7501_ORACLE=$PWD/lean/.lake/build/bin/oracle go test ./lean/difftest
```

Without `OSC7501_ORACLE` the Go tests are skipped. `Osc7501/Audit.lean` fails
the build if a listed theorem uses `sorry` or a non-standard axiom, so add new
theorems to it.

## Rules covered

| Rule | Theorem | Go code compared |
|---|---|---|
| Id grammar; 128 bytes, 32 per segment, 8 levels | `parseId_eq_some_iff` | `ID.Valid` |
| `/` makes a parent and a child | `containsBytes_iff` | `ID.Contains` |
| The cap holds and is at least 64 | `length_le_cap` | `NewStore`, `Store.Apply` |
| A report replaces its record completely | `find_set_self` | `Store.Apply` |
| A report below the cap leaves other records alone | `mem_set_of_not_overflows` | `Store.Apply` |
| Past the cap, only the least recently updated record goes | `overflow_evicts_oldest` | `Store.Apply` |
| `clear` removes the record and everything beneath it | `mem_clear` | `Store.Apply` |
| `clear` without an id removes every record | `clear_root` | `Store.Apply` |
| Process exit and a new prompt drop `working` and `blocked` | `mem_endActive` | `Store.EndActive` |
| A full reset removes every record | `reset_entries` | `Store.Reset` |
| `app` comes from the nearest ancestor that has one | `app_eq_some_iff` | `Store.Records` |
| The last value of a repeated key wins | `lastValue_eq_some` | `Parse` |
| Malformed pairs and unknown keys change nothing | `parse_ignores` | `Parse` |
| A report over a limit is discarded whole | `parse_discards` | `Parse` |
| A malformed `id` never falls back to the root | `parse_target` | `Parse` |
| `kind` only with `blocked`; `progress` is 0 to 100, only with `working` or `blocked`; `app` inside its set | `parse_content` | `Parse` |
| An `app` outside its set is absent | `parse_app_outside_set` | `Parse` |
| `title` and `msg` are UTF-8 without control characters, up to 192 and 2048 bytes | `checkText_iff`, `parse_text` | `Parse` |
| Bad base64 or text with a control character discards the report whole | `parse_discards_text` | `Parse` |
| What `Encode` writes, `Parse` reads back exactly | `parse_encode` | `Encode`, `Parse` |
| Every report that `Parse` can return can be encoded | `encode_of_parse` | `Encode` |
| "The largest legal report is under 3300" (it is at most 3220) | `encode_length` | `Encode` |
| Base64 decoding inverts encoding | `decode_encodeBase64` | `Encode`, `Parse` |

## Choices where the specification is silent

- Those for `Parse` are listed at the top of `Osc7501/Parse.lean` and `Osc7501/Text.lean`,
  and those for `Encode` at the top of `Osc7501/Encode.lean`.
- The root record is an ancestor of every other record, so `app` is inherited from it.
- `idle` records survive process exit and a new prompt. The specification says a terminal MAY drop them.

## Not covered

- The other keys of a `clear` report, which the model drops. The test checks that Go reads back the ones it writes.
- `IsQuery`, `ParseReply` and `Support.Encode`
- `Detect`, which depends on the operating system
- The order of `Store.Records`, which is compared with the model but is not part of the specification
