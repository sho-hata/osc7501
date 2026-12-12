import Lean
import Osc7501.Id
import Osc7501.Store
import Osc7501.Parse
import Osc7501.Encode

/-!
The build fails here if a theorem below depends on `sorry` or on any axiom
other than Lean's three standard ones.
-/

open Lean Elab Command in
elab "#audit " ids:ident* : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for ax in ← liftCoreM <| collectAxioms name do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwErrorAt id "{name} depends on {ax}"

open Osc7501 Store Parse

#audit parseId_eq_some_iff containsBytes_iff
  length_le_cap find_set_self mem_set_of_not_overflows overflow_evicts_oldest
  mem_clear clear_root mem_endActive reset_entries app_eq_some_iff
  lastValue_eq_some parse_ignores parse_discards parse_target parse_content
  parse_app_outside_set checkText_iff parse_text parse_discards_text
  decode_encodeBase64 encode_length parse_encode encode_of_parse
