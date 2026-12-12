import Lean
import Osc7501.Id
import Osc7501.Store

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

open Osc7501 Store

#audit parseId_eq_some_iff containsBytes_iff
  length_le_cap find_set_self mem_set_of_not_overflows overflow_evicts_oldest
  mem_clear clear_root mem_endActive reset_entries app_eq_some_iff
