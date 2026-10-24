/-
  TDLean.Audit.ConstructiveWave320 -- axiom guards for: Constructive ladder -- W320: explicit formula EF7d-e, the left rectangle with the test function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeftG

/-! ### Constructive ladder -- W320: explicit formula EF7d-e, the left rectangle with the test function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fat_in_rbigS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fat_in_rbigS

/-- info: 'TDLean.Constructive.Cx.holoGT_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holoGT_left

/-- info: 'TDLean.Constructive.Cx.left_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_ucs

/-- info: 'TDLean.Constructive.Cx.gm_oneI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_oneI

/-- info: 'TDLean.Constructive.Cx.left_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_res
