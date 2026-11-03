/-
  TDLean.Audit.ConstructiveWave698 -- axiom guards for: Turing's method, computed at heights 100 and 200 (W698).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuring100

/-! ### `Cx.turing_100` (W698)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hnz_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hnz_of

/-- info: 'TDLean.Constructive.Cx.hinT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hinT

/-- info: 'TDLean.Constructive.Cx.hcT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcT

/-- info: 'TDLean.Constructive.Cx.crit_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.crit_close

/-- info: 'TDLean.Constructive.Cx.turing_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_100
