/-
  TDLean.Audit.ConstructiveWave405 -- axiom guards for: Constructive ladder -- W405: Hadamard's three circles as a two-radius Borel-Caratheodory inequality.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeCircles

/-! ### Constructive ladder -- W405: Hadamard's three circles as a two-radius Borel-Caratheodory inequality

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.term_bdR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_bdR

/-- info: 'TDLean.Constructive.Cx.low_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_sum

/-- info: 'TDLean.Constructive.Cx.high_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.high_sum

/-- info: 'TDLean.Constructive.Cx.two_rad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_rad

/-- info: 'TDLean.Constructive.Cx.holo_bc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_bc2

