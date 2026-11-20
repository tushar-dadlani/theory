/-
  TDLean.Audit.ConstructiveWave1101 -- axiom guards for: Weil functional congruence under pointwise-equal weights, and q(0) is the certified hat value (gWArith_congr, qSh_zero); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftZ

/-! ### W1101

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gWArith_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_congr

/-- info: 'TDLean.Constructive.Cx.qs_paE0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_paE0

/-- info: 'TDLean.Constructive.Cx.qsCos_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_zero

/-- info: 'TDLean.Constructive.Cx.qSh_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSh_zero
