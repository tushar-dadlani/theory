/-
  TDLean.Audit.ConstructiveWave490 -- axiom guards for: A6h (Selberg): sum of h(rho) over rho <= Q.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHsum

/-! ### A6h (Selberg): sum of h(rho) over rho <= Q

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mult_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mult_sum

/-- info: 'TDLean.Constructive.Cx.h_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h_conv

/-- info: 'TDLean.Constructive.Cx.sum_h_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_h_le

