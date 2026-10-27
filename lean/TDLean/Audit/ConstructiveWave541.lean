/-
  TDLean.Audit.ConstructiveWave541 -- axiom guards for: W541: the pointwise lower bound |Re F_K| >= kappa0/4 |G3| - err (Selberg L4a).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLowPt

/-! ### W541: the pointwise lower bound |Re F_K| >= kappa0/4 |G3| - err (Selberg L4a)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.le_of_sq_le_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_sq_le_nn

/-- info: 'TDLean.Constructive.Cx.norm_mul_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_ge

/-- info: 'TDLean.Constructive.Cx.cancel_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_pos

/-- info: 'TDLean.Constructive.Cx.hint_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hint_lb

/-- info: 'TDLean.Constructive.Cx.g3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_eq

/-- info: 'TDLean.Constructive.Cx.low_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_alg

/-- info: 'TDLean.Constructive.Cx.abs_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_lb

/-- info: 'TDLean.Constructive.Cx.low_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_pt

