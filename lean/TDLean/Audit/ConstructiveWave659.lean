/-
  TDLean.Audit.ConstructiveWave659 -- axiom guards for: a monic polynomial against its near roots, exactly, in log
  form (W659).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNearFar

/-! ### the near/far bound with the exact near product (W659)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.poly_pt_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_pt_exact

/-- info: 'TDLean.Constructive.Cx.exp_sumLog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_sumLog

/-- info: 'TDLean.Constructive.Cx.log_ge_of_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_ge_of_exp

/-- info: 'TDLean.Constructive.Cx.near_log_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_log_ge
