/-
  TDLean.Audit.ConstructiveWave643 -- axiom guards for: close functions have close derivatives (W643).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDerivClose

/-! ### Close functions have close derivatives (W643)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.scale_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scale_sub_alg

/-- info: 'TDLean.Constructive.Cx.norm_mq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mq_mul

/-- info: 'TDLean.Constructive.Cx.div_mq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.div_mq_le

/-- info: 'TDLean.Constructive.Cx.deriv_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_close
