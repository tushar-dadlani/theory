/-
  TDLean.Audit.ConstructiveWave661 -- axiom guards for: the integral of log |ζ| along the side, bounded below by
  Jensen (W661).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaJensen

/-! ### the side integral of log |ζ| from below, through the near roots of the model (W661)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_int_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_int_lo

/-- info: 'TDLean.Constructive.Cx.zjensen_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zjensen_pt

/-- info: 'TDLean.Constructive.Cx.holo_pt_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_pt_exact

/-- info: 'TDLean.Constructive.Cx.zG_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zG_model

/-- info: 'TDLean.Constructive.Cx.near_int_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_int_fac

/-- info: 'TDLean.Constructive.Cx.hk_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hk_ok

/-- info: 'TDLean.Constructive.R.integral_reM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_reM
