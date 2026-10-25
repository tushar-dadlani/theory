/-
  TDLean.Audit.ConstructiveWave424 -- axiom guards for: W424: the convexity rectangle for zeta at 1/2 + iy0.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLindZeta

/-! ### W424: the convexity rectangle for zeta at 1/2 + iy0

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sLo3_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sLo3_half

/-- info: 'TDLean.Constructive.Cx.δM_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.δM_nonneg

/-- info: 'TDLean.Constructive.Cx.δM_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.δM_le

/-- info: 'TDLean.Constructive.Cx.δM_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.δM_gt

/-- info: 'TDLean.Constructive.Cx.lrct_reg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lrct_reg

/-- info: 'TDLean.Constructive.Cx.lrct_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lrct_im

/-- info: 'TDLean.Constructive.Cx.far_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_one

/-- info: 'TDLean.Constructive.Cx.holo_Hz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_Hz

/-- info: 'TDLean.Constructive.Cx.Hz_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hz_respects

/-- info: 'TDLean.Constructive.Cx.q_abs_y' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_abs_y

/-- info: 'TDLean.Constructive.Cx.lind_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lind_zeta

