/-
  TDLean.Audit.PureRealWave408 -- axiom guards for: PureReal H308 (CXiHalf308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CXiHalf308

/-! ### PureReal H308 (CXiHalf308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.integral_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_half

/-- info: 'TDLean.PureReal.C.intI_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_im

/-- info: 'TDLean.PureReal.C.hp_half_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp_half_refl

/-- info: 'TDLean.PureReal.C.sideUs_xi_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUs_xi_even

/-- info: 'TDLean.PureReal.C.wXi_im_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wXi_im_even

/-- info: 'TDLean.PureReal.C.wind1_re_xi_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wind1_re_xi_half
