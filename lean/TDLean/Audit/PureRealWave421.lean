/-
  TDLean.Audit.PureRealWave421 -- axiom guards for: PureReal H321 (CGamBot308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGamBot308

/-! ### PureReal H321 (CGamBot308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.LD_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LD_respects

/-- info: 'TDLean.PureReal.C.Sx_eqv_gen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Sx_eqv_gen

/-- info: 'TDLean.PureReal.C.Lxi_eqv_gen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lxi_eqv_gen

/-- info: 'TDLean.PureReal.C.vp_hp_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_hp_eqv

/-- info: 'TDLean.PureReal.C.im_add_neg_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.im_add_neg_eqv

/-- info: 'TDLean.PureReal.C.add_neg_cancel_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_neg_cancel_alg

/-- info: 'TDLean.PureReal.C.gbot_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gbot_im
