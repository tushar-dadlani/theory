/-
  TDLean.Audit.PureRealWave411 -- axiom guards for: PureReal H311 (CGFLow308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGFLow308

/-! ### PureReal H311 (CGFLow308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.gfl_sub_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gfl_sub_add

/-- info: 'TDLean.PureReal.C.inv2m_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv2m_eqv

/-- info: 'TDLean.PureReal.C.le_norm_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_norm_im

/-- info: 'TDLean.PureReal.C.normSq_ge2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_ge2

/-- info: 'TDLean.PureReal.C.poly_low2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.poly_low2

/-- info: 'TDLean.PureReal.C.gfLowC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gfLowC

/-- info: 'TDLean.PureReal.C.im_sub_hf_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.im_sub_hf_ge

/-- info: 'TDLean.PureReal.C.GFd_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.GFd_low

/-- info: 'TDLean.PureReal.C.GmT_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.GmT_low
