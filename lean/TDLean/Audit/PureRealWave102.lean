/-
  TDLean.Audit.PureRealWave102 -- axiom guards for: H62: CScale.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CScale

/-! ### H62: CScale

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.qr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qr

/-- info: 'TDLean.PureReal.step_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_scale

/-- info: 'TDLean.PureReal.pt_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_scale

/-- info: 'TDLean.PureReal.qr_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qr_nonneg

/-- info: 'TDLean.PureReal.abs_le_scaled' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_le_scaled

/-- info: 'TDLean.PureReal.R.integral_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_scale

/-- info: 'TDLean.PureReal.C.sclb_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sclb_algL

/-- info: 'TDLean.PureReal.C.sclb_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sclb_algR

/-- info: 'TDLean.PureReal.C.sclb_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sclb_alg

/-- info: 'TDLean.PureReal.C.ofRmul_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofRmul_re

/-- info: 'TDLean.PureReal.C.ofRmul_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofRmul_im

/-- info: 'TDLean.PureReal.C.intI_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_scale

/-- info: 'TDLean.PureReal.C.norm_ofRmul_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_ofRmul_le

/-- info: 'TDLean.PureReal.C.scl_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.scl_alg

/-- info: 'TDLean.PureReal.C.LInt_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LInt_scale
