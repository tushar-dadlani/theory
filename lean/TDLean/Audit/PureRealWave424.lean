/-
  TDLean.Audit.PureRealWave424 -- axiom guards for: PureReal H324 (CDerivClose308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CDerivClose308

/-! ### PureReal H324 (CDerivClose308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.dCst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dCst

/-- info: 'TDLean.PureReal.C.scale_sub_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.scale_sub_alg

/-- info: 'TDLean.PureReal.C.norm_mq_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_mq_mul

/-- info: 'TDLean.PureReal.C.cdc_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cdc_re1

/-- info: 'TDLean.PureReal.C.cdc_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cdc_re2

/-- info: 'TDLean.PureReal.C.div_mq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.div_mq_le

/-- info: 'TDLean.PureReal.C.deriv_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_close
