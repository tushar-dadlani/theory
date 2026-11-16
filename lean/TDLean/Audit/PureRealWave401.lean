/-
  TDLean.Audit.PureRealWave401 -- axiom guards for: PureReal H301 (CSideLog308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideLog308

/-! ### PureReal H301 (CSideLog308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.ucOn_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ucOn_add

/-- info: 'TDLean.PureReal.R.ucOn_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ucOn_mul

/-- info: 'TDLean.PureReal.R.ucOn_lin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ucOn_lin

/-- info: 'TDLean.PureReal.R.HasDerivIQ.half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivIQ.half

/-- info: 'TDLean.PureReal.R.HasDerivIQ.congr_fn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivIQ.congr_fn

/-- info: 'TDLean.PureReal.C.sideKs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideKs

/-- info: 'TDLean.PureReal.C.sideUs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUs

/-- info: 'TDLean.PureReal.C.sideWs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideWs

/-- info: 'TDLean.PureReal.C.q_c2i' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_c2i

/-- info: 'TDLean.PureReal.C.normSq_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_bd

/-- info: 'TDLean.PureReal.C.nsq_diff_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.nsq_diff_alg

/-- info: 'TDLean.PureReal.C.sideKs_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideKs_bd

/-- info: 'TDLean.PureReal.C.sideUs_ucOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUs_ucOn

/-- info: 'TDLean.PureReal.C.mul_inv_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_inv_re

/-- info: 'TDLean.PureReal.C.side_w_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_w_alg

/-- info: 'TDLean.PureReal.C.sideUs_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUs_deriv
