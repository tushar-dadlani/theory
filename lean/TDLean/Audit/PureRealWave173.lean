/-
  TDLean.Audit.PureRealWave173 -- axiom guards for: PureReal H133 (CLipQ).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLipQ

/-! ### PureReal H133 (CLipQ)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.lipP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lipP

/-- info: 'TDLean.PureReal.C.lipq_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lipq_alg

/-- info: 'TDLean.PureReal.C.evalP_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.evalP_lip

/-- info: 'TDLean.PureReal.C.tM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tM

/-- info: 'TDLean.PureReal.C.tM_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tM_nonneg

/-- info: 'TDLean.PureReal.C.powd_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powd_alg

/-- info: 'TDLean.PureReal.C.pow_lipM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow_lipM

/-- info: 'TDLean.PureReal.C.tS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tS

/-- info: 'TDLean.PureReal.C.psd_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psd_alg

/-- info: 'TDLean.PureReal.C.muld_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.muld_alg

/-- info: 'TDLean.PureReal.C.lq_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lq_re1

/-- info: 'TDLean.PureReal.C.term_lipM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.term_lipM

/-- info: 'TDLean.PureReal.C.psumN_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumN_lip

/-- info: 'TDLean.PureReal.C.tsi_base' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tsi_base

/-- info: 'TDLean.PureReal.C.tS_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tS_inv

/-- info: 'TDLean.PureReal.C.lq_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lq_re2

/-- info: 'TDLean.PureReal.C.tS_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tS_le
