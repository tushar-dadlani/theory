/-
  TDLean.Audit.PureRealWave84 -- axiom guards for: H44: CEuler.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEuler

/-! ### H44: CEuler

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.lnat_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat_add

/-- info: 'TDLean.PureReal.C.neg2s_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg2s_algL

/-- info: 'TDLean.PureReal.C.neg2s_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg2s_algR

/-- info: 'TDLean.PureReal.C.neg2s_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg2s_alg

/-- info: 'TDLean.PureReal.C.r4_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.r4_algL

/-- info: 'TDLean.PureReal.C.r4_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.r4_algR

/-- info: 'TDLean.PureReal.C.r4_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.r4_alg

/-- info: 'TDLean.PureReal.C.assoc_addL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.assoc_addL

/-- info: 'TDLean.PureReal.C.assoc_addR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.assoc_addR

/-- info: 'TDLean.PureReal.C.assoc_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.assoc_add

/-- info: 'TDLean.PureReal.C.add_zero'L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero'L

/-- info: 'TDLean.PureReal.C.add_zero'R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero'R

/-- info: 'TDLean.PureReal.C.add_zero'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero'

/-- info: 'TDLean.PureReal.C.n1_zero_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_zero_le'

/-- info: 'TDLean.PureReal.C.npowN_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npowN_mul

/-- info: 'TDLean.PureReal.C.dsum_esum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_esum

/-- info: 'TDLean.PureReal.C.esum_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_add

/-- info: 'TDLean.PureReal.C.esum_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_congr

/-- info: 'TDLean.PureReal.C.esum_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_smul
