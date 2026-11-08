/-
  TDLean.Audit.PureRealWave255 -- axiom guards for: PureReal H215 (CEMAgree308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEMAgree308

/-! ### PureReal H215 (CEMAgree308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ag_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ag_split

/-- info: 'TDLean.PureReal.C.ag_tstep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ag_tstep

/-- info: 'TDLean.PureReal.C.ag_head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ag_head

/-- info: 'TDLean.PureReal.C.ag_comb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ag_comb

/-- info: 'TDLean.PureReal.C.ag_fin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ag_fin

/-- info: 'TDLean.PureReal.C.ag_h2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ag_h2

/-- info: 'TDLean.PureReal.C.dsum_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_shift

/-- info: 'TDLean.PureReal.C.cterm_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cterm_split

/-- info: 'TDLean.PureReal.C.cterm_tel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cterm_tel

/-- info: 'TDLean.PureReal.C.em_finite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.em_finite

/-- info: 'TDLean.PureReal.C.npow_end_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npow_end_small

/-- info: 'TDLean.PureReal.C.zc_sub_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zc_sub_alg

/-- info: 'TDLean.PureReal.C.zetaE_eqv_zetaC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_eqv_zetaC
