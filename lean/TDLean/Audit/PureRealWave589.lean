/-
  TDLean.Audit.PureRealWave589 -- axiom guards for: move 12, PRoots.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRoots

/-! ### move 12, PRoots

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.DF.root_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.root_bound

/-- info: 'TDLean.PureReal.DF.pe_of_TE0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.pe_of_TE0

/-- info: 'TDLean.PureReal.DF.eq_prodLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.eq_prodLin

/-- info: 'TDLean.PureReal.Fp.ne_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.ne_shift

/-- info: 'TDLean.PureReal.Fp.ex_add_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.ex_add_of_lt

/-- info: 'TDLean.PureReal.Fp.ne_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.ne_of_lt

/-- info: 'TDLean.PureReal.Fp.AllLt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.AllLt

/-- info: 'TDLean.PureReal.Fp.Desc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.Desc

/-- info: 'TDLean.PureReal.Fp.allLt_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.allLt_mono

/-- info: 'TDLean.PureReal.Fp.allNe_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.allNe_of

/-- info: 'TDLean.PureReal.Fp.dist_desc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.dist_desc

/-- info: 'TDLean.PureReal.Fp.rangeD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.rangeD

/-- info: 'TDLean.PureReal.Fp.rangeD_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.rangeD_lt

/-- info: 'TDLean.PureReal.Fp.rangeD_desc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.rangeD_desc

/-- info: 'TDLean.PureReal.Fp.rangeD_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.rangeD_len
