/-
  TDLean.Audit.PureRealWave295 -- axiom guards for: the parity law of sign changes and running values that return to zero (closed runs: V d = V y + 1 + 2k), with no axioms.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.SignClosed

/-! ### the parity law of sign changes and running values that return to zero (closed runs: V d = V y + 1 + 2k), with no axioms

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Sg.IsPos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Sg.IsPos

/-- info: 'TDLean.PureReal.Sg.IsNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Sg.IsNeg

/-- info: 'TDLean.PureReal.SV.tog' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.tog

/-- info: 'TDLean.PureReal.SV.tog_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.tog_not

/-- info: 'TDLean.PureReal.SV.tog_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.tog_add

/-- info: 'TDLean.PureReal.SV.not_eq_imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.not_eq_imp

/-- info: 'TDLean.PureReal.SV.tog_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.tog_split

/-- info: 'TDLean.PureReal.SV.tog_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.tog_even

/-- info: 'TDLean.PureReal.SV.st_tog' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.st_tog

/-- info: 'TDLean.PureReal.SV.tog_flip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.tog_flip

/-- info: 'TDLean.PureReal.SV.par_of_st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.par_of_st

/-- info: 'TDLean.PureReal.SV.le_dest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.le_dest

/-- info: 'TDLean.PureReal.SV.SBtw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.SBtw

/-- info: 'TDLean.PureReal.SV.Nz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.Nz

/-- info: 'TDLean.PureReal.SV.nz_of_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.nz_of_V

/-- info: 'TDLean.PureReal.SV.Cl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.Cl

/-- info: 'TDLean.PureReal.SV.cl_cnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cl_cnt

/-- info: 'TDLean.PureReal.SV.cl_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cl_V

/-- info: 'TDLean.PureReal.SV.cl_st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cl_st

/-- info: 'TDLean.PureReal.SV.cl_par' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cl_par

/-- info: 'TDLean.PureReal.SV.cl_descartes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cl_descartes
