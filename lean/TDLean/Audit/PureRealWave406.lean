/-
  TDLean.Audit.PureRealWave406 -- axiom guards for: PureReal H306 (CIntDeriv308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CIntDeriv308

/-! ### PureReal H306 (CIntDeriv308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.ucOn_constR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.ucOn_constR

/-- info: 'TDLean.PureReal.C.R.hasDerivIQ_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.hasDerivIQ_cmul

/-- info: 'TDLean.PureReal.C.R.integral_constR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.integral_constR

/-- info: 'TDLean.PureReal.C.abs_sub_between' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_sub_between

/-- info: 'TDLean.PureReal.C.R.ucOn_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.ucOn_neg

/-- info: 'TDLean.PureReal.C.R.integral_mono'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.integral_mono'

/-- info: 'TDLean.PureReal.C.R.hasDerivIQ_of_int' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.hasDerivIQ_of_int

/-- info: 'TDLean.PureReal.C.R.integral_lin_ibp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.integral_lin_ibp

/-- info: 'TDLean.PureReal.C.R.integral_lin_weight_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.integral_lin_weight_bd
