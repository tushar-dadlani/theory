/-
  TDLean.Audit.PureRealWave186 -- axiom guards for: PureReal H146 (CTrig308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTrig308

/-! ### PureReal H146 (CTrig308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.sin_add_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_add_pi

/-- info: 'TDLean.PureReal.R.cos_add_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_add_pi

/-- info: 'TDLean.PureReal.R.add_assoc_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_assoc_eqv

/-- info: 'TDLean.PureReal.R.sin_periodic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_periodic

/-- info: 'TDLean.PureReal.R.cos_periodic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_periodic

/-- info: 'TDLean.PureReal.C.cis' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cis

/-- info: 'TDLean.PureReal.C.cis_pi_add_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cis_pi_add_one

/-- info: 'TDLean.PureReal.C.cexp_I_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_I_mul
