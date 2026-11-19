/-
  TDLean.Audit.PureRealWave591 -- axiom guards for: move 12, PFrobPoly.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PFrobPoly

/-! ### move 12, PFrobPoly

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.FrobP.tT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.tT

/-- info: 'TDLean.PureReal.FrobP.char_poly' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.char_poly

/-- info: 'TDLean.PureReal.FrobP.pw_cp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.pw_cp

/-- info: 'TDLean.PureReal.FrobP.fermat_cp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.fermat_cp

/-- info: 'TDLean.PureReal.FrobP.f_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.f_pow

/-- info: 'TDLean.PureReal.FrobP.fY' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.fY

/-- info: 'TDLean.PureReal.FrobP.peval_T' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.peval_T

/-- info: 'TDLean.PureReal.FrobP.TE_T' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.TE_T

/-- info: 'TDLean.PureReal.FrobP.allV_T' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.allV_T

/-- info: 'TDLean.PureReal.FrobP.T_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.FrobP.T_sub
