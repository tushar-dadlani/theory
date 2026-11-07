/-
  TDLean.Audit.PureRealWave207 -- axiom guards for: PureReal H167 (CPolyBd308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CPolyBd308

/-! ### PureReal H167 (CPolyBd308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.pcoef_le_S' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pcoef_le_S

/-- info: 'TDLean.PureReal.C.pS_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pS_padd

/-- info: 'TDLean.PureReal.C.pS_pscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pS_pscale

/-- info: 'TDLean.PureReal.C.pS_pmulLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pS_pmulLin

/-- info: 'TDLean.PureReal.C.pS_pshift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pS_pshift
