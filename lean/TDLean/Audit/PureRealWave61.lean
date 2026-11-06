/-
  TDLean.Audit.PureRealWave61 -- axiom guards for: H23: CHoloDeriv.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CHoloDeriv

/-! ### H23: CHoloDeriv

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.qpw_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qpw_respects

/-- info: 'TDLean.PureReal.C.qpw_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qpw_inv

/-- info: 'TDLean.PureReal.C.tcoef_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tcoef_bound

/-- info: 'TDLean.PureReal.C.tcoef_rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tcoef_rho

/-- info: 'TDLean.PureReal.C.esum_psumN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_psumN

/-- info: 'TDLean.PureReal.C.hu4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hu4

/-- info: 'TDLean.PureReal.C.Ssum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Ssum

/-- info: 'TDLean.PureReal.C.F_eq_S' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.F_eq_S
