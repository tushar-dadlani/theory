/-
  TDLean.Audit.PureRealWave125 -- axiom guards for: H85: CStirling.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CStirling

/-! ### H85: CStirling

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.H_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.H_close

/-- info: 'TDLean.PureReal.C.idx5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.idx5

/-- info: 'TDLean.PureReal.C.stir_k' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stir_k

/-- info: 'TDLean.PureReal.C.stirling_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stirling_core

/-- info: 'TDLean.PureReal.C.stirling' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stirling

/-- info: 'TDLean.PureReal.C.stirling_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.stirling_exp
