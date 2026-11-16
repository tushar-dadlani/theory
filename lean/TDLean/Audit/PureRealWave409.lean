/-
  TDLean.Audit.PureRealWave409 -- axiom guards for: PureReal H309 (CCountSym308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCountSym308

/-! ### PureReal H309 (CCountSym308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.hp_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp_conj

/-- info: 'TDLean.PureReal.C.c2pi_im'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.c2pi_im'

/-- info: 'TDLean.PureReal.C.wXi_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wXi_conj

/-- info: 'TDLean.PureReal.C.rBot_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rBot_conj

/-- info: 'TDLean.PureReal.C.count_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.count_alg

/-- info: 'TDLean.PureReal.C.count_sym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.count_sym
