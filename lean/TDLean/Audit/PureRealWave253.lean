/-
  TDLean.Audit.PureRealWave253 -- axiom guards for: PureReal H213 (CEMTerm308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEMTerm308

/-! ### PureReal H213 (CEMTerm308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.emtermK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emtermK

/-- info: 'TDLean.PureReal.C.exp_lgap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_lgap

/-- info: 'TDLean.PureReal.C.exp_neg_lgap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_neg_lgap

/-- info: 'TDLean.PureReal.C.cexp_lgap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_lgap

/-- info: 'TDLean.PureReal.C.cexp_neg_lgap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cexp_neg_lgap

/-- info: 'TDLean.PureReal.C.npow_succ_s' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npow_succ_s

/-- info: 'TDLean.PureReal.C.emterm_idK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emterm_idK
