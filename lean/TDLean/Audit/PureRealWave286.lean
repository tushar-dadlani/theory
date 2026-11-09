/-
  TDLean.Audit.PureRealWave286 -- axiom guards for: PureReal H246 (CFarNS).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CFarNS

/-! ### PureReal H246 (CFarNS)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.pcChkN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pcChkN

/-- info: 'TDLean.PureReal.C.piece_logbox_farN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.piece_logbox_farN

/-- info: 'TDLean.PureReal.C.fns_n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.fns_n1

/-- info: 'TDLean.PureReal.C.nsTab' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.nsTab

/-- info: 'TDLean.PureReal.C.fns_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.fns_neg

/-- info: 'TDLean.PureReal.C.exp_negQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_negQ_le
