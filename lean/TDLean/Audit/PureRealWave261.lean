/-
  TDLean.Audit.PureRealWave261 -- axiom guards for: PureReal H221 (CEMTayE308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEMTayE308

/-! ### PureReal H221 (CEMTayE308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.exp_one_le3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_one_le3

/-- info: 'TDLean.PureReal.C.emterm_bdKE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emterm_bdKE

/-- info: 'TDLean.PureReal.C.emCKE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emCKE

/-- info: 'TDLean.PureReal.C.emF_tayE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emF_tayE

/-- info: 'TDLean.PureReal.C.emterm_tayE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emterm_tayE

/-- info: 'TDLean.PureReal.C.emtail_tayE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emtail_tayE
