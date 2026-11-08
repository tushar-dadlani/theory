/-
  TDLean.Audit.PureRealWave229 -- axiom guards for: PureReal H189 (CZetaLine308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZetaLine308

/-! ### PureReal H189 (CZetaLine308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zetaC_rem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_rem

/-- info: 'TDLean.PureReal.C.zLip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zLip

/-- info: 'TDLean.PureReal.C.lip_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lip_algL

/-- info: 'TDLean.PureReal.C.lip_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lip_algR

/-- info: 'TDLean.PureReal.C.lip_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lip_alg

/-- info: 'TDLean.PureReal.C.zlip_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zlip_q

/-- info: 'TDLean.PureReal.C.zetaC_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_lip
