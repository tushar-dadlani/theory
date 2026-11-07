/-
  TDLean.Audit.PureRealWave120 -- axiom guards for: H80: CLogHolo2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLogHolo2

/-! ### H80: CLogHolo2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.arctan_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_lip

/-- info: 'TDLean.PureReal.C.lgD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lgD

/-- info: 'TDLean.PureReal.C.lg_re_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lg_re_lip

/-- info: 'TDLean.PureReal.C.lg_im_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lg_im_lip

/-- info: 'TDLean.PureReal.C.lg_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lg_lip
