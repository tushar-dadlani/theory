/-
  TDLean.Audit.PureRealWave412 -- axiom guards for: PureReal H312 (CGamMom308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGamMom308

/-! ### PureReal H312 (CGamMom308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rsub_C' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rsub_C

/-- info: 'TDLean.PureReal.C.gf_low_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gf_low_r

/-- info: 'TDLean.PureReal.C.gf_bdlow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gf_bdlow

/-- info: 'TDLean.PureReal.C.gmom_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gmom_zero

/-- info: 'TDLean.PureReal.C.wind1_re_G' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wind1_re_G
