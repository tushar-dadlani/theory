/-
  TDLean.Audit.PureRealWave178 -- axiom guards for: PureReal H138 (CXiBox).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CXiBox

/-! ### PureReal H138 (CXiBox)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.vshift_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vshift_alg

/-- info: 'TDLean.PureReal.C.vsub_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vsub_alg

/-- info: 'TDLean.PureReal.C.xb_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xb_re1

/-- info: 'TDLean.PureReal.C.xb_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xb_re2

/-- info: 'TDLean.PureReal.C.xb_re5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xb_re5

/-- info: 'TDLean.PureReal.C.abs_sub_le_of_R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_sub_le_of_R

/-- info: 'TDLean.PureReal.C.xb_re3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xb_re3

/-- info: 'TDLean.PureReal.C.read_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.read_lo

/-- info: 'TDLean.PureReal.C.xb_re4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xb_re4

/-- info: 'TDLean.PureReal.C.read_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.read_hi

/-- info: 'TDLean.PureReal.C.re_shiftB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.re_shiftB

/-- info: 'TDLean.PureReal.C.xi_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_box
