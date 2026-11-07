/-
  TDLean.Audit.PureRealWave159 -- axiom guards for: PureReal H119 (CThetaCubic).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaCubic

/-! ### PureReal H119 (CThetaCubic)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ps2L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ps2L

/-- info: 'TDLean.PureReal.C.ps2R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ps2R

/-- info: 'TDLean.PureReal.C.ps2_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ps2_alg

/-- info: 'TDLean.PureReal.C.er2_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.er2_alg

/-- info: 'TDLean.PureReal.C.exp_rem2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_rem2

/-- info: 'TDLean.PureReal.C.rr2_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr2_re

/-- info: 'TDLean.PureReal.C.rr2_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr2_im

/-- info: 'TDLean.PureReal.C.ofR_sub2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_sub2

/-- info: 'TDLean.PureReal.C.rexp_rem2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rexp_rem2

/-- info: 'TDLean.PureReal.C.normMulB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normMulB

/-- info: 'TDLean.PureReal.C.normAddB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normAddB

/-- info: 'TDLean.PureReal.C.normNegB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normNegB
