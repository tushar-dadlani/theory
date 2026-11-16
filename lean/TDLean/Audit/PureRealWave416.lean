/-
  TDLean.Audit.PureRealWave416 -- axiom guards for: PureReal H316 (CGamLeft308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGamLeft308

/-! ### PureReal H316 (CGamLeft308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.gm_ratio' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gm_ratio

/-- info: 'TDLean.PureReal.C.GFd_resp2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.GFd_resp2

/-- info: 'TDLean.PureReal.C.vp_FDl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_FDl

/-- info: 'TDLean.PureReal.C.vp_Zl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_Zl

/-- info: 'TDLean.PureReal.C.vp_LDmi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_LDmi

/-- info: 'TDLean.PureReal.C.dLL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLL

/-- info: 'TDLean.PureReal.C.rLft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rLft

/-- info: 'TDLean.PureReal.C.gf_lft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gf_lft
