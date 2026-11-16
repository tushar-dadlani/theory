/-
  TDLean.Audit.PureRealWave434 -- axiom guards for: PureReal H334 (CCountSides308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCountSides308

/-! ### PureReal H334 (CCountSides308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.wk_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wk_resp

/-- info: 'TDLean.PureReal.C.rk_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rk_resp

/-- info: 'TDLean.PureReal.C.rhoA_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rhoA_resp

/-- info: 'TDLean.PureReal.C.phk_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phk_resp

/-- info: 'TDLean.PureReal.C.vpc_FD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vpc_FD

/-- info: 'TDLean.PureReal.C.hpc_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hpc_norm

/-- info: 'TDLean.PureReal.C.hpc_FD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hpc_FD
