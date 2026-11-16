/-
  TDLean.Audit.PureRealWave402 -- axiom guards for: PureReal H302 (CSideIBP308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideIBP308

/-! ### PureReal H302 (CSideIBP308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.integral_add_fn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_add_fn

/-- info: 'TDLean.PureReal.C.lin_bdQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lin_bdQ

/-- info: 'TDLean.PureReal.C.sideWs_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideWs_bd

/-- info: 'TDLean.PureReal.C.sideWs_ucOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideWs_ucOn

/-- info: 'TDLean.PureReal.C.side_lin_ucOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_lin_ucOn

/-- info: 'TDLean.PureReal.C.sideUs_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUs_respects

/-- info: 'TDLean.PureReal.C.side_ibp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_ibp
