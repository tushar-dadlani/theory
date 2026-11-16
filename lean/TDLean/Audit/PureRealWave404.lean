/-
  TDLean.Audit.PureRealWave404 -- axiom guards for: PureReal H304 (CSideV308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideV308

/-! ### PureReal H304 (CSideV308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.sideKv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideKv

/-- info: 'TDLean.PureReal.C.sideUv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUv

/-- info: 'TDLean.PureReal.C.side_v_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_v_alg

/-- info: 'TDLean.PureReal.C.mul_inv_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul_inv_im

/-- info: 'TDLean.PureReal.C.sideKv_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideKv_bd

/-- info: 'TDLean.PureReal.C.sideUv_ucOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUv_ucOn

/-- info: 'TDLean.PureReal.C.sideUv_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUv_deriv
