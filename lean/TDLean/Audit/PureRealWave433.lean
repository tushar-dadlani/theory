/-
  TDLean.Audit.PureRealWave433 -- axiom guards for: PureReal H333 (CTuringGam308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringGam308

/-! ### PureReal H333 (CTuringGam308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.grow_neg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow_neg_le

/-- info: 'TDLean.PureReal.C.rGrow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rGrow

/-- info: 'TDLean.PureReal.C.grow_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow_lo

/-- info: 'TDLean.PureReal.C.grow_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow_hi

/-- info: 'TDLean.PureReal.C.rho63' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rho63

/-- info: 'TDLean.PureReal.C.grow_DB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow_DB

/-- info: 'TDLean.PureReal.C.grow_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow_abs

/-- info: 'TDLean.PureReal.C.grow_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow_bd

/-- info: 'TDLean.PureReal.C.grow2_GD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.grow2_GD
