/-
  TDLean.Audit.PureRealWave426 -- axiom guards for: PureReal H326 (CMomSand308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMomSand308

/-! ### PureReal H326 (CMomSand308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.wdiff_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wdiff_alg

/-- info: 'TDLean.PureReal.C.cmomsa_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cmomsa_re1

/-- info: 'TDLean.PureReal.C.wdiff_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wdiff_bd

/-- info: 'TDLean.PureReal.C.re_close_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.re_close_lo

/-- info: 'TDLean.PureReal.C.re_close_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.re_close_hi

/-- info: 'TDLean.PureReal.C.q_sand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_sand

/-- info: 'TDLean.PureReal.C.q_geo1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_geo1

/-- info: 'TDLean.PureReal.C.q_geo2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_geo2

/-- info: 'TDLean.PureReal.C.q_geo3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_geo3

/-- info: 'TDLean.PureReal.C.ms_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ms_le

/-- info: 'TDLean.PureReal.C.near_tri' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.near_tri

/-- info: 'TDLean.PureReal.C.mom_sand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mom_sand
