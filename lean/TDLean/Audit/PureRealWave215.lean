/-
  TDLean.Audit.PureRealWave215 -- axiom guards for: PureReal H175 (CRouchePoly308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRouchePoly308

/-! ### PureReal H175 (CRouchePoly308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rp_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rp_re2

/-- info: 'TDLean.PureReal.C.ucs_of_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ucs_of_lip

/-- info: 'TDLean.PureReal.C.in_ballR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.in_ballR

/-- info: 'TDLean.PureReal.C.poly_der_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.poly_der_bd

/-- info: 'TDLean.PureReal.C.polyHolo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.polyHolo

/-- info: 'TDLean.PureReal.C.poly_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.poly_count

/-- info: 'TDLean.PureReal.C.le_add_left'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_add_left'

/-- info: 'TDLean.PureReal.C.rou_lowG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rou_lowG

/-- info: 'TDLean.PureReal.C.rou_lowF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rou_lowF

/-- info: 'TDLean.PureReal.C.rouche_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rouche_count
