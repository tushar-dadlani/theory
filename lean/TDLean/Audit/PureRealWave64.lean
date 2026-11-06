/-
  TDLean.Audit.PureRealWave64 -- axiom guards for: H26: CBox.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CBox

/-! ### H26: CBox

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ctr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ctr

/-- info: 'TDLean.PureReal.C.Box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Box

/-- info: 'TDLean.PureReal.C.clampSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clampSq

/-- info: 'TDLean.PureReal.C.clampSq_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clampSq_respects

/-- info: 'TDLean.PureReal.C.q_lohi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_lohi

/-- info: 'TDLean.PureReal.C.box_coord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.box_coord

/-- info: 'TDLean.PureReal.C.clampSq_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clampSq_box

/-- info: 'TDLean.PureReal.C.coord_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.coord_in

/-- info: 'TDLean.PureReal.C.clampSq_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clampSq_eqv

/-- info: 'TDLean.PureReal.C.DB_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DB_box

/-- info: 'TDLean.PureReal.C.tot_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tot_hasDeriv

/-- info: 'TDLean.PureReal.C.tot_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tot_respects
