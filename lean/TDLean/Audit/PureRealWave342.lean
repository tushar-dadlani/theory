/-
  TDLean.Audit.PureRealWave342 -- axiom guards for: PureReal H295 (CRH308Key308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRH308Key308

/-! ### PureReal H295 (CRH308Key308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rh3_apart_of_im_gapE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rh3_apart_of_im_gapE

/-- info: 'TDLean.PureReal.C.rhk_ex_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rhk_ex_add

/-- info: 'TDLean.PureReal.C.rhk_lt_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rhk_lt_cancel

/-- info: 'TDLean.PureReal.C.rhk_join' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rhk_join

/-- info: 'TDLean.PureReal.C.keyW3_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.keyW3_all

/-- info: 'TDLean.PureReal.C.keyW3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.keyW3

/-- info: 'TDLean.PureReal.C.hapW3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hapW3
