/-
  TDLean.Audit.PureRealWave594 -- axiom guards for: move 12, PManinStep.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PManinStep

/-! ### move 12, PManinStep

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Manin.Dl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.Dl

/-- info: 'TDLean.PureReal.Manin.cp_nc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.cp_nc

/-- info: 'TDLean.PureReal.Manin.rB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.rB

/-- info: 'TDLean.PureReal.Manin.sB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.sB

/-- info: 'TDLean.PureReal.Manin.rs_bez' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.rs_bez

/-- info: 'TDLean.PureReal.Manin.h2_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.h2_inv

/-- info: 'TDLean.PureReal.Manin.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.step

/-- info: 'TDLean.PureReal.Manin.rec_new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.rec_new

/-- info: 'TDLean.PureReal.Manin.rec_old' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.rec_old

/-- info: 'TDLean.PureReal.Manin.Inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.Inv

/-- info: 'TDLean.PureReal.Manin.inv_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.inv_all

/-- info: 'TDLean.PureReal.Manin.quad_law' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Manin.quad_law
