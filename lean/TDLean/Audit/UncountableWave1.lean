/-
  TDLean.Audit.UncountableWave1 -- axiom guards for: ℚ countable, ℝ uncountable (Cantor), a real apart from
  every rational -- all with no axioms at all.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Uncountable

/-! ### Countable and uncountable

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Count.dec_enc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Count.dec_enc

/-- info: 'TDLean.PureReal.Count.dec_enc'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Count.dec_enc'

/-- info: 'TDLean.PureReal.Count.qOf_qIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Count.qOf_qIdx

/-- info: 'TDLean.PureReal.Cantor.reg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cantor.reg

/-- info: 'TDLean.PureReal.Cantor.apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cantor.apart

/-- info: 'TDLean.PureReal.Cantor.diag_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cantor.diag_nonneg

/-- info: 'TDLean.PureReal.Cantor.diag_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cantor.diag_le_one

/-- info: 'TDLean.PureReal.Cantor.cantor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cantor.cantor

/-- info: 'TDLean.PureReal.Cantor.irr_apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Cantor.irr_apart
