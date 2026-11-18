/-
  TDLean.Audit.ConstructiveWave933 -- axiom guards for: the zero side of the three-function certificate (weil_gram3_zeros, weil_gram2_zeros_closed, weil_gram3_zeros_closed); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilGram3Z

/-! ### W933

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.weil_gram3_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram3_zeros

/-- info: 'TDLean.Constructive.Cx.weil_gram2_zeros_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2_zeros_closed

/-- info: 'TDLean.Constructive.Cx.weil_gram3_zeros_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram3_zeros_closed
