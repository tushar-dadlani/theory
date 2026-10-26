/-
  TDLean.Audit.ConstructiveWave459 -- axiom guards for: W459 (Hardy G6f): exponential Gaussian tails.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGaussTail

/-! ### W459 (Hardy G6f): exponential Gaussian tails

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HInt_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_tail

/-- info: 'TDLean.Constructive.Cx.LInt_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_tail

/-- info: 'TDLean.Constructive.Cx.gPh_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPh_tail

/-- info: 'TDLean.Constructive.Cx.gauss_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_window

