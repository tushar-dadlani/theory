/-
  TDLean.Audit.ConstructiveWave1373 -- axiom guards for: W1373: the contour symmetry for odd real characters.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl10

/-! ### W1373: the contour symmetry for odd real characters

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hf3Q_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hf3Q_abs

/-- info: 'TDLean.Constructive.Cx.lamOE_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamOE_refl

/-- info: 'TDLean.Constructive.Cx.lamOE'_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamOE'_refl

/-- info: 'TDLean.Constructive.Cx.wFh_odd_lamO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_odd_lamO

/-- info: 'TDLean.Constructive.Cx.windh_sym_lamO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym_lamO

/-- info: 'TDLean.Constructive.Cx.windh_sym_chi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym_chi3

/-- info: 'TDLean.Constructive.Cx.windh_sym_chi4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym_chi4

