/-
  TDLean.Audit.ConstructiveWave1371 -- axiom guards for: W1371: the symmetry of the explicit-formula contour for L(s, chi).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl8

/-! ### W1371: the symmetry of the explicit-formula contour for L(s, chi)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uci_reflB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_reflB

/-- info: 'TDLean.Constructive.Cx.wsub_leC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsub_leC

/-- info: 'TDLean.Constructive.Cx.refl_ptC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_ptC

/-- info: 'TDLean.Constructive.Cx.rint_oddC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_oddC

/-- info: 'TDLean.Constructive.Cx.hfQ_absL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hfQ_absL

/-- info: 'TDLean.Constructive.Cx.lamE_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_refl

/-- info: 'TDLean.Constructive.Cx.lamE'_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE'_refl

/-- info: 'TDLean.Constructive.Cx.wFh_odd_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_odd_lam

/-- info: 'TDLean.Constructive.Cx.windh_sym_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym_lam

/-- info: 'TDLean.Constructive.Cx.windh_sym_chi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym_chi5

/-- info: 'TDLean.Constructive.Cx.windh_sym_chi8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_sym_chi8

