/-
  TDLean.Audit.ConstructiveWave316 -- axiom guards for: Constructive ladder -- W316: explicit formula EF7d-a, vertical cuts and the conjugate rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFJoin1

/-! ### Constructive ladder -- W316: explicit formula EF7d-a, vertical cuts and the conjugate rectangle

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rint_hsplit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_hsplit

/-- info: 'TDLean.Constructive.Cx.uci_refl0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_refl0

/-- info: 'TDLean.Constructive.Cx.intI_refl0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_refl0

/-- info: 'TDLean.Constructive.Cx.intI_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_conj

/-- info: 'TDLean.Constructive.Cx.intI_negc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_negc

/-- info: 'TDLean.Constructive.Cx.vp_conj_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_conj_refl

/-- info: 'TDLean.Constructive.Cx.rint_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_conj
