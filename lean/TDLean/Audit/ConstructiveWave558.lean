/-
  TDLean.Audit.ConstructiveWave558 -- axiom guards for: Selberg F10: the sign link for F_K.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWire5

/-! ### Selberg F10: the sign link for F_K

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ptE1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptE1

/-- info: 'TDLean.Constructive.Cx.ptE2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptE2

/-- info: 'TDLean.Constructive.Cx.ptE2_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptE2_nonneg

/-- info: 'TDLean.Constructive.Cx.molL_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.molL_norm_le

/-- info: 'TDLean.Constructive.Cx.molL_normSq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.molL_normSq_le

/-- info: 'TDLean.Constructive.Cx.exp_ty_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ty_le

/-- info: 'TDLean.Constructive.Cx.pt_FK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_FK

/-- info: 'TDLean.Constructive.Cx.link_FK_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.link_FK_pos

/-- info: 'TDLean.Constructive.Cx.link_FK_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.link_FK_neg

