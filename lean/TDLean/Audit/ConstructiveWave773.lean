/-
  TDLean.Audit.ConstructiveWave773 -- axiom guards for: The box lemma behind Speiser's theorem, for a general function on one rectangle: Rouché's theorem for a
  homotopy (`Cx.rouche_hom`: if `‖G + s(F − G)‖ ≥ 1/(c+1)` on `∂r` for every rational `s ∈ [0, 1]` then
  `∮ F′/F = ∮ G′/G`), the pointwise bound (`Cx.speiser_pt`: `‖f‖ ≥ 1/(c₀+1)` and `Re u/f ≤ −1/(a+1)` keep the
  segment from `f` to `−u` at norm `≥ 1/(c+1)`), and `Cx.speiser_box`: if `‖F‖ ≥ 1/(c₀+1)` and
  `Re F′/F ≤ −1/(a+1)` on `∂r` then `∮ F″/F′ = ∮ F′/F`, the winding numbers of `F′` and `F` agree.
  General `F`, one rectangle, hypotheses on the boundary; no instance for `ζ` is built (the hypothesis fails at
  zeros on an edge on the critical line and is not known on horizontal edges); Speiser's theorem is not proved;
  not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpeiserBox

/-! ### W773

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.convex_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.convex_low

/-- info: 'TDLean.Constructive.Cx.BdHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BdHom

/-- info: 'TDLean.Constructive.Cx.sk_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sk_nonneg

/-- info: 'TDLean.Constructive.Cx.sk_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sk_le_one

/-- info: 'TDLean.Constructive.Cx.hom_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hom_chain

/-- info: 'TDLean.Constructive.Cx.rouche_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rouche_hom

/-- info: 'TDLean.Constructive.Cx.sb_alg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sb_alg1

/-- info: 'TDLean.Constructive.Cx.sb_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sb_alg2

/-- info: 'TDLean.Constructive.Cx.sb_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sb_re

/-- info: 'TDLean.Constructive.Cx.sp_qc_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_qc_le

/-- info: 'TDLean.Constructive.Cx.speiser_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser_pt

/-- info: 'TDLean.Constructive.Cx.SpPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SpPt

/-- info: 'TDLean.Constructive.Cx.BdSp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BdSp

/-- info: 'TDLean.Constructive.Cx.negone_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negone_le

/-- info: 'TDLean.Constructive.Cx.sp_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_hom

/-- info: 'TDLean.Constructive.Cx.speiser_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser_box
