/-
  TDLean.Audit.ConstructiveWave52 -- axiom guards for: Constructive ladder -- `ζ` continued to
  `Re s > 0`, with the pole at `1` explicit.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaCont

/-! ### Constructive ladder -- `ζ(s) = 1/(s−1) + η(s)`, `η` defined on `Re s > 0` including `s = 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.lnat_gap_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_gap_up

/-- info: 'TDLean.Constructive.Cx.psum_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_head

/-- info: 'TDLean.Constructive.Cx.psum_head_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_head_le

/-- info: 'TDLean.Constructive.Cx.phi_sub_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_sub_one_le

/-- info: 'TDLean.Constructive.Cx.bracket_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bracket_le

/-- info: 'TDLean.Constructive.Cx.cterm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_le

/-- info: 'TDLean.Constructive.Cx.dSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dSeq

/-- info: 'TDLean.Constructive.Cx.eta_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_spec

/-- info: 'TDLean.Constructive.Cx.eta_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_eqv

/-- info: 'TDLean.Constructive.Cx.eta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta

/-- info: 'TDLean.Constructive.Cx.zetaC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC

/-- info: 'TDLean.Constructive.Cx.eulerGamma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerGamma

/-- info: 'TDLean.Constructive.Cx.exp_neg_series' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_series

/-- info: 'TDLean.Constructive.Cx.psum_neg_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_neg_coef

/-- info: 'TDLean.Constructive.Cx.phi_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_identity

/-- info: 'TDLean.Constructive.Cx.cterm_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_identity

/-- info: 'TDLean.Constructive.Cx.dsum_cterm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_cterm

/-- info: 'TDLean.Constructive.Cx.zeta_eqv_zetaC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_eqv_zetaC
