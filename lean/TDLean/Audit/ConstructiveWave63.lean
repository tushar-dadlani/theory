/-
  TDLean.Audit.ConstructiveWave63 -- axiom guards for: Constructive ladder -- `−ζ'/ζ` through the
  Euler product: `G · ζ = −ζ'` and `(Φ + R) · ζ = −ζ'` on `Re s > 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogDeriv

/-! ### Constructive ladder -- `G = Σ_p log p p^{−s}/(1 − p^{−s})`, `G ζ = −ζ'`, `G = Φ + R`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.CauchySeq.lim_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CauchySeq.lim_add

/-- info: 'TDLean.Constructive.Cx.dsum_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_norm_le

/-- info: 'TDLean.Constructive.Cx.dlim_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dlim_norm_le

/-- info: 'TDLean.Constructive.Cx.zetaD_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_norm_le

/-- info: 'TDLean.Constructive.Cx.one_le_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_re

/-- info: 'TDLean.Constructive.Cx.npow_re_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_re_abs

/-- info: 'TDLean.Constructive.Cx.apartOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apartOne

/-- info: 'TDLean.Constructive.Cx.ui_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ui_spec

/-- info: 'TDLean.Constructive.Cx.ui_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ui_norm

/-- info: 'TDLean.Constructive.Cx.tG_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tG_bound

/-- info: 'TDLean.Constructive.Cx.rT_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rT_bound

/-- info: 'TDLean.Constructive.Cx.tG_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tG_split

/-- info: 'TDLean.Constructive.Cx.G_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_split

/-- info: 'TDLean.Constructive.Cx.euler_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.euler_G

/-- info: 'TDLean.Constructive.Cx.gz_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_bound

/-- info: 'TDLean.Constructive.Cx.G_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_zeta

/-- info: 'TDLean.Constructive.Cx.Phi_R_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Phi_R_zeta
