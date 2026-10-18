/-
  TDLean.Audit.ConstructiveWave59 -- axiom guards for: Constructive ladder -- an explicit lower
  bound for `|ζ(1+it)|`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLine

/-! ### Constructive ladder -- `|ζ(1+it)| ≥ c(m, T) > 0` for `1/(m+1) ≤ |t| ≤ T`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.normSq_le_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_le_sq

/-- info: 'TDLean.Constructive.Cx.etaD_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD_norm_le

/-- info: 'TDLean.Constructive.Cx.zetaC_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_norm_le

/-- info: 'TDLean.Constructive.Cx.zetaCD_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaCD_norm_le

/-- info: 'TDLean.Constructive.Cx.zetaC_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_rem

/-- info: 'TDLean.Constructive.Cx.zetaC_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_lip

/-- info: 'TDLean.Constructive.Cx.contra341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.contra341

/-- info: 'TDLean.Constructive.Cx.lineX_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineX_ge

/-- info: 'TDLean.Constructive.Cx.shift_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_bound

/-- info: 'TDLean.Constructive.Cx.line_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_core

/-- info: 'TDLean.Constructive.Cx.zeta_line_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_lower
