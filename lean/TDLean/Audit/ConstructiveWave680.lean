/-
  TDLean.Audit.ConstructiveWave680 -- axiom guards for: |Γ(u)|² ≤ |Γ(u+δ)|² e^{2(δ − δ Re log(u+δ) + 2ρ)} by
  Stirling (W680).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirRatio

/-! ### `R.arctan_mono`, `R.inv_anti`, `Cx.phk_shift_re`, `Cx.gam_stir_ratio` (W680)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.arctan_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_mono

/-- info: 'TDLean.Constructive.R.inv_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.inv_anti

/-- info: 'TDLean.Constructive.Cx.phk_shift_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phk_shift_re

/-- info: 'TDLean.Constructive.Cx.stir_quot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_quot

/-- info: 'TDLean.Constructive.Cx.gam_stir_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_stir_ratio
