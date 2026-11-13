/-
  TDLean.Audit.ConstructiveWave782 -- axiom guards for: The sign of `Re ζ′/ζ(s) + Re ζ′/ζ(1 − s)` in the critical strip for `|Im s| ≥ 12` (`w = s/2`): `R.sign_alg`,
  `Cx.psi_re_strip` (`Re ψ(w) ≥ pl − 2/(B+1)` for `0 < Re w ≤ 1/2`, `|Im w| ≥ B + 1`, from a bound on
  `1 ≤ Re ≤ 3/2` and `ψ(w) = ψ(w + 1) − 1/w`), **`Cx.logd_fe_sign`** (generic bound
  `Re 2ζ′/ζ(2w) + Re 2ζ′/ζ(1 − 2w) ≤ 2·1.145 − 2(pl − 2/(B+1))` wherever `ξ(w)` is apart from `0`), `Cx.psiRe6`
  (`Re ψ ≥ 1.64` on `1 ≤ Re ≤ 3/2`, `|Im| ≥ 6`, one rational check), **`Cx.logd_fe_sign12`** (the sum is `≤ −3/10`
  for `|Im w| ≥ 6`). A tool for the route R6: the threshold `12` is what the crude bound gives (the sign changes
  near `6.29`, not proved); the sum being negative does not give the sign of `Re ζ′/ζ(s)` alone, which needs
  the sign of `Re ξ′/ξ(s)` left of the line, where RH enters; Speiser's theorem is not proved; not progress on
  the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogdFESign

/-! ### W782

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sign_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sign_alg

/-- info: 'TDLean.Constructive.Cx.psi_re_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_re_strip

/-- info: 'TDLean.Constructive.Cx.le_of_sub_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_sub_ge

/-- info: 'TDLean.Constructive.Cx.logd_fe_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_fe_sign

/-- info: 'TDLean.Constructive.Cx.psiRe6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRe6

/-- info: 'TDLean.Constructive.Cx.logd_fe_sign12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_fe_sign12
