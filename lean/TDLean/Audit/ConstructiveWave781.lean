/-
  TDLean.Audit.ConstructiveWave781 -- axiom guards for: The functional equation for the logarithmic derivative, in the strip: `Cx.gaJ` (`Γ(w)` is apart from `0` on
  every strip `Re w ≥ 1/(j+1)`, by the shift to `Re ≥ 1/4`), `Cx.aZ_of_xi` (`ζ(2w)` apart from `0` wherever `ξ(w)`
  is), **`Cx.logd_fe`**: `(ψ(w) + 2ζ′/ζ(2w)) + (ψ(1/2 − w) + 2ζ′/ζ(1 − 2w)) = 2 log π` wherever `ξ(w)` is apart
  from `0` (from `Cx.xi_logd` at `w` and `1/2 − w`, `ξ(1/2 − w) = ξ(w)`, `ξ′(1/2 − w) = −ξ′(w)`), `Cx.fd_strip`
  (the domain conditions for `0 < Re w < 1/2`, `|Im w|` bounded below), `Cx.logd_fe_strip`, `Cx.re_two_real`.
  An identity between functions already defined; first piece of the route R6 only: Speiser's theorem is not
  proved (missing: `ζ′/ζ` on `Re s ≤ 0`, good heights, indentation at zeros, the converse); not progress on the
  Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogdFE

/-! ### W781

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gaJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaJ

/-- info: 'TDLean.Constructive.Cx.aZ_of_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aZ_of_xi

/-- info: 'TDLean.Constructive.Cx.lf1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lf1_alg

/-- info: 'TDLean.Constructive.Cx.lf2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lf2_alg

/-- info: 'TDLean.Constructive.Cx.lf3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lf3_alg

/-- info: 'TDLean.Constructive.Cx.lf_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lf_alg

/-- info: 'TDLean.Constructive.Cx.logd_fe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_fe

/-- info: 'TDLean.Constructive.Cx.fd_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_far

/-- info: 'TDLean.Constructive.Cx.fd_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_strip

/-- info: 'TDLean.Constructive.Cx.logd_fe_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_fe_strip

/-- info: 'TDLean.Constructive.Cx.re_two_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_two_real
