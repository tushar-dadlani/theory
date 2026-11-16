/-
  TDLean.PureReal.CSideRe308 -- **H303: the real part of the first moment along a horizontal side, with no axioms at all** (the parts of `TDLean.Constructive.CxSideRe` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave403.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideIBP308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- The real part of the weighted integrand. -/
theorem wF1_re (F F' : C → C) (m : Nat) (c0 z : C) :
    R.Eqv (wF1 F F' m c0 z).re ((z.re + -c0.re) * (wF F F' m z).re + -((z.im + -c0.im) * (wF F F' m z).im)) :=
  R.eqv_refl _

section Side
variable {r : Rct} {F F' : C → C} (hF : HoloR r F F') {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)

include hF hy1 hy2 in
/-- **The real part of the first moment along a horizontal side.** -/
theorem side_re_ibp {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (F (hp y r.x1 r.x2 t)))) {M : Nat} (hM : r.Bd M)
    {a b : Q} {Ba Bb : Nat} (ha0 : Q.Le (Q.abs a) (qn Ba)) (hb0 : Q.Le (Q.abs b) (qn Bb))
    {ωg ωw ω2 : Nat → Nat} (hg : UCI (fun t => wF1 F F' (E' + 1) (ctr a b) (hp y r.x1 r.x2 t)) M ωg)
    (hw : UCI (fun t => wF F F' (E' + 1) (hp y r.x1 r.x2 t)) M ωw) (h2 : R.UCOn (sideUs F r y c) M ω2) :
    R.Eqv (intI _ hg hM.x1 hM.x2).re
      ((R.ofQ r.x2 + -R.ofQ a) * sideUs F r y c (R.ofQ r.x2) + -((R.ofQ r.x1 + -R.ofQ a) * sideUs F r y c (R.ofQ r.x1)) +
        -R.integral h2 hM.x1 hM.x2 + -((R.ofQ y + -R.ofQ b) * (intI _ hw hM.x1 hM.x2).im)) := by
  obtain ⟨ω1, h1⟩ := side_lin_ucOn hF hy1 hy2 (E' + 1) M ha0
  have hI := side_ibp hF hy1 hy2 hE hlow hM ha0 h1 h2
  have hyM : Q.Le (Q.abs y) (qn M) := abs_between hy1 hy2 hM.y1 hM.y2
  have hyb : R.Le (R.abs (R.ofQ y + -R.ofQ b)) (R.ofQ (qn (M + Bb))) := lin_bdQ hb0 (R.abs_ofQ_le hyM)
  have s1 := R.integral_spec h1 hM.x1 hM.x2
  have s2 := R.integral_spec (imUCI hw) hM.x1 hM.x2
  have s4 := R.IsIntegralOn_add s1 (R.IsIntegralOn_neg (R.IsIntegralOn_smul (R.ofQ y + -R.ofQ b) hyb s2))
  have s5 := R.IsIntegralOn_congr_on (Q.le_of_lt' r.hx) (g := fun t => (wF1 F F' (E' + 1) (ctr a b) (hp y r.x1 r.x2 t)).re)
    (fun q hq1 hq2 => by
      have hcl : R.Eqv (R.clampQ r.x1 r.x2 (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)
      refine R.eqv_symm (R.eqv_trans (wF1_re F F' (E' + 1) (ctr a b) (hp y r.x1 r.x2 (R.ofQ q))) ?_)
      exact R.add_respects (R.mul_respects (R.add_respects hcl (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) s4
  have hre : R.Eqv (intI _ hg hM.x1 hM.x2).re (R.integral h1 hM.x1 hM.x2 + -((R.ofQ y + -R.ofQ b) * (intI _ hw hM.x1 hM.x2).im)) :=
    R.integral_unique (R.integral_spec (reUCI hg) hM.x1 hM.x2) s5
  refine R.eqv_trans hre (R.eqv_trans (R.add_respects hI (R.eqv_refl _)) ?_)
  exact R.eqv_refl _

end Side

end C

end TDLean.PureReal
