/-
  TDLean.Constructive.CxSideRe -- **the real part of the first moment along a horizontal side** (W609, Turing's bound TB2,
  part 4).

  For the side `s = t + iy`, `t ∈ [x₁, x₂]`, and a rational centre `c₀ = a + ib`, the integrand of the weighted winding
  integral `∮ (s − c₀) F'/F ds` (`Cx.wF1`) has real part `(t − a) Re(F'/F) − (y − b) Im(F'/F)` on the side. With the
  integration by parts of W608 (`Cx.side_ibp`):

    **`Re ∫_side (s − c₀) F'/F ds = (x₂ − a) log|F(x₂ + iy)| − (x₁ − a) log|F(x₁ + iy)| − ∫_{x₁}^{x₂} log|F(t + iy)| dt
                                   − (y − b) · Im ∫_side F'/F ds`**   (`Cx.side_re_ibp`).

  The last term is `(y − b)` times the change of argument of `F` along the side, bounded by Backlund's estimate
  (`Cx.piece_global`); for the side at the height of `c₀` it vanishes. This is the form in which Turing's bound uses the
  horizontal sides.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideIBP

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The real part of the weighted integrand. -/
theorem wF1_re (F F' : Cx → Cx) (m : Nat) (c0 z : Cx) :
    R.Eqv (wF1 F F' m c0 z).re ((z.re + -c0.re) * (wF F F' m z).re + -((z.im + -c0.im) * (wF F F' m z).im)) :=
  R.eqv_refl _

section Side
variable {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)

include hF hy1 hy2 in
/-- **The real part of the first moment along a horizontal side.** -/
theorem side_re_ibp {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) {M : Nat} (hM : r.Bd M)
    {a b : Q} {Ba Bb : Nat} (ha0 : Q.Le (Q.abs a) (mq Ba)) (hb0 : Q.Le (Q.abs b) (mq Bb))
    {ωg ωw ω2 : Nat → Nat} (hg : UCI (fun t => wF1 F F' (E' + 1) (ctr a b) (hp y r.x1 r.x2 t)) M ωg)
    (hw : UCI (fun t => wF F F' (E' + 1) (hp y r.x1 r.x2 t)) M ωw) (h2 : R.UCOn (sideUs F r y c) M ω2) :
    R.Eqv (intI _ hg hM.x1 hM.x2).re
      ((R.ofQ r.x2 + -R.ofQ a) * sideUs F r y c (R.ofQ r.x2) + -((R.ofQ r.x1 + -R.ofQ a) * sideUs F r y c (R.ofQ r.x1)) +
        -R.integral h2 hM.x1 hM.x2 + -((R.ofQ y + -R.ofQ b) * (intI _ hw hM.x1 hM.x2).im)) := by
  obtain ⟨ω1, h1⟩ := side_lin_ucOn hF hy1 hy2 (E' + 1) M ha0
  have hI := side_ibp hF hy1 hy2 hE hlow hM ha0 h1 h2
  have hyM : Q.Le (Q.abs y) (mq M) := abs_between hy1 hy2 hM.y1 hM.y2
  have hyb : R.Le (R.abs (R.ofQ y + -R.ofQ b)) (R.ofQ (mq (M + Bb))) := lin_bdQ hb0 (R.abs_ofQ_le hyM)
  have s1 := R.integral_spec h1 hM.x1 hM.x2
  have s2 := R.integral_spec (imUCI hw) hM.x1 hM.x2
  have s4 := R.IsIntegralOn_add s1 (R.IsIntegralOn_neg (R.IsIntegralOn_smul (R.ofQ y + -R.ofQ b) hyb s2))
  have s5 := R.IsIntegralOn_congr_on (Q.le_of_lt r.hx) (g := fun t => (wF1 F F' (E' + 1) (ctr a b) (hp y r.x1 r.x2 t)).re)
    (fun q hq1 hq2 => by
      have hcl : R.Eqv (R.clampQ r.x1 r.x2 (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)
      refine R.eqv_symm (R.eqv_trans (wF1_re F F' (E' + 1) (ctr a b) (hp y r.x1 r.x2 (R.ofQ q))) ?_)
      exact R.add_respects (R.mul_respects (R.add_respects hcl (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) s4
  have hre : R.Eqv (intI _ hg hM.x1 hM.x2).re (R.integral h1 hM.x1 hM.x2 + -((R.ofQ y + -R.ofQ b) * (intI _ hw hM.x1 hM.x2).im)) :=
    R.integral_unique (R.integral_spec (reUCI hg) hM.x1 hM.x2) s5
  refine R.eqv_trans hre (R.eqv_trans (R.add_respects hI (R.eqv_refl _)) ?_)
  exact R.eqv_refl _

end Side

end Cx

end TDLean.Constructive
