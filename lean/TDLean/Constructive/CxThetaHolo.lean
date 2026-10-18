/-
  TDLean.Constructive.CxThetaHolo -- **the `θ`-form of Newman's function is differentiable**.

  With `R` differentiable on `Re s > 1/2` (`Cx.Rh_hasDeriv`):
  * away from `s = 1`: **`Φ_C = −ζ_C'/ζ_C − R` has a derivative** on `‖s − z₀‖ ≤ 1/(8m+8)`
    wherever `ζ_C` is apart from `0` (`Cx.phiTheta_holo`), and there it is `PhiC`
    (`Cx.phiTheta_eq_PhiC`), hence `Φ = Σ_p log p · p^{−s}` on `Re s > 1` (`Cx.PhiC_eq_Phi`);
  * near `s = 1`: **`Ψ = −ζ'/ζ − 1/(s−1) − R` has a derivative** on `‖s − 1‖ ≤ 1/(8m+8)`
    (`Cx.psiTheta_holo`), and there it is `PsiOne` (`Cx.psiTheta_eq_PsiOne`), so
    `Ψ(s) + 1/(s−1) = Φ(s)` on `Re s > 1` (`Cx.PsiOne_eq`).
  Together with `Cx.logDeriv_holo` / `Cx.psiPole_holo` (the `ψ`-form, no `R`) both forms of
  Newman's function are available.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRDeriv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Away from `s = 1` -/

section
variable {j S k : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box x0 y0 w s → CDom j S k s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)
  {j' : Nat} (hR : ∀ s, D8 (ctr x0 y0) m s → RHalf j' s)

include hDB in
/-- **`Φ_C = −ζ_C'/ζ_C − R` is differentiable** near `z₀`, given `ζ_C` apart from `0` there with
  the rate `1/(K+1)` and `Re s > 1/2` on the disk. -/
theorem phiTheta_holo {K : Nat} (ha : ∀ s, D8 (ctr x0 y0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (zT hw hbox s))) :
    ∃ ω, HasDerivOnD (D8 (ctr x0 y0) m)
      (fun s hs => -(zTD hw hbox s * inv (zT hw hbox s) ⟨K, ha s hs⟩) + -Rh j' s (hR s hs))
      (fun s hs => -(Sdd (zT_uc hw hbox hDB) (fun s _ => zT_bd hw hbox s) s hs *
          inv (zT hw hbox s) ⟨K, ha s hs⟩ +
        zTD hw hbox s * -(zTD hw hbox s * (inv (zT hw hbox s) ⟨K, ha s hs⟩ *
          inv (zT hw hbox s) ⟨K, ha s hs⟩))) + -RhD j' s (hR s hs)) ω := by
  obtain ⟨_, hL⟩ := logDeriv_holo hw hbox hDB ha
  have hRd := negD (hasDerivOnD_mono hR (Rh_hasDeriv j'))
  exact ⟨_, addD hL hRd⟩

include hDB in
/-- On the disk the clamped function is **`Φ_C`**. -/
theorem phiTheta_eq_PhiC {K : Nat} (ha : ∀ s, D8 (ctr x0 y0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (zT hw hbox s))) (s : Cx) (hs : D8 (ctr x0 y0) m s)
    (a : Apart0 (zetaC j S s (hbox s (DB_box hDB (D8_DB hs))).1.1
      (hbox s (DB_box hDB (D8_DB hs))).1.2 ⟨k, (hbox s (DB_box hDB (D8_DB hs))).2⟩)) :
    Eqv (-(zTD hw hbox s * inv (zT hw hbox s) ⟨K, ha s hs⟩) + -Rh j' s (hR s hs))
      (PhiC s (hbox s (DB_box hDB (D8_DB hs))) (hR s hs) a) := by
  have hb := DB_box hDB (D8_DB hs)
  have e := clampSq_eqv hb
  exact add_respects (neg_respects (mul_respects (zetaCD_resp (hbox _ (clampSq_box hw s))
    (hbox s hb) e) (inv_resp (zetaC_resp (hbox _ (clampSq_box hw s)) (hbox s hb) e) _ _)))
    (eqv_refl _)

end

/-! ## Near `s = 1` -/

section
variable {j S : Nat} {w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box 1 0 w s → EDom j S s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)
  {j' : Nat} (hR : ∀ s, D8 (ctr 1 0) m s → RHalf j' s)

include hDB in
/-- **`Ψ = −ζ'/ζ − 1/(s−1) − R` is differentiable** on `‖s − 1‖ ≤ 1/(8m+8)`. -/
theorem psiTheta_holo {K : Nat} (ha : ∀ s, D8 (ctr 1 0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (pDen hw hbox s))) :
    ∃ G ω, HasDerivOnD (D8 (ctr 1 0) m)
      (fun s hs => -(pNum hw hbox s * inv (pDen hw hbox s) ⟨K, ha s hs⟩) + -Rh j' s (hR s hs))
      G ω := by
  obtain ⟨_, _, hP⟩ := psiPole_holo hw hbox hDB ha
  have hRd := negD (hasDerivOnD_mono hR (Rh_hasDeriv j'))
  exact ⟨_, _, addD hP hRd⟩

include hDB in
/-- On the disk the clamped function is **`PsiOne`**. -/
theorem psiTheta_eq_PsiOne {K : Nat} (ha : ∀ s, D8 (ctr 1 0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (pDen hw hbox s))) (s : Cx) (hs : D8 (ctr 1 0) m s)
    (b : Apart0 (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
      eta j S s (hbox s (DB_box hDB (D8_DB hs))).1 (hbox s (DB_box hDB (D8_DB hs))).2)) :
    Eqv (-(pNum hw hbox s * inv (pDen hw hbox s) ⟨K, ha s hs⟩) + -Rh j' s (hR s hs))
      (PsiOne s (hbox s (DB_box hDB (D8_DB hs))) (hR s hs) b) := by
  have hb := DB_box hDB (D8_DB hs)
  have e := clampSq_eqv hb
  have e1 : Eqv (eT hw hbox s) (eta j S s (hbox s hb).1 (hbox s hb).2) := eta_eqv _ _ _ _ e
  have e2 : Eqv (eTD hw hbox s) (etaD j S s (hbox s hb).1 (hbox s hb).2) := etaD_eqv _ _ _ _ e
  exact add_respects (neg_respects (mul_respects
    (add_respects e1 (mul_respects (eqv_refl _) e2))
    (inv_resp (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)) _ _))) (eqv_refl _)

end

end Cx

end TDLean.Constructive
