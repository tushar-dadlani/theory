/-
  TDLean.Spectral.CClampedTower

  ORACLE: spectral-theory/CClampedTower.v

  What the Rocq file proves. For `F : ℂ → ℂ`, `z₀ : ℂ`, `0 < ε` with `6ε < Re z₀`, the clamped
  rescaling `Gclamp F z₀ ε w = F(ε · clampw 11 0 w + z₀)` (the clamp confines its argument to
  `‖v‖ ≤ 11/2`): `‖clampw 11 0 w‖ ≤ 11/2` (`clampw_mod55`), the argument of `F` stays in
  `Re > 0` (`Gclamp_pt_pos`); if `F` is ε-δ continuous at every point of `Re > 0`, `Gclamp` is
  `CcontC` (`Gclamp_cc`) and ε-δ continuous everywhere (`Gclamp_ptc`); `Gclamp w = F(εw + z₀)`
  for `‖w‖ < 5` (`Gclamp_val`); if `F` is differentiable at every point of `Re > 0`, `Gclamp`
  is differentiable at every `‖w‖ < 5` (`Gclamp_hol`).

  mathlib identifications. Under the hypotheses `Gclamp` is `Continuous`
  (`continuous_Gclamp`), agrees with `w ↦ F(εw + z₀)` on the closed ball of radius `11/2`
  (`Gclamp_eqOn`), has derivative `ε F'(εw + z₀)` and is `DifferentiableOn` and
  `AnalyticOnNhd` on the open ball of radius `11/2` (`Gclamp_hasDerivAt`,
  `Gclamp_differentiableOn`, `Gclamp_analyticOnNhd`).

  Findings. All true as stated. The continuity hypothesis `HFptc` is redundant: it follows from
  the differentiability hypothesis `HFhol` (`HFptc_of_HFhol`), so the header's "MEROMORPHIC F"
  is not what is assumed — `HFhol` makes `F` holomorphic on all of `Re > 0`; `Gclamp_cc'`,
  `Gclamp_ptc'` use `HFhol` only. The radii `5`, `4 + 1` are not sharp: the clamp is the
  identity on `‖w‖ ≤ 11/2` (`Gclamp_val'`) and `Gclamp` is holomorphic on `‖w‖ < 11/2`.
  `Gclamp_val` needs no hypothesis on `F`, `ε` or `z₀`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CClampCont
import TDLean.Spectral.CPtcontPath
import TDLean.Spectral.PerronRemovable
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.CClampedTower

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CCauchyAnalytic

/-- ORACLE: spectral-theory/CClampedTower.v : Gclamp. `F(ε · clampw 11 0 w + z₀)`. -/
noncomputable def Gclamp (F : ℂ → ℂ) (z0 : ℂ) (eps : ℝ) (w : ℂ) : ℂ :=
  F ((eps : ℂ) * clampw 11 0 w + z0)

/-- ORACLE: spectral-theory/CClampedTower.v : clampw_mod55. -/
theorem clampw_mod55 (w : ℂ) : ‖clampw 11 0 w‖ ≤ 11 / 2 := by
  have := clampw_mod (w0 := (0 : ℂ)) (by norm_num : (0 : ℝ) < 11) w
  simpa [rho] using this

/-- The clamp `clampw 11 0` is the identity on `‖w‖ ≤ 11/2`. -/
theorem clampw11_id {w : ℂ} (hw : ‖w‖ ≤ 11 / 2) : clampw 11 0 w = w := by
  rw [clampw, if_pos (by simpa [rho] using hw)]

section ClampedTower

variable {F : ℂ → ℂ} {z0 : ℂ} {eps : ℝ}

/-- The real part estimate: `‖v‖ ≤ 11/2` and `6ε < Re z₀` put `εv + z₀` in `Re > 0`. -/
theorem re_pos_of_norm_le (Heps : 0 < eps) (H6 : 6 * eps < z0.re) {v : ℂ}
    (hv : ‖v‖ ≤ 11 / 2) : 0 < ((eps : ℂ) * v + z0).re := by
  have h1 : ((eps : ℂ) * v + z0).re = eps * v.re + z0.re := by simp
  have h2 := neg_abs_le v.re
  have h3 := (abs_re_le_norm v).trans hv
  rw [h1]; nlinarith

/-- ORACLE: spectral-theory/CClampedTower.v : Gclamp_pt_pos. -/
theorem Gclamp_pt_pos (Heps : 0 < eps) (H6 : 6 * eps < z0.re) (w : ℂ) :
    0 < ((eps : ℂ) * clampw 11 0 w + z0).re :=
  re_pos_of_norm_le Heps H6 (clampw_mod55 w)

/-- Continuity of `Gclamp`, from continuity of `F` on `Re > 0`. -/
theorem continuous_Gclamp (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HF : ∀ z : ℂ, 0 < z.re → ContinuousAt F z) : Continuous (Gclamp F z0 eps) := by
  have hc : Continuous fun w => (eps : ℂ) * clampw 11 0 w + z0 :=
    (continuous_const.mul (CClampCont.continuous_clampw 11 0 (by norm_num))).add
      continuous_const
  exact continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w => (eps : ℂ) * clampw 11 0 w + z0)
      (HF _ (Gclamp_pt_pos Heps H6 w)) hc.continuousAt

/-- ORACLE: spectral-theory/CClampedTower.v : Gclamp_cc. -/
theorem Gclamp_cc (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFptc : ∀ z : ℂ, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e) :
    CcontC (Gclamp F z0 eps) :=
  CcontC_of_continuous (continuous_Gclamp Heps H6 fun z hz =>
    (CPtcontPath.ptcont_hyp_iff F z).1 (HFptc z hz))

/-- ORACLE: spectral-theory/CClampedTower.v : Gclamp_val. (No hypothesis needed.) -/
theorem Gclamp_val (w : ℂ) (Hw : ‖w‖ < 5) : Gclamp F z0 eps w = F ((eps : ℂ) * w + z0) := by
  rw [Gclamp, clampw11_id (by linarith)]

/-- `Gclamp_val` on the sharp closed ball `‖w‖ ≤ 11/2`. -/
theorem Gclamp_val' (w : ℂ) (Hw : ‖w‖ ≤ 11 / 2) :
    Gclamp F z0 eps w = F ((eps : ℂ) * w + z0) := by
  rw [Gclamp, clampw11_id Hw]

/-- `Gclamp = (w ↦ F(εw + z₀))` on `closedBall 0 (11/2)`. -/
theorem Gclamp_eqOn :
    Set.EqOn (Gclamp F z0 eps) (fun w => F ((eps : ℂ) * w + z0)) (closedBall 0 (11 / 2)) :=
  fun w hw => Gclamp_val' w (by simpa using hw)

/-- The derivative of `Gclamp` on the open ball of radius `11/2`. -/
theorem Gclamp_hasDerivAt {w : ℂ} {d : ℂ}
    (Hw : ‖w‖ < 11 / 2) (HF : HasDerivAt F d ((eps : ℂ) * w + z0)) :
    HasDerivAt (Gclamp F z0 eps) ((eps : ℂ) * d) w := by
  refine PerronRemovable.is_Cderiv_congr _ _ w _ (11 / 2 - ‖w‖) (by linarith)
    (fun w' hw' => Gclamp_val' w' ?_) (Holomorphic.Cderiv_comp_affine HF)
  have := norm_le_insert' w' w; linarith

/-- ORACLE: spectral-theory/CClampedTower.v : Gclamp_hol. -/
theorem Gclamp_hol (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFhol : ∀ z : ℂ, 0 < z.re → ∃ d, HasDerivAt F d z) (w : ℂ) (Hw : ‖w‖ < 4 + 1) :
    ∃ d, HasDerivAt (Gclamp F z0 eps) d w := by
  have hw : ‖w‖ ≤ 11 / 2 := by linarith
  obtain ⟨d, hd⟩ := HFhol _ (re_pos_of_norm_le Heps H6 hw)
  exact ⟨_, Gclamp_hasDerivAt (by linarith) hd⟩

/-- `Gclamp` is holomorphic on the open ball of radius `11/2`. -/
theorem Gclamp_differentiableOn (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFhol : ∀ z : ℂ, 0 < z.re → ∃ d, HasDerivAt F d z) :
    DifferentiableOn ℂ (Gclamp F z0 eps) (ball 0 (11 / 2)) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  obtain ⟨d, hd⟩ := HFhol _ (re_pos_of_norm_le Heps H6 hw.le)
  exact (Gclamp_hasDerivAt hw hd).differentiableAt.differentiableWithinAt

/-- `Gclamp` is analytic on the open ball of radius `11/2`. -/
theorem Gclamp_analyticOnNhd (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFhol : ∀ z : ℂ, 0 < z.re → ∃ d, HasDerivAt F d z) :
    AnalyticOnNhd ℂ (Gclamp F z0 eps) (ball 0 (11 / 2)) :=
  (Gclamp_differentiableOn Heps H6 HFhol).analyticOnNhd isOpen_ball

/-- ORACLE: spectral-theory/CClampedTower.v : Gclamp_ptc. -/
theorem Gclamp_ptc (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFptc : ∀ z : ℂ, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e) (w2 : ℂ) (e : ℝ) (He : 0 < e) :
    ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del →
      ‖Gclamp F z0 eps w - Gclamp F z0 eps w2‖ < e :=
  (CPtcontPath.ptcont_hyp_iff _ w2).2
    ((continuous_Gclamp Heps H6 fun z hz =>
      (CPtcontPath.ptcont_hyp_iff F z).1 (HFptc z hz)).continuousAt) e He

/-- Finding: `HFptc` follows from `HFhol` (differentiable ⇒ continuous). -/
theorem HFptc_of_HFhol (HFhol : ∀ z : ℂ, 0 < z.re → ∃ d, HasDerivAt F d z) :
    ∀ z : ℂ, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e := fun z hz => by
  obtain ⟨d, hd⟩ := HFhol z hz
  exact (CPtcontPath.ptcont_hyp_iff F z).2 hd.continuousAt

/-- `Gclamp_cc` from the differentiability hypothesis alone. -/
theorem Gclamp_cc' (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFhol : ∀ z : ℂ, 0 < z.re → ∃ d, HasDerivAt F d z) : CcontC (Gclamp F z0 eps) :=
  Gclamp_cc Heps H6 (HFptc_of_HFhol HFhol)

/-- `Gclamp_ptc` from the differentiability hypothesis alone. -/
theorem Gclamp_ptc' (Heps : 0 < eps) (H6 : 6 * eps < z0.re)
    (HFhol : ∀ z : ℂ, 0 < z.re → ∃ d, HasDerivAt F d z) (w2 : ℂ) (e : ℝ) (He : 0 < e) :
    ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del →
      ‖Gclamp F z0 eps w - Gclamp F z0 eps w2‖ < e :=
  Gclamp_ptc Heps H6 (HFptc_of_HFhol HFhol) w2 e He

end ClampedTower

end TDLean.Spectral.CClampedTower
