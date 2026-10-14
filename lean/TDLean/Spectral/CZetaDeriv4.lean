/-
  TDLean.Spectral.CZetaDeriv4

  ORACLE: spectral-theory/CZetaDeriv4.v

  WHAT THE ROCQ FILE PROVES. One result, `d2gtermC_cv`: for `Re s > 0`, `s ≠ 1`, the series
  `∑ d2gtermC s n` of structural second-derivative terms (`CZetaTerm2`) converges (partial
  sums, Rocq `Cseries_cv`), by comparison with `2 · d2bound s n` (`Cmod_d2gtermC_bound`,
  `d2bound_sum_cv`). The header calls this "the analytic-part convergence for ζ''", but the
  file does not identify the limit.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Cseries_cv` as in `CSeries` (the convergence is
  absolute: `CZetaTerm2.summable_d2gtermC`). Beyond Rocq, the limit is named. With
  `d2gtermC s n = deriv² (TDLean.Zeta.zetaDiff · n) s` (`CZetaTerm2`), termwise
  differentiation (Weierstrass: `tendstoUniformlyOn_tsum_nat` on a ball, then
  `TendstoLocallyUniformlyOn.deriv` twice) gives
  `HasSum (d2gtermC s) (deriv (deriv TDLean.Zeta.zetaDiffSum) s)` (`hasSum_d2gtermC`), hence
  for the repository's continuation `ζ = TDLean.Zeta.zetaCont = 1/(s−1) + zetaDiffSum`:
  `ζ''(s) = 2/(s−1)³ + ∑ d2gtermC s n` on `Re s > 0`, `s ≠ 1` (`deriv_deriv_zetaCont`).
  So the header's description is now a theorem.

  FINDINGS. True as stated. Nothing about ζ's zeros.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaTerm2
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace TDLean.Spectral.CZetaDeriv4

open Complex Finset Filter Topology TDLean.Spectral.CZetaTerm2 TDLean.Zeta

/-- ORACLE: spectral-theory/CZetaDeriv4.v : d2gtermC_cv. -/
theorem d2gtermC_cv (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    ∃ D2, CSeries.Cseries_cv (d2gtermC s) D2 :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_d2gtermC s hs0 hs1).hasSum⟩

/-- Termwise: on `Re s > 0` the second derivatives of the partial sums of `zetaDiff` tend to
    the second derivative of `zetaDiffSum`. -/
theorem tendsto_deriv_deriv_partial {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N => ∑ n ∈ range N, deriv (deriv fun w => zetaDiff w n) s) atTop
      (𝓝 (deriv (deriv zetaDiffSum) s)) := by
  set σ : ℝ := s.re / 2
  have hσ : 0 < σ := by positivity
  set ρ : ℝ := min σ 1
  have hρ : 0 < ρ := lt_min hσ one_pos
  set B := Metric.ball s ρ
  have hB : IsOpen B := Metric.isOpen_ball
  have hsB : s ∈ B := Metric.mem_ball_self hρ
  have hdist : ∀ w ∈ B, ‖w - s‖ < ρ := fun w hw => by
    rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hre : ∀ w ∈ B, σ < w.re := by
    intro w hw
    have h2 : |(w - s).re| ≤ ‖w - s‖ := Complex.abs_re_le_norm _
    have h3 : ρ ≤ σ := min_le_left _ _
    rw [sub_re] at h2
    have := (abs_lt.mp (h2.trans_lt (hdist w hw))).1
    simp only [σ] at h3 ⊢; linarith
  have hnorm : ∀ w ∈ B, ‖w‖ ≤ ‖s‖ + 1 := by
    intro w hw
    have h3 : ρ ≤ 1 := min_le_right _ _
    calc ‖w‖ = ‖s + (w - s)‖ := by ring_nf
      _ ≤ ‖s‖ + ‖w - s‖ := norm_add_le _ _
      _ ≤ ‖s‖ + 1 := by linarith [hdist w hw]
  have hbd : ∀ (n : ℕ), ∀ w ∈ B, ‖zetaDiff w n‖ ≤ (‖s‖ + 1) * ((n : ℝ) + 1) ^ (-σ - 1) := by
    intro n w hw
    have hw0 : 0 < w.re := hσ.trans (hre w hw)
    calc _ ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) := norm_zetaDiff_le hw0 n
      _ ≤ _ := mul_le_mul (hnorm w hw)
          (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith [hre w hw]))
          (by positivity) (by positivity)
  have hsum : Summable fun n : ℕ => (‖s‖ + 1) * ((n : ℝ) + 1) ^ (-σ - 1) :=
    (summable_rpow_shift hσ).mul_left _
  have hU : TendstoUniformlyOn (fun N w => ∑ n ∈ range N, zetaDiff w n) zetaDiffSum atTop B :=
    tendstoUniformlyOn_tsum_nat hsum hbd
  have hdiffn : ∀ n, DifferentiableOn ℂ (fun w => zetaDiff w n) B := fun n w hw =>
    (differentiableAt_zetaDiff n (hσ.trans (hre w hw))).differentiableWithinAt
  have hF : ∀ N, DifferentiableOn ℂ (fun w => ∑ n ∈ range N, zetaDiff w n) B := fun N =>
    DifferentiableOn.fun_sum fun n _ => hdiffn n
  have h1 := hU.tendstoLocallyUniformlyOn.deriv (Eventually.of_forall hF) hB
  have h2 := h1.deriv (Eventually.of_forall fun N => (hF N).deriv hB) hB
  have h3 := h2.tendsto_at hsB
  refine h3.congr fun N => ?_
  simp only [Function.comp]
  have hev : deriv (fun w => ∑ n ∈ range N, zetaDiff w n) =ᶠ[𝓝 s]
      fun w => ∑ n ∈ range N, deriv (fun w => zetaDiff w n) w := by
    filter_upwards [hB.mem_nhds hsB] with w hw
    exact deriv_fun_sum fun n _ => (hdiffn n).differentiableAt (hB.mem_nhds hw)
  rw [hev.deriv_eq]
  exact deriv_fun_sum fun n _ => ((hdiffn n).deriv hB).differentiableAt (hB.mem_nhds hsB)

/-- The limit of `d2gtermC_cv`, named: `∑ d2gtermC s n = (zetaDiffSum)''(s)`
    (`Re s > 0`, `s ≠ 1`). -/
theorem hasSum_d2gtermC (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    HasSum (d2gtermC s) (deriv (deriv zetaDiffSum) s) := by
  rw [(summable_d2gtermC s hs0 hs1).hasSum_iff_tendsto_nat]
  refine (tendsto_deriv_deriv_partial hs0).congr fun N => ?_
  exact sum_congr rfl fun n _ => d2gtermC_eq_deriv_deriv_zetaDiff s n hs1

/-- `ζ''(s) = 2/(s−1)³ + ∑ d2gtermC s n` for the repository's continuation
    `TDLean.Zeta.zetaCont`, on `Re s > 0`, `s ≠ 1`. -/
theorem deriv_deriv_zetaCont (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    deriv (deriv zetaCont) s = 2 / (s - 1) ^ 3 + ∑' n, d2gtermC s n := by
  rw [(hasSum_d2gtermC s hs0 hs1).tsum_eq]
  set U : Set ℂ := {w | 0 < w.re} ∩ {w | w ≠ 1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hs : s ∈ U := ⟨hs0, fun h => hs1 (by rw [h]; ring)⟩
  have hDo : DifferentiableOn ℂ zetaDiffSum {w : ℂ | 0 < w.re} := differentiableOn_zetaDiffSum
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd1 : ∀ w ∈ U, HasDerivAt zetaCont (-((w - 1) ^ 2)⁻¹ + deriv zetaDiffSum w) w := by
    intro w hw
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 hw.2
    have hA : HasDerivAt (fun w : ℂ => 1 / (w - 1)) (-((w - 1) ^ 2)⁻¹) w := by
      have := (hasDerivAt_inv hw1).comp w
        ((hasDerivAt_id w).sub_const (1 : ℂ))
      convert this using 1
      · funext x; simp [one_div]
      · simp
    have hB := (hDo.differentiableAt (hopen.mem_nhds hw.1)).hasDerivAt
    exact hA.add hB
  have hev : deriv zetaCont =ᶠ[𝓝 s] fun w => -((w - 1) ^ 2)⁻¹ + deriv zetaDiffSum w := by
    filter_upwards [hUo.mem_nhds hs] with w hw
    exact (hd1 w hw).deriv
  rw [hev.deriv_eq]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs.2
  have hP : HasDerivAt (fun w : ℂ => -((w - 1) ^ 2)⁻¹) (2 / (s - 1) ^ 3) s := by
    have h := ((((hasDerivAt_id s).sub_const (1 : ℂ)).pow 2).inv (pow_ne_zero 2 hs1')).neg
    convert h using 1
    simp only [id_eq, Pi.pow_apply]; field_simp; ring
  have hQ := ((hDo.deriv hopen).differentiableAt (hopen.mem_nhds hs0)).hasDerivAt
  exact (hP.add hQ).deriv

end TDLean.Spectral.CZetaDeriv4
