/-
  TDLean.Spectral.CZetaRegular3

  ORACLE: spectral-theory/CZetaRegular3.v

  WHAT IS PROVED. All eleven Rocq results (and the four definitions). For each `n`, the
  complex Euler–Maclaurin term `gtermC s n` (`CZetaTerm`) tends to
  `ell n = 1/(n+1) − log((n+2)/(n+1))` (`CZetaRegular2`) as `s → 1`, `s ≠ 1`
  (`gtermC_term_limit`, Rocq's ε-δ form). Ingredients: a difference quotient of a function
  vanishing at `z₀` tends to the derivative (`diffquot_of_deriv`); `c^{-1} = 1/c`
  (`Cpw_negC1`); `d/dw c^{1-w} |_{w=1} = −log c` (`phi_deriv1`); the limit values
  `gClim n = 1/(n+1)`, `GCdifflim n = log(n+2) − log(n+1)` with `ell n = gClim − GCdifflim`
  (`ell_as_diff`); `(n+1)^{-s} → 1/(n+1)` (`gC_limit`); with
  `psi n s = (n+2)^{1-s} − (n+1)^{1-s}`, `psi n 1 = 0` (`psi_at1`), its derivative at `1`
  (`psi_deriv1`), `GC s (n+2) − GC s (n+1) = −psi n s/(s−1)` (`GCdiff_eq`), and that
  difference tends to `GCdifflim n` (`GCdiff_limit`); `‖a − b‖ ≤ ‖a‖ + ‖b‖`
  (`Cmod_minus_le`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Cpw c w = (c : ℂ)^w` (`c > 0`), Rocq `ln = log` on
  positive arguments, `is_Cderiv = HasDerivAt`. The ε-δ statements are the filter limits
  `Tendsto · (𝓝[≠] 1) (𝓝 ·)` (`gtermC_tendsto_ell`, via `Metric.tendsto_nhdsWithin_nhds`);
  `diffquot_of_deriv` is `hasDerivAt_iff_tendsto_slope`. Since `gtermC s n =
  TDLean.Zeta.zetaDiff s n` for `s ≠ 1` and `zetaDiff · n` is holomorphic on `Re s > 0`
  (`TDLean.Zeta.differentiableAt_zetaDiff`), the limit identifies the repository's term at
  the pole: `TDLean.Zeta.zetaDiff 1 n = ell n` (`zetaDiff_one`). Summed, `ell` sums to
  Euler's γ (`CZetaRegular2.hasSum_ell`), so `zetaDiffSum 1 = γ`
  (`zetaDiffSum_one_eq_eulerMascheroni`): the constant term of `ζ(s) = 1/(s−1) + γ + O(s−1)`.

  FINDINGS. All true as stated. The limit is not the value: Rocq's `gtermC 1 n = 1/(n+1)`
  (`CZetaTerm.gtermC_one`, an artefact of `Cinv 0 = 0`) differs from the limit `ell n`, so
  `gtermC · n` is discontinuous at `1` (`gtermC_one_ne_ell`); the repository's `zetaDiff`
  is the continuous extension. `diffquot_of_deriv` gives `≤ ε`; `Cmod_minus_le` is
  `norm_sub_le`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaRegular
import TDLean.Spectral.CZetaRegular2
import TDLean.Spectral.CHoloCalculus

namespace TDLean.Spectral.CZetaRegular3

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CZetaRegular TDLean.Spectral.CZetaRegular2

/-- ORACLE: spectral-theory/CZetaRegular3.v : diffquot_of_deriv.
    If `F z₀ = 0` and `F'(z₀) = d`, then `F s/(s − z₀) → d` (ε-δ, with `≤ ε`). -/
theorem diffquot_of_deriv (F : ℂ → ℂ) (z0 d : ℂ) (hd : HasDerivAt F d z0) (hF0 : F z0 = 0) :
    ∀ eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ s, ‖s - z0‖ < del → s - z0 ≠ 0 → ‖F s * (s - z0)⁻¹ - d‖ ≤ eps := by
  intro eps heps
  obtain ⟨del, hdel, H⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hd) eps heps
  refine ⟨del, hdel, fun s hs hne => ?_⟩
  have h := H (x := s) (sub_ne_zero.1 hne) (by rwa [dist_eq_norm])
  rw [dist_eq_norm, slope_def_field, hF0, sub_zero, div_eq_mul_inv] at h
  exact h.le

/-- ORACLE: spectral-theory/CZetaRegular3.v : Cpw_negC1. `c^{-1} = 1/c` for `c > 0`. -/
theorem Cpw_negC1 (c : ℝ) (hc : 0 < c) : Cpw c (-1) = ((c⁻¹ : ℝ) : ℂ) := by
  rw [Cpw_eq_cpow hc, cpow_neg_one]; push_cast; rfl

/-- ORACLE: spectral-theory/CZetaRegular3.v : phi_deriv1.
    `d/dw c^{1-w}` at `w = 1` is `−log c` (`c > 0`). -/
theorem phi_deriv1 (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun w => Cpw c (1 - w)) (-(Real.log c : ℂ)) 1 := by
  have h := cpw_1minus_holo c hc 1
  rwa [sub_self, Cpw_C0, mul_one, neg_one_mul] at h

/-- ORACLE (definition): spectral-theory/CZetaRegular3.v : gClim. `1/(n+1)`. -/
noncomputable def gClim (n : ℕ) : ℂ := ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)

/-- ORACLE (definition): spectral-theory/CZetaRegular3.v : GCdifflim.
    `log(n+2) − log(n+1)`. -/
noncomputable def GCdifflim (n : ℕ) : ℂ :=
  ((Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) : ℝ) : ℂ)

/-- ORACLE: spectral-theory/CZetaRegular3.v : ell_as_diff. -/
theorem ell_as_diff (n : ℕ) : ((ell n : ℝ) : ℂ) = gClim n - GCdifflim n := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [ell, gClim, GCdifflim, Real.log_div h2.ne' h1.ne']
  push_cast; ring

/-- `(n+1)^{-s} → 1/(n+1)` as `s → 1`, as a filter limit. -/
theorem gC_tendsto (n : ℕ) :
    Tendsto (fun s => Cpw ((n : ℝ) + 1) (-s)) (𝓝 1) (𝓝 (gClim n)) := by
  have h := (cpw_neg_holo _ (INR_S_pos n) 1).continuousAt.tendsto
  rwa [Cpw_negC1 _ (INR_S_pos n)] at h

/-- ORACLE: spectral-theory/CZetaRegular3.v : gC_limit. -/
theorem gC_limit (n : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ s, ‖s - 1‖ < del → ‖Cpw ((n : ℝ) + 1) (-s) - gClim n‖ < eps := by
  obtain ⟨del, hdel, H⟩ := Metric.tendsto_nhds_nhds.1 (gC_tendsto n) eps heps
  exact ⟨del, hdel, fun s hs => by
    simpa [dist_eq_norm] using H (x := s) (by rwa [dist_eq_norm])⟩

/-- ORACLE (definition): spectral-theory/CZetaRegular3.v : psi.
    `(n+2)^{1-s} − (n+1)^{1-s}`. -/
noncomputable def psi (n : ℕ) (s : ℂ) : ℂ :=
  Cpw ((n : ℝ) + 2) (1 - s) - Cpw ((n : ℝ) + 1) (1 - s)

/-- ORACLE: spectral-theory/CZetaRegular3.v : psi_at1. -/
theorem psi_at1 (n : ℕ) : psi n 1 = 0 := by simp [psi, Cpw_C0]

/-- ORACLE: spectral-theory/CZetaRegular3.v : psi_deriv1. -/
theorem psi_deriv1 (n : ℕ) :
    HasDerivAt (psi n) (-(Real.log ((n : ℝ) + 2) : ℂ) - -(Real.log ((n : ℝ) + 1) : ℂ)) 1 :=
  (phi_deriv1 _ (by positivity)).sub (phi_deriv1 _ (by positivity))

/-- ORACLE: spectral-theory/CZetaRegular3.v : GCdiff_eq. -/
theorem GCdiff_eq (n : ℕ) (s : ℂ) (hne : s - 1 ≠ 0) :
    GC s ((n : ℝ) + 2) - GC s ((n : ℝ) + 1) = -(psi n s * (s - 1)⁻¹) := by
  have hne' : (1 : ℂ) - s ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hne
  unfold GC psi
  field_simp
  ring

/-- The antiderivative difference tends to `GCdifflim n` on the punctured neighbourhood. -/
theorem GCdiff_tendsto (n : ℕ) :
    Tendsto (fun s => GC s ((n : ℝ) + 2) - GC s ((n : ℝ) + 1)) (𝓝[≠] 1)
      (𝓝 (GCdifflim n)) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (psi_deriv1 n)).neg
  have e : -(-(Real.log ((n : ℝ) + 2) : ℂ) - -(Real.log ((n : ℝ) + 1) : ℂ)) = GCdifflim n := by
    rw [GCdifflim]; push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [GCdiff_eq n s (sub_ne_zero.2 hs), slope_def_field, psi_at1, sub_zero, div_eq_mul_inv]

/-- ORACLE: spectral-theory/CZetaRegular3.v : GCdiff_limit. -/
theorem GCdiff_limit (n : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ s, ‖s - 1‖ < del → s - 1 ≠ 0 →
      ‖GC s ((n : ℝ) + 2) - GC s ((n : ℝ) + 1) - GCdifflim n‖ < eps := by
  obtain ⟨del, hdel, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 (GCdiff_tendsto n) eps heps
  exact ⟨del, hdel, fun s hs hne => by
    simpa [dist_eq_norm] using H (x := s) (sub_ne_zero.1 hne) (by rwa [dist_eq_norm])⟩

/-- ORACLE: spectral-theory/CZetaRegular3.v : Cmod_minus_le. -/
theorem Cmod_minus_le (a b : ℂ) : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b

/-- `gtermC s n → ell n` as `s → 1`, `s ≠ 1`, as a filter limit. -/
theorem gtermC_tendsto_ell (n : ℕ) :
    Tendsto (fun s => gtermC s n) (𝓝[≠] 1) (𝓝 ((ell n : ℝ) : ℂ)) := by
  rw [ell_as_diff]
  exact ((gC_tendsto n).mono_left nhdsWithin_le_nhds).sub (GCdiff_tendsto n)

/-- ORACLE: spectral-theory/CZetaRegular3.v : gtermC_term_limit.
    `gtermC s n → ell n` as `s → 1`, `s ≠ 1` (ε-δ form). -/
theorem gtermC_term_limit (n : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ s, ‖s - 1‖ < del → s - 1 ≠ 0 → ‖gtermC s n - ((ell n : ℝ) : ℂ)‖ < eps := by
  obtain ⟨del, hdel, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 (gtermC_tendsto_ell n) eps heps
  exact ⟨del, hdel, fun s hs hne => by
    simpa [dist_eq_norm] using H (x := s) (sub_ne_zero.1 hne) (by rwa [dist_eq_norm])⟩

/-- The repository's ζ term at the pole is `ell n`: `zetaDiff 1 n = 1/(n+1) − log((n+2)/(n+1))`
    (`zetaDiff · n` is continuous at `1` and equals `gtermC · n` off `1`). -/
theorem zetaDiff_one (n : ℕ) : TDLean.Zeta.zetaDiff 1 n = ((ell n : ℝ) : ℂ) := by
  have hc : Tendsto (fun s => TDLean.Zeta.zetaDiff s n) (𝓝[≠] 1)
      (𝓝 (TDLean.Zeta.zetaDiff 1 n)) :=
    (TDLean.Zeta.differentiableAt_zetaDiff n (by simp)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc ((gtermC_tendsto_ell n).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact gtermC_eq_zetaDiff s hs n

/-- Summed: `zetaDiffSum 1 = γ` (Euler–Mascheroni), the constant term of ζ at its pole. -/
theorem zetaDiffSum_one_eq_eulerMascheroni :
    TDLean.Zeta.zetaDiffSum 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have h : HasSum (fun n => TDLean.Zeta.zetaDiff 1 n) (Real.eulerMascheroniConstant : ℂ) := by
    simp only [zetaDiff_one]; exact ofRealCLM.hasSum hasSum_ell
  exact h.tsum_eq

/-- The Rocq value at `s = 1` is not the limit: `gtermC · n` is discontinuous at `1`. -/
theorem gtermC_one_ne_ell (n : ℕ) : gtermC 1 n ≠ ((ell n : ℝ) : ℂ) := by
  rw [gtermC_one]
  intro h
  have h' := ofReal_injective h
  have hpos : 0 < Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) :=
    Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)
  rw [ell] at h'
  linarith

end TDLean.Spectral.CZetaRegular3
