/-
  TDLean.Spectral.BaselZeta4Value

  ORACLE: spectral-theory/BaselZeta4Value.v

  What the Rocq file proves. `ζ(4) = π⁴/90` for the Euler–Maclaurin continuation
  `zeta_cont` (`zeta_cont_4`), by Cauchy's squeeze at the fourth power:
  `cot⁴x ≤ 1/x⁴ ≤ (1 + cot²x)²` on `(0, π/2)` (`cot4_lo`, `cot4_hi`), summed over
  `x = kπ/(2m+1)` with `Σcot² = m(2m−1)/3` and `Σcot⁴ = m(2m−1)(4m²+10m−9)/45` (`cot4_sum_ge1`)
  sandwiches the partial sums `zpart4 N = Σ_{k≤N} 1/(k+1)⁴` (`zpart4_bounds`) between two
  explicit sequences tending to `π⁴/90` (`lowb4_cv`, `upb4_cv`, `zpart4_cv`);
  `Zpart 4 = zpart4` (`Zpart4_eq`) and `zeta_hookup` give `zeta_cont 4 = π⁴/90`.

  Repository / mathlib identifications. `Rcot` is `Real.cot`; `Un_cv` is `Tendsto … atTop`.
  `zpart4 N = BaselZeta4.zpart4 (N+1)` (`zpart4_eq_BaselZeta4`). Beyond the Rocq file:
  the repository's holomorphic continuation has `TDLean.Zeta.zetaCont 4 = π⁴/90`
  (`zetaCont_four`), and `HasSum zterm4 (π⁴/90)` (`hasSum_zterm4`). No `ZetaValues`.

  Transcription. Rocq's `zeta_cont 4 Hs0 Hs1` carries proof arguments; `Ell2ZetaCont.zeta_cont`
  is the hypothesis-free `tsum` form, so the proof arguments are kept as unused hypotheses.

  Findings. All statements are true as stated. `cot4_sum_ge1`'s hypothesis `1 ≤ m` is not
  needed (`BaselZeta4.cot4_sum_all`). The bounds `cot4_lo`, `cot4_hi` are in fact strict.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselZeta4
import TDLean.Spectral.ZetaCompleted

namespace TDLean.Spectral.BaselZeta4Value

open Finset Filter Topology
open TDLean.Spectral.BaselVieta (theta theta_pos theta_lt cot_sq_sum_range)
open TDLean.Spectral.HagedornTransition (Zpart)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/BaselZeta4Value.v : zterm4. `1/(k+1)⁴`. -/
noncomputable def zterm4 (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹

/-- ORACLE: spectral-theory/BaselZeta4Value.v : zpart4. `Σ_{k ≤ N} 1/(k+1)⁴`. -/
noncomputable def zpart4 (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm4 k

theorem zpart4_eq_BaselZeta4 (N : ℕ) : zpart4 N = BaselZeta4.zpart4 (N + 1) := rfl

/-- ORACLE: spectral-theory/BaselZeta4Value.v : cot4_sum_ge1.
`Σ_{k=1}^m cot⁴(kπ/(2m+1)) = m(2m−1)(4m²+10m−9)/45` for `m ≥ 1`. -/
theorem cot4_sum_ge1 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 4 =
      m * (2 * m - 1) * (4 * m ^ 2 + 10 * m - 9) / 45 := by
  rw [Nat.sub_add_cancel hm]; exact BaselZeta4.cot4_sum_all m

/-- ORACLE: spectral-theory/BaselZeta4Value.v : cot4_lo. `cot⁴x ≤ 1/x⁴` on `(0, π/2)`. -/
theorem cot4_lo (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    Real.cot x ^ 4 ≤ (x ^ 4)⁻¹ := by
  obtain ⟨lo, -⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at lo
  have e1 : Real.cot x ^ 4 = (Real.cot x ^ 2) ^ 2 := by ring
  have e2 : (x ^ 4)⁻¹ = (1 / x ^ 2) ^ 2 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (sq_nonneg _) lo.le 2

/-- ORACLE: spectral-theory/BaselZeta4Value.v : cot4_hi.
`1/x⁴ ≤ 1 + 2cot²x + cot⁴x` on `(0, π/2)`. -/
theorem cot4_hi (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    (x ^ 4)⁻¹ ≤ 1 + 2 * Real.cot x ^ 2 + Real.cot x ^ 4 := by
  obtain ⟨-, hi⟩ := BaselTrig.cot_sq_bounds x h1 h2
  rw [BaselTrig.Rcot_eq_cot] at hi
  have e1 : 1 + 2 * Real.cot x ^ 2 + Real.cot x ^ 4 = (1 + Real.cot x ^ 2) ^ 2 := by ring
  have e2 : (x ^ 4)⁻¹ = (1 / x ^ 2) ^ 2 := by field_simp
  rw [e1, e2]; exact pow_le_pow_left₀ (by positivity) hi.le 2

/-- ORACLE: spectral-theory/BaselZeta4Value.v : lowb4. -/
noncomputable def lowb4 (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
      (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 10 * ((n + 1 : ℕ) : ℝ) - 9) / 45 *
    (Real.pi ^ 4 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 4)

/-- ORACLE: spectral-theory/BaselZeta4Value.v : upb4. -/
noncomputable def upb4 (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) + 2 * (((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) / 3) +
      ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
        (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 10 * ((n + 1 : ℕ) : ℝ) - 9) / 45) *
    (Real.pi ^ 4 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 4)

/-- ORACLE: spectral-theory/BaselZeta4Value.v : zpart4_bounds. -/
theorem zpart4_bounds (n : ℕ) : lowb4 n ≤ zpart4 n ∧ zpart4 n ≤ upb4 n := by
  obtain ⟨lo, hi⟩ := BaselZeta4.zpart4_bounds (n + 1)
  rw [← zpart4_eq_BaselZeta4] at lo hi
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hc : ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * M + 1 := by rw [hM]; push_cast; ring
  rw [hc] at lo hi
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := by positivity
  have hd : 0 < (2 * M + 1) ^ 4 := by positivity
  have hp4 : 0 < Real.pi ^ 4 := by positivity
  have e : zpart4 n =
      Real.pi ^ 4 / (2 * M + 1) ^ 4 * ((2 * M + 1) ^ 4 / Real.pi ^ 4 * zpart4 n) := by
    field_simp
  constructor
  · rw [e, lowb4, ← hM, mul_comm _ (Real.pi ^ 4 / _)]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [e, upb4, ← hM, mul_comm _ (Real.pi ^ 4 / _)]
    refine mul_le_mul_of_nonneg_left (hi.trans (le_of_eq ?_)) (by positivity)
    ring

private theorem cv_of_bound (V : ℕ → ℝ)
    (hV : ∀ n : ℕ, |V n - Real.pi ^ 4 / 90| ≤ Real.pi ^ 4 * (((n + 1 : ℕ) : ℝ))⁻¹) :
    Tendsto V atTop (𝓝 (Real.pi ^ 4 / 90)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h0 : Tendsto (fun n : ℕ => Real.pi ^ 4 * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using BaselZeta.Un_cv_inv_Sn.const_mul (Real.pi ^ 4)
  exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hV n) h0

/-- ORACLE: spectral-theory/BaselZeta4Value.v : lowb4_cv. `lowb4 → π⁴/90`. -/
theorem lowb4_cv : Tendsto lowb4 atTop (𝓝 (Real.pi ^ 4 / 90)) := by
  refine cv_of_bound _ fun n => ?_
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hM1 : 1 ≤ M := BaselZeta.SnM_ge1 n
  have hp4 : 0 < Real.pi ^ 4 := by have := Real.pi_pos; positivity
  have e : lowb4 n - Real.pi ^ 4 / 90 =
      -(Real.pi ^ 4 * (80 * M ^ 2 - 10 * M + 1) / (90 * (2 * M + 1) ^ 4)) := by
    rw [lowb4, ← hM]; field_simp; ring
  have hq : 0 ≤ 80 * M ^ 2 - 10 * M + 1 := by nlinarith
  rw [e, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hp4.le hq) (by positivity)),
    div_le_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp4.le
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M) 3, pow_nonneg (by linarith : (0 : ℝ) ≤ M) 4]

/-- ORACLE: spectral-theory/BaselZeta4Value.v : upb4_cv. `upb4 → π⁴/90`. -/
theorem upb4_cv : Tendsto upb4 atTop (𝓝 (Real.pi ^ 4 / 90)) := by
  refine cv_of_bound _ fun n => ?_
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hM1 : 1 ≤ M := BaselZeta.SnM_ge1 n
  have hp4 : 0 < Real.pi ^ 4 := by have := Real.pi_pos; positivity
  have e : upb4 n - Real.pi ^ 4 / 90 =
      Real.pi ^ 4 * (40 * M ^ 2 + 40 * M - 1) / (90 * (2 * M + 1) ^ 4) := by
    rw [upb4, ← hM]; field_simp; ring
  have hq : 0 ≤ 40 * M ^ 2 + 40 * M - 1 := by nlinarith
  rw [e, abs_of_nonneg (div_nonneg (mul_nonneg hp4.le hq) (by positivity)),
    div_le_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp4.le
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M) 3, pow_nonneg (by linarith : (0 : ℝ) ≤ M) 4]

/-- ORACLE: spectral-theory/BaselZeta4Value.v : zpart4_cv. `Σ_{k≤N} 1/(k+1)⁴ → π⁴/90`. -/
theorem zpart4_cv : Tendsto zpart4 atTop (𝓝 (Real.pi ^ 4 / 90)) :=
  BaselTrig.Un_cv_squeeze lowb4 zpart4 upb4 _ lowb4_cv upb4_cv zpart4_bounds

/-- ORACLE: spectral-theory/BaselZeta4Value.v : Zpart4_eq. `Zpart 4 N = zpart4 N`. -/
theorem Zpart4_eq (N : ℕ) : Zpart 4 N = zpart4 N := by
  refine sum_congr rfl fun k _ => ?_
  rw [zterm4, show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  norm_cast

/-- ORACLE: spectral-theory/BaselZeta4Value.v : zeta_cont_4. `ζ(4) = π⁴/90` for the
Euler–Maclaurin continuation `zeta_cont`. -/
theorem zeta_cont_4 (_Hs0 : (0 : ℝ) < 4) (_Hs1 : (4 : ℝ) ≠ 1) :
    zeta_cont 4 = Real.pi ^ 4 / 90 :=
  tendsto_nhds_unique (ZetaCompleted.zeta_hookup 4 (by norm_num) (by norm_num) (by norm_num))
    (zpart4_cv.congr fun N => (Zpart4_eq N).symm)

/-- Beyond Rocq: `Σ_{k ≥ 0} 1/(k+1)⁴ = π⁴/90` as a mathlib `HasSum`. -/
theorem hasSum_zterm4 : HasSum zterm4 (Real.pi ^ 4 / 90) := BaselZeta4.hasSum_zeta4

/-- Beyond Rocq: the repository's holomorphic continuation `TDLean.Zeta.zetaCont` at `4`. -/
theorem zetaCont_four : TDLean.Zeta.zetaCont (4 : ℂ) = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by
  have h := Ell2ZetaCont.zeta_cont_eq_zetaCont 4 (by norm_num)
  rw [zeta_cont_4 (by norm_num) (by norm_num)] at h
  exact_mod_cast h

end TDLean.Spectral.BaselZeta4Value
