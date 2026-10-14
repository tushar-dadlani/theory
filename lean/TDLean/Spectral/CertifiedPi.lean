/-
  TDLean.Spectral.CertifiedPi

  ORACLE: spectral-theory/CertifiedPi.v

  What the Rocq file proves (over the classical `Reals` + `Ratan`). Fifteen results:
  * `ps_atan_cv`, `atan_enclose`: for `0 < x < 1` the alternating arctan series converges,
    and its partial sums bracket `atan x` (odd count of terms from below, … — precisely:
    `Σ_{i≤2N+1} ≤ atan x ≤ Σ_{i≤2N}`, with terms `(-1)^i x^{2i+1}/(2i+1)`);
  * `atan_pos_lt_quarter`, `cos_atan_ne0`, `machin` (`atan(1/2) + atan(1/3) = π/4`),
    `PI_machin`;
  * `atan_half_bounds`, `atan_third_bounds` (the `N = 6` instances),
    `sum_half_lo/hi`, `sum_third_lo/hi` (exact rational evaluation of 13/14-term sums);
  * `PI_lower`, `PI_upper`, `PI_enclosure`: `3.1415926533 ≤ π ≤ 3.1415926546`.

  Transcription. `Ratan_seq x n = x^{2n+1}/(2n+1)` and `tg_alt u i = (-1)^i u i` are defined
  below; `sum_f_R0 f N = Σ_{i=0}^{N} f i` is `∑ i ∈ range (N+1)`; Coq's `ps_atan x` (the
  series' limit) is `ps_atan := ∑'` here, equal to `Real.arctan x` (`ps_atan_eq_arctan`,
  Coq's `atan_eq_ps_atan`).

  mathlib identifications. The series is `Real.hasSum_arctan`; the bracketing is mathlib's
  `Antitone.alternating_series_le_tendsto` / `Antitone.tendsto_le_alternating_series`;
  Machin is `Real.arctan_add` + `Real.arctan_one`. The decimals are closed by `norm_num`
  over exact rationals, as Coq's `lra` does. mathlib's own `Real.pi_gt_d20`/`pi_lt_d20`
  give a far sharper enclosure (`PI_enclosure_of_mathlib`), so as a *bound* this file adds
  nothing; its value is the independent Machin route.

  Findings. All fifteen statements are correct. The comment's "Fourteen terms apiece" is
  right for the lower bounds (`Σ_{i≤13}`) while the upper bounds use thirteen (`Σ_{i≤12}`).
  The quoted width "1.3e-9" matches `3.1415926546 − 3.1415926533`. No `Admitted`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds

namespace TDLean.Spectral.CertifiedPi

open Real Filter Topology Finset

/-- Coq `Ratan_seq x n = x^{2n+1} / (2n+1)`. -/
noncomputable def Ratan_seq (x : ℝ) (n : ℕ) : ℝ := x ^ (2 * n + 1) / (2 * n + 1 : ℕ)

/-- Coq `tg_alt u i = (-1)^i * u i`. -/
noncomputable def tg_alt (u : ℕ → ℝ) (i : ℕ) : ℝ := (-1) ^ i * u i

/-- Coq `sum_f_R0 f N = Σ_{i=0}^{N} f i`. -/
noncomputable def sumR (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), f i

/-- Coq `ps_atan x`, the sum of the alternating arctan series. -/
noncomputable def ps_atan (x : ℝ) : ℝ := ∑' n, tg_alt (Ratan_seq x) n

theorem hasSum_arctan' {x : ℝ} (hx : 0 < x ∧ x < 1) :
    HasSum (tg_alt (Ratan_seq x)) (arctan x) := by
  have h := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  convert h using 2 with n
  simp only [tg_alt, Ratan_seq, mul_div_assoc]

/-- Coq `atan_eq_ps_atan`: the series sums to `arctan`. -/
theorem ps_atan_eq_arctan {x : ℝ} (hx : 0 < x ∧ x < 1) : ps_atan x = arctan x :=
  (hasSum_arctan' hx).tsum_eq

/-- ORACLE: spectral-theory/CertifiedPi.v : ps_atan_cv.
    For `0 < x < 1`, the partial sums `Σ_{i≤N}` of the alternating series tend to `ps_atan x`. -/
theorem ps_atan_cv (x : ℝ) (hx : 0 < x ∧ x < 1) :
    Tendsto (fun N => sumR (tg_alt (Ratan_seq x)) N) atTop (𝓝 (ps_atan x)) := by
  rw [ps_atan_eq_arctan hx]
  exact (tendsto_add_atTop_iff_nat 1).mpr (hasSum_arctan' hx).tendsto_sum_nat

theorem Ratan_seq_antitone {x : ℝ} (hx : 0 < x ∧ x < 1) : Antitone (Ratan_seq x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold Ratan_seq
  have h1 : x ^ (2 * (n + 1) + 1) ≤ x ^ (2 * n + 1) :=
    pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
  have h2 : ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  exact div_le_div₀ (pow_nonneg hx.1.le _) h1 (by positivity) h2

/-- ORACLE: spectral-theory/CertifiedPi.v : atan_enclose.
    For `0 < x < 1` and every `N`: `Σ_{i≤2N+1} ≤ atan x ≤ Σ_{i≤2N}` (alternating series). -/
theorem atan_enclose (x : ℝ) (N : ℕ) (hx : 0 < x ∧ x < 1) :
    sumR (tg_alt (Ratan_seq x)) (2 * N + 1) ≤ arctan x ∧
      arctan x ≤ sumR (tg_alt (Ratan_seq x)) (2 * N) := by
  have hT : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * Ratan_seq x i) atTop (𝓝 (arctan x)) :=
    (hasSum_arctan' hx).tendsto_sum_nat
  refine ⟨?_, ?_⟩
  · have := (Ratan_seq_antitone hx).alternating_series_le_tendsto hT (N + 1)
    simpa [sumR, tg_alt, show 2 * (N + 1) = 2 * N + 1 + 1 by ring] using this
  · simpa [sumR, tg_alt] using (Ratan_seq_antitone hx).tendsto_le_alternating_series hT N

/-- ORACLE: spectral-theory/CertifiedPi.v : atan_pos_lt_quarter.
    `0 < atan x < π/4` for `0 < x < 1`. -/
theorem atan_pos_lt_quarter (x : ℝ) (hx : 0 < x ∧ x < 1) : 0 < arctan x ∧ arctan x < π / 4 := by
  refine ⟨arctan_pos.mpr hx.1, ?_⟩
  rw [← arctan_one]
  exact arctan_strictMono hx.2

/-- ORACLE: spectral-theory/CertifiedPi.v : cos_atan_ne0.
    `cos (atan x) ≠ 0`. -/
theorem cos_atan_ne0 (x : ℝ) : cos (arctan x) ≠ 0 := (cos_arctan_pos x).ne'

/-- ORACLE: spectral-theory/CertifiedPi.v : machin.
    `atan (1/2) + atan (1/3) = π/4` (exact). -/
theorem machin : arctan 2⁻¹ + arctan 3⁻¹ = π / 4 := by
  rw [arctan_add (by norm_num), ← arctan_one]
  norm_num

/-- ORACLE: spectral-theory/CertifiedPi.v : PI_machin.
    `π = 4 (atan (1/2) + atan (1/3))`. -/
theorem PI_machin : π = 4 * (arctan 2⁻¹ + arctan 3⁻¹) := by rw [machin]; ring

/-- ORACLE: spectral-theory/CertifiedPi.v : atan_half_bounds.
    `Σ_{i≤13} ≤ atan (1/2) ≤ Σ_{i≤12}`. -/
theorem atan_half_bounds :
    sumR (tg_alt (Ratan_seq 2⁻¹)) 13 ≤ arctan 2⁻¹ ∧
      arctan 2⁻¹ ≤ sumR (tg_alt (Ratan_seq 2⁻¹)) 12 :=
  atan_enclose 2⁻¹ 6 (by norm_num)

/-- ORACLE: spectral-theory/CertifiedPi.v : atan_third_bounds.
    `Σ_{i≤13} ≤ atan (1/3) ≤ Σ_{i≤12}`. -/
theorem atan_third_bounds :
    sumR (tg_alt (Ratan_seq 3⁻¹)) 13 ≤ arctan 3⁻¹ ∧
      arctan 3⁻¹ ≤ sumR (tg_alt (Ratan_seq 3⁻¹)) 12 :=
  atan_enclose 3⁻¹ 6 (by norm_num)

/-- ORACLE: spectral-theory/CertifiedPi.v : sum_half_lo.
    `0.46364760894 ≤ Σ_{i≤13} (-1)^i (1/2)^{2i+1}/(2i+1)` (exact rational arithmetic). -/
theorem sum_half_lo : (0.46364760894 : ℝ) ≤ sumR (tg_alt (Ratan_seq 2⁻¹)) 13 := by
  simp only [sumR, tg_alt, Ratan_seq, sum_range_succ, sum_range_zero]; norm_num

/-- ORACLE: spectral-theory/CertifiedPi.v : sum_half_hi.
    `Σ_{i≤12} (-1)^i (1/2)^{2i+1}/(2i+1) ≤ 0.46364760923`. -/
theorem sum_half_hi : sumR (tg_alt (Ratan_seq 2⁻¹)) 12 ≤ (0.46364760923 : ℝ) := by
  simp only [sumR, tg_alt, Ratan_seq, sum_range_succ, sum_range_zero]; norm_num

/-- ORACLE: spectral-theory/CertifiedPi.v : sum_third_lo.
    `0.32175055439 ≤ Σ_{i≤13} (-1)^i (1/3)^{2i+1}/(2i+1)`. -/
theorem sum_third_lo : (0.32175055439 : ℝ) ≤ sumR (tg_alt (Ratan_seq 3⁻¹)) 13 := by
  simp only [sumR, tg_alt, Ratan_seq, sum_range_succ, sum_range_zero]; norm_num

/-- ORACLE: spectral-theory/CertifiedPi.v : sum_third_hi.
    `Σ_{i≤12} (-1)^i (1/3)^{2i+1}/(2i+1) ≤ 0.32175055440`. -/
theorem sum_third_hi : sumR (tg_alt (Ratan_seq 3⁻¹)) 12 ≤ (0.32175055440 : ℝ) := by
  simp only [sumR, tg_alt, Ratan_seq, sum_range_succ, sum_range_zero]; norm_num

/-- ORACLE: spectral-theory/CertifiedPi.v : PI_lower.
    `3.1415926533 ≤ π`, via Machin and the alternating brackets. -/
theorem PI_lower : (3.1415926533 : ℝ) ≤ π := by
  rw [PI_machin]
  linarith [atan_half_bounds.1, atan_third_bounds.1, sum_half_lo, sum_third_lo]

/-- ORACLE: spectral-theory/CertifiedPi.v : PI_upper.
    `π ≤ 3.1415926546`, via Machin and the alternating brackets. -/
theorem PI_upper : π ≤ (3.1415926546 : ℝ) := by
  rw [PI_machin]
  linarith [atan_half_bounds.2, atan_third_bounds.2, sum_half_hi, sum_third_hi]

/-- ORACLE: spectral-theory/CertifiedPi.v : PI_enclosure.
    `3.1415926533 ≤ π ≤ 3.1415926546`. -/
theorem PI_enclosure : (3.1415926533 : ℝ) ≤ π ∧ π ≤ (3.1415926546 : ℝ) := ⟨PI_lower, PI_upper⟩

/-- Cross-check: the same enclosure from mathlib's 20-digit bounds `Real.pi_gt_d20`,
    `Real.pi_lt_d20` (an independent proof route). -/
theorem PI_enclosure_of_mathlib : (3.1415926533 : ℝ) ≤ π ∧ π ≤ (3.1415926546 : ℝ) :=
  ⟨by linarith [pi_gt_d20], by linarith [pi_lt_d20]⟩

end TDLean.Spectral.CertifiedPi
