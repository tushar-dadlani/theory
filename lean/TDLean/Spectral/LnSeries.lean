/-
  TDLean.Spectral.LnSeries

  ORACLE: spectral-theory/LnSeries.v

  WHAT IS PROVED. With `Lfun h = ½ (log (1+h) - log (1-h))`,
  `Lser K h = Σ_{k ≤ K} h^(2k+1) / (2k+1)` and `Gser K h = Σ_{k ≤ K} h^(2k)`:
  * derivatives `Lfun' = (1 - h²)⁻¹` on `(-1,1)` (`Lfun_deriv`) and `Lser K ' = Gser K`
    (`Lser_deriv`), the closed form of `Gser` (`geo_sum`), values at `0`;
  * the remainder `0 ≤ Lfun h - Lser K h ≤ h^(2K+3) / (1 - h²)` for `0 ≤ h < 1`
    (`Lser_remainder`);
  * `log x = 2 Lfun ((x-1)/(x+1))` for `x > 0` (`ln_from_L`) and the two-sided enclosure of
    `log x` for `x ≥ 1` (`ln_enclosure`). All 12 Rocq results are ported.

  MATHLIB IDENTIFICATIONS.
  * `Lfun_eq_artanh : Lfun h = Real.artanh h` on `(-1, 1)`.
  * `Lfun_hasSum : HasSum (fun k => h^(2k+1)/(2k+1)) (Lfun h)` for `|h| < 1` — this is
    mathlib's `Real.hasSum_log_sub_log_of_abs_lt_one`, halved; hence
    `Lser_tendsto : Lser K h → Lfun h` as `K → ∞`.
  * `Gser_eq_geom : Gser K h = Σ_{i<K+1} (h²)^i` (mathlib `geom_sum`).

  PROOF ROUTE. Rocq proves `Lser_remainder` by one mean-value-theorem step. Here it is proved
  independently from the power series: the remainder is the tail `Σ_{k>K} h^(2k+1)/(2k+1)`,
  which is termwise between `0` and the geometric tail `h^(2K+3) Σ (h²)^n`.

  FINDINGS.
  * All results are true as stated; none is vacuous.
  * Junk values differ: Rocq `ln x = 0` for `x ≤ 0`, mathlib `Real.log x = log |x|`. So the two
    `Lfun` disagree for `|h| > 1` (e.g. `h = 3`). No ported statement evaluates `Lfun` there.
  * Header remark "at h = 1/3 (ln 2) ten terms already give 1e-10": the bound this file
    certifies for `ln 2` with ten terms (`K = 9`) is `9 / (4·3^21) ≈ 2.2e-10`, which is NOT
    below `1e-10` (`ln2_certified_bound_K9`); eleven terms (`K = 10`) certify `< 1e-10`
    (`ln2_certified_bound_K10`). The true error at `K = 9` is ≈ 1e-11; the header conflates
    the true error with the certified one.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.LnSeries

open Real Filter Topology Finset

/-- ORACLE: spectral-theory/LnSeries.v : div_nonneg_aux. -/
theorem div_nonneg_aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := div_nonneg ha hb.le

/-- ORACLE: spectral-theory/LnSeries.v : Lfun. -/
noncomputable def Lfun (h : ℝ) : ℝ := 2⁻¹ * (Real.log (1 + h) - Real.log (1 - h))

/-- ORACLE: spectral-theory/LnSeries.v : Lser. (`sum_f_R0 f K = Σ_{k ∈ range (K+1)} f k`.) -/
noncomputable def Lser (K : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range (K + 1), ((2 * k + 1 : ℕ) : ℝ)⁻¹ * h ^ (2 * k + 1)

/-- ORACLE: spectral-theory/LnSeries.v : Gser. -/
noncomputable def Gser (K : ℕ) (h : ℝ) : ℝ := ∑ k ∈ range (K + 1), h ^ (2 * k)

theorem Gser_eq_geom (K : ℕ) (h : ℝ) : Gser K h = ∑ i ∈ range (K + 1), (h ^ 2) ^ i := by
  simp [Gser, pow_mul]

/-- ORACLE: spectral-theory/LnSeries.v : d_affine_p. -/
theorem d_affine_p (c h : ℝ) : HasDerivAt (fun x => c + x) 1 h := (hasDerivAt_id h).const_add c

/-- ORACLE: spectral-theory/LnSeries.v : d_affine_m. -/
theorem d_affine_m (c h : ℝ) : HasDerivAt (fun x => c - x) (-1) h :=
  (hasDerivAt_id h).const_sub c

/-- ORACLE: spectral-theory/LnSeries.v : Lfun_deriv. -/
theorem Lfun_deriv (h : ℝ) (hh : -1 < h ∧ h < 1) : HasDerivAt Lfun (1 - h ^ 2)⁻¹ h := by
  have hp : 1 + h ≠ 0 := by linarith
  have hm : 1 - h ≠ 0 := by linarith
  have D1 := (d_affine_p 1 h).log hp
  have D2 := (d_affine_m 1 h).log hm
  have D := (D1.sub D2).const_mul 2⁻¹
  convert D using 1
  have : 1 - h ^ 2 = (1 + h) * (1 - h) := by ring
  rw [this]; field_simp; ring

/-- ORACLE: spectral-theory/LnSeries.v : Lser_deriv. -/
theorem Lser_deriv (K : ℕ) (h : ℝ) : HasDerivAt (fun x => Lser K x) (Gser K h) h := by
  unfold Lser Gser
  apply HasDerivAt.fun_sum
  intro k _
  convert (hasDerivAt_pow (2 * k + 1) h).const_mul (((2 * k + 1 : ℕ) : ℝ)⁻¹) using 1
  have : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  field_simp

/-- ORACLE: spectral-theory/LnSeries.v : geo_sum. -/
theorem geo_sum (K : ℕ) (h : ℝ) (hh : h ^ 2 ≠ 1) :
    Gser K h = (1 - h ^ (2 * K + 2)) / (1 - h ^ 2) := by
  have hne : 1 - h ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hh)
  rw [Gser_eq_geom, geom_sum_eq hh, eq_div_iff hne, div_mul_eq_mul_div, div_eq_iff (by
    intro h0; exact hh (by linarith))]
  rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul]; ring

/-- ORACLE: spectral-theory/LnSeries.v : Lfun_0. -/
theorem Lfun_0 : Lfun 0 = 0 := by simp [Lfun]

/-- ORACLE: spectral-theory/LnSeries.v : Lser_0. -/
theorem Lser_0 (K : ℕ) : Lser K 0 = 0 := by simp [Lser]

/-! ### Identification with mathlib's series and `artanh` -/

/-- `Lfun` is mathlib's `Real.artanh` on `(-1, 1)`. -/
theorem Lfun_eq_artanh (h : ℝ) (hh : -1 < h ∧ h < 1) : Lfun h = Real.artanh h := by
  rw [Real.artanh_eq_half_log ⟨hh.1.le, hh.2.le⟩, Real.log_div (by linarith) (by linarith),
    Lfun]
  ring

/-- `Lser K h` are the partial sums of a series with sum `Lfun h`
(mathlib `Real.hasSum_log_sub_log_of_abs_lt_one`, halved). -/
theorem Lfun_hasSum (h : ℝ) (hh : |h| < 1) :
    HasSum (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)⁻¹ * h ^ (2 * k + 1)) (Lfun h) := by
  have := (Real.hasSum_log_sub_log_of_abs_lt_one hh).mul_left 2⁻¹
  convert this using 1
  funext k
  push_cast
  ring

theorem Lser_tendsto (h : ℝ) (hh : |h| < 1) :
    Tendsto (fun K => Lser K h) atTop (𝓝 (Lfun h)) :=
  (Lfun_hasSum h hh).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-! ### The remainder -/

/-- ORACLE: spectral-theory/LnSeries.v : Lser_remainder. Proved from the power series (tail
comparison with a geometric series), not by the mean value theorem as in Rocq. -/
theorem Lser_remainder (K : ℕ) (h : ℝ) (hh : 0 ≤ h ∧ h < 1) :
    0 ≤ Lfun h - Lser K h ∧ Lfun h - Lser K h ≤ h ^ (2 * K + 3) / (1 - h ^ 2) := by
  obtain ⟨h0, h1⟩ := hh
  have habs : |h| < 1 := by rw [abs_of_nonneg h0]; exact h1
  set f : ℕ → ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ)⁻¹ * h ^ (2 * k + 1) with hf
  have hs := Lfun_hasSum h habs
  have htail : HasSum (fun n => f (n + (K + 1))) (Lfun h - Lser K h) :=
    (hasSum_nat_add_iff' (K + 1)).mpr hs
  have hfnn : ∀ n, 0 ≤ f n := fun n => by positivity
  have hh2 : h ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun n : ℕ => h ^ (2 * K + 3) * (h ^ 2) ^ n)
      (h ^ (2 * K + 3) * (1 - h ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg h) hh2).mul_left _
  refine ⟨hasSum_le (fun n => hfnn _) hasSum_zero htail, ?_⟩
  rw [div_eq_mul_inv]
  refine hasSum_le (fun n => ?_) htail hgeo
  simp only [hf]
  have hpow : h ^ (2 * (n + (K + 1)) + 1) = h ^ (2 * K + 3) * (h ^ 2) ^ n := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [hpow]
  have hinv : ((2 * (n + (K + 1)) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀; norm_cast; omega
  have : 0 ≤ h ^ (2 * K + 3) * (h ^ 2) ^ n := by positivity
  nlinarith

/-! ### Reduction `log x = 2 Lfun ((x-1)/(x+1))` -/

/-- ORACLE: spectral-theory/LnSeries.v : ln_quot2. -/
theorem ln_quot2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b = Real.log (a / b) :=
  (Real.log_div ha.ne' hb.ne').symm

/-- ORACLE: spectral-theory/LnSeries.v : ln_from_L. -/
theorem ln_from_L (x : ℝ) (hx : 0 < x) : Real.log x = 2 * Lfun ((x - 1) / (x + 1)) := by
  have hxp : 0 < x + 1 := by linarith
  have E1 : 1 + (x - 1) / (x + 1) = 2 * x / (x + 1) := by field_simp; ring
  have E2 : 1 - (x - 1) / (x + 1) = 2 / (x + 1) := by field_simp; ring
  unfold Lfun
  rw [E1, E2, ln_quot2 _ _ (by positivity) (by positivity)]
  have : 2 * x / (x + 1) / (2 / (x + 1)) = x := by field_simp
  rw [this]; ring

/-- ORACLE: spectral-theory/LnSeries.v : ln_enclosure. -/
theorem ln_enclosure (x : ℝ) (K : ℕ) (hx : 1 ≤ x) :
    2 * Lser K ((x - 1) / (x + 1)) ≤ Real.log x ∧
    Real.log x ≤ 2 * Lser K ((x - 1) / (x + 1)) +
      2 * (((x - 1) / (x + 1)) ^ (2 * K + 3) / (1 - ((x - 1) / (x + 1)) ^ 2)) := by
  have hxp : 0 < x + 1 := by linarith
  set h := (x - 1) / (x + 1) with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hxp.le
  have hh1 : h < 1 := by rw [hh, div_lt_one hxp]; linarith
  obtain ⟨hlo, hhi⟩ := Lser_remainder K h ⟨hh0, hh1⟩
  rw [ln_from_L x (by linarith)]
  constructor <;> linarith

/-! ### The header's numerical claim -/

/-- With ten terms (`K = 9`) at `h = 1/3`, the certified bound on the error for `ln 2` is
`9 / (4·3^21)`, which exceeds `1e-10`. -/
theorem ln2_certified_bound_K9 :
    2 * ((1 / 3 : ℝ) ^ (2 * 9 + 3) / (1 - (1 / 3) ^ 2)) = 9 / (4 * 3 ^ 21) ∧
    (1 / 10 ^ 10 : ℝ) < 9 / (4 * 3 ^ 21) := by
  constructor <;> norm_num

/-- With eleven terms (`K = 10`) the certified bound is below `1e-10`. -/
theorem ln2_certified_bound_K10 :
    2 * ((1 / 3 : ℝ) ^ (2 * 10 + 3) / (1 - (1 / 3) ^ 2)) < 1 / 10 ^ 10 := by
  norm_num

/-- `ln 2` is enclosed by the `K = 10` partial sum to within `1e-10`. -/
theorem ln2_enclosure_K10 :
    2 * Lser 10 (1 / 3) ≤ Real.log 2 ∧ Real.log 2 ≤ 2 * Lser 10 (1 / 3) + 1 / 10 ^ 10 := by
  have h := ln_enclosure 2 10 (by norm_num)
  have e : ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [e] at h
  exact ⟨h.1, h.2.trans (by linarith [ln2_certified_bound_K10])⟩

end TDLean.Spectral.LnSeries
