/-
  TDLean.Spectral.ZetaStripBound

  ORACLE: spectral-theory/ZetaStripBound.v

  WHAT IS PROVED. An explicit upper bound for `|ζ(s)|` on the open half-plane `Re s > 0`,
  `s ≠ 1` (Rocq's `zetaC`, the first-order Euler–Maclaurin continuation):
  * `zetaC_bound`: `|ζ(s)| ≤ 1/|s − 1| + 2|s|(1 + 1/Re s)`;
  * `zetaC_bound_ge1`: if moreover `Re s ≥ 1` and `|s − 1| ≥ 1`, `|ζ(s)| ≤ 1 + 4|s|`;
  from `Cmod_zeta_tail` (`|Σ gtermC s n| ≤ 2|s|(1 + 1/Re s)`) and `pseries_partial_ub`
  (`Σ_{n≤N} (n+1)^{−p} ≤ 1 + 1/(p−1)` for `p > 1`). Helpers: `Cmod_opp'`, `Cmod_rev`,
  `CUn_cv_Cmod`, `Cmod_pos_of_ne0`, `Cmod_one`, `Cmod_Cinv`. All 10 Rocq results are ported.

  REGION AND CONSTANTS, EXACTLY. The region is `{Re s > 0} \ {1}` — the right half-plane, not
  only the strip `0 < Re s < 1`; the bound is `O(|s|)` with the factor `1/Re s` blowing up at
  the imaginary axis (no uniform bound near `Re s = 0`). It is not the classical `O(log |t|)`
  (as the Rocq header says). Nothing about ζ's zeros is proved here, and no zero-free region:
  the header's "missing input for a quantitative zero-free region" is a plan, not a theorem.

  TRANSCRIPTION. `Cmod` is `‖·‖`, `Cinv` is `⁻¹`, `Cminus C1 s ≠ C0` is `1 − s ≠ 0`,
  `proj1_sig (gtermC_cv …)` is `Classical.choose`; Rocq's `Rpower (INR (S n)) (−p)` is
  `((n : ℝ) + 1) ^ (−p)` (positive base, `CoqReals.Rpower_eq_rpow`), `sum_f_R0 f N` is
  `Σ_{range (N+1)}`; `Un_cv`, `CUn_cv` are `Tendsto` (`CoqReals.Un_cv_iff`,
  `CSeries.CUn_cv_iff`).

  REPOSITORY / MATHLIB IDENTIFICATIONS.
  * `zetaC s = TDLean.Zeta.zetaCont s` (wave 8 `CZeta.zetaC_eq_zetaCont`), so the bound is a
    bound for the repository's ζ: `norm_zetaCont_le` (Rocq constants) — the first explicit
    bound on `‖zetaCont‖` in the repository (`TDLean.FE.Growth` bounds the Mellin tail and
    `ξ`, not ζ).
  * Sharper (beyond Rocq): the factor `2` is the artifact of `CZetaTerm.Cmod_gtermC_bound`
    (sharp: `norm_gtermC_le`), so `‖ζ(s)‖ ≤ 1/|s−1| + |s|(1 + 1/Re s)`
    (`norm_zetaCont_le_sharp`), and `‖ζ(s)‖ ≤ 1 + 2|s|` under the hypotheses of
    `zetaC_bound_ge1` (`norm_zetaCont_le_ge1_sharp`).
  * `pseries_partial_ub` is the `N = 1` case of wave 7's `RPowerTail.ptail_ub` plus the term
    `1`; the infinite form `∑' (n+1)^{−p} ≤ 1 + 1/(p−1)` is `pseries_tsum_le`.
    `Cmod_rev` is `abs_norm_sub_norm_le`; `CUn_cv_Cmod` is `Tendsto.norm`; `Cmod_Cinv` is
    `norm_inv`.

  FINDINGS. All true as stated; nothing vacuous. `Cmod_Cinv`'s hypothesis `w ≠ 0` is
  unnecessary (`norm_inv`, with `0⁻¹ = 0` on both sides). The constant `2` (and hence `4` in
  `zetaC_bound_ge1`) is not sharp. Rocq "axiom-clean"; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CZeta
import TDLean.Spectral.RPowerTail

namespace TDLean.Spectral.ZetaStripBound

open Complex Finset Filter Topology TDLean.Spectral.CZetaTerm TDLean.Spectral.CZeta

/-! ## A. The `p`-series partial sums, with the constant -/

/-- ORACLE: spectral-theory/ZetaStripBound.v : pseries_partial_ub.
`Σ_{n=0}^{N} (n+1)^{−p} ≤ 1 + 1/(p−1)` for `p > 1`. -/
theorem pseries_partial_ub (p : ℝ) (hp : 1 < p) (N : ℕ) :
    ∑ n ∈ range (N + 1), ((n : ℝ) + 1) ^ (-p) ≤ 1 + (p - 1)⁻¹ := by
  rcases N with _ | K
  · simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, Real.one_rpow]
    linarith [inv_pos.2 (show (0 : ℝ) < p - 1 by linarith)]
  · rw [sum_range_succ']
    have h := RPowerTail.ptail_ub p 1 K hp le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    have e : ∑ i ∈ range (K + 1), (((i + 1 : ℕ) : ℝ) + 1) ^ (-p)
        = ∑ i ∈ range (K + 1), (((1 + i : ℕ) : ℝ) + 1) ^ (-p) := by
      refine sum_congr rfl fun i _ => by rw [add_comm i 1]
    rw [e]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    linarith

/-- The infinite form: `∑' n, (n+1)^{−p} ≤ 1 + 1/(p−1)` for `p > 1`. -/
theorem pseries_tsum_le (p : ℝ) (hp : 1 < p) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-p) ≤ 1 + (p - 1)⁻¹ := by
  refine (summable_pseries p hp).tsum_le_of_sum_range_le fun n => ?_
  rcases n with _ | N
  · simp only [range_zero, sum_empty]
    linarith [inv_pos.2 (show (0 : ℝ) < p - 1 by linarith)]
  · exact pseries_partial_ub p hp N

/-! ## B. The modulus along a limit -/

/-- ORACLE: spectral-theory/ZetaStripBound.v : Cmod_opp'. -/
theorem Cmod_opp' (a : ℂ) : ‖-a‖ = ‖a‖ := norm_neg a

/-- ORACLE: spectral-theory/ZetaStripBound.v : Cmod_rev. -/
theorem Cmod_rev (a b : ℂ) : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b

/-- ORACLE: spectral-theory/ZetaStripBound.v : CUn_cv_Cmod. -/
theorem CUn_cv_Cmod (u : ℕ → ℂ) (l : ℂ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖l‖) :=
  h.norm

/-! ## C. The Euler–Maclaurin tail is bounded -/

/-- The sharp tail bound: `‖Σ gtermC s n‖ ≤ |s|(1 + 1/Re s)` for `Re s > 0`, `s ≠ 1`. -/
theorem norm_zetaDiffSum_le (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    ‖TDLean.Zeta.zetaDiffSum s‖ ≤ ‖s‖ * (1 + (s.re)⁻¹) := by
  have hg := gtermC_hasSum s H0 H1
  rw [← hg.tsum_eq]
  have hp := (summable_pseries (s.re + 1) (by linarith)).hasSum.mul_left ‖s‖
  refine (tsum_of_norm_bounded hp fun n => ?_).trans ?_
  · refine (norm_gtermC_le s n H0.le H1).trans (le_of_eq ?_)
    rw [show -s.re - 1 = -(s.re + 1) by ring]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    have := pseries_tsum_le (s.re + 1) (by linarith)
    rwa [show s.re + 1 - 1 = s.re by ring] at this

/-- ORACLE: spectral-theory/ZetaStripBound.v : Cmod_zeta_tail.
`|Σ gtermC s n| ≤ 2|s|(1 + 1/Re s)` for `Re s > 0`, `s ≠ 1`. -/
theorem Cmod_zeta_tail (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    ‖Classical.choose (gtermC_cv s H0 H1)‖ ≤ 2 * ‖s‖ * (1 + (s.re)⁻¹) := by
  have e : Classical.choose (gtermC_cv s H0 H1) = TDLean.Zeta.zetaDiffSum s := by
    rw [choose_gtermC_cv s H0 H1, TDLean.Zeta.zetaCont]; ring
  rw [e]
  have h := norm_zetaDiffSum_le s H0 H1
  have : 0 ≤ ‖s‖ * (1 + (s.re)⁻¹) := by have := inv_pos.2 H0; positivity
  linarith

/-! ## D. The bound -/

/-- ORACLE: spectral-theory/ZetaStripBound.v : Cmod_pos_of_ne0. -/
theorem Cmod_pos_of_ne0 (w : ℂ) (hw : w ≠ 0) : 0 < ‖w‖ := norm_pos_iff.2 hw

/-- ORACLE: spectral-theory/ZetaStripBound.v : Cmod_one. -/
theorem Cmod_one : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/ZetaStripBound.v : Cmod_Cinv. (`w ≠ 0` unnecessary.) -/
theorem Cmod_Cinv (w : ℂ) (_hw : w ≠ 0) : ‖w⁻¹‖ = ‖w‖⁻¹ := norm_inv w

/-- ORACLE: spectral-theory/ZetaStripBound.v : zetaC_bound.
`|ζ(s)| ≤ 1/|s−1| + 2|s|(1 + 1/Re s)` for `Re s > 0`, `s ≠ 1`. -/
theorem zetaC_bound (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    ‖zetaC s H0 H1‖ ≤ ‖s - 1‖⁻¹ + 2 * ‖s‖ * (1 + (s.re)⁻¹) := by
  rw [zetaC]
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv]
  linarith [Cmod_zeta_tail s H0 H1]

/-- **`zetaC_bound` for the repository's ζ** (Rocq constants): for `Re s > 0`, `s ≠ 1`,
`‖zetaCont s‖ ≤ 1/|s−1| + 2|s|(1 + 1/Re s)`. -/
theorem norm_zetaCont_le (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    ‖TDLean.Zeta.zetaCont s‖ ≤ ‖s - 1‖⁻¹ + 2 * ‖s‖ * (1 + (s.re)⁻¹) := by
  rw [← zetaC_eq_zetaCont s H0 H1]; exact zetaC_bound s H0 H1

/-- **Sharp form** (beyond Rocq): for `Re s > 0`, `s ≠ 1`,
`‖zetaCont s‖ ≤ 1/|s−1| + |s|(1 + 1/Re s)`. -/
theorem norm_zetaCont_le_sharp (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    ‖TDLean.Zeta.zetaCont s‖ ≤ ‖s - 1‖⁻¹ + ‖s‖ * (1 + (s.re)⁻¹) := by
  rw [TDLean.Zeta.zetaCont]
  refine (norm_add_le _ _).trans ?_
  rw [one_div, norm_inv]
  linarith [norm_zetaDiffSum_le s H0 H1]

/-! ## E. Polynomial growth on `Re s ≥ 1` -/

/-- ORACLE: spectral-theory/ZetaStripBound.v : zetaC_bound_ge1.
`|ζ(s)| ≤ 1 + 4|s|` when `Re s ≥ 1` and `|s − 1| ≥ 1`. -/
theorem zetaC_bound_ge1 (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (hre : 1 ≤ s.re)
    (hmod : 1 ≤ ‖s - 1‖) : ‖zetaC s H0 H1‖ ≤ 1 + 4 * ‖s‖ := by
  have hB := zetaC_bound s H0 H1
  have h1 : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmod
  have h2 : (s.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hre
  have hs := norm_nonneg s
  nlinarith

/-- Sharp form of `zetaC_bound_ge1`: `‖zetaCont s‖ ≤ 1 + 2|s|` when `Re s ≥ 1`, `|s − 1| ≥ 1`. -/
theorem norm_zetaCont_le_ge1_sharp (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (hre : 1 ≤ s.re)
    (hmod : 1 ≤ ‖s - 1‖) : ‖TDLean.Zeta.zetaCont s‖ ≤ 1 + 2 * ‖s‖ := by
  have hB := norm_zetaCont_le_sharp s H0 H1
  have h1 : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmod
  have h2 : (s.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hre
  have hs := norm_nonneg s
  nlinarith

end TDLean.Spectral.ZetaStripBound
