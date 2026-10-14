/-
  TDLean.Spectral.ZetaResidue

  ORACLE: spectral-theory/ZetaResidue.v

  WHAT IS PROVED. The residue of ζ at `s = 1`, quantitatively. From the trapezoid form
  `zetaC s = 1/(s−1) + 1/2 + Hsum s` (wave 8 `ZetaEM.zetaC_trapezoid`) and the `M = 0` tail
  bound `ZetaEM.htermC_tail`:
  * `Rpower_base1`: `Rpower 1 y = 1`;
  * `Cmod_htermC_0`: `‖htermC s 0‖ ≤ Kh s` (`Re s ≥ 0`, `s ≠ 1`), `Kh s = |s||s+1|/6`;
  * `Hsum_bound`: `‖Hsum s‖ ≤ 2·Kh s` (`Re s > 0`, `s ≠ 1`);
  * `Kh_near_one`: `|s − 1| ≤ 1/2 ⟹ Kh s ≤ 5/8`;
  * `zeta_residue_bound`: for `Re s > 0`, `s ≠ 1`, `|s − 1| ≤ 1/2`:
    `|(s − 1)·ζ(s) − 1| ≤ 2|s − 1|`;
  * `zeta_residue_one`: `(s − 1)·ζ(s) → 1` as `s → 1`, in ε–δ form.
  All 6 Rocq results are ported.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `Cminus C1 s ≠ C0` is `1 − s ≠ 0`, `RtoC (/2)` is
  `((2⁻¹ : ℝ) : ℂ)`; `Rpower` is `CoqReals.Rpower` (`DICTIONARY.md`).

  REPOSITORY / MATHLIB IDENTIFICATIONS. `zetaC = TDLean.Zeta.zetaCont` on the domain (wave 8
  `CZeta.zetaC_eq_zetaCont`), so:
  * `zetaCont_residue_bound`: `‖(s − 1)·zetaCont s − 1‖ ≤ 2‖s − 1‖` for `Re s > 0`, `s ≠ 1`,
    `‖s − 1‖ ≤ 1/2`;
  * `zeta_residue_one_tendsto`: `Tendsto (fun s ↦ (s − 1)·zetaCont s) (𝓝[≠] 1) (𝓝 1)`, proved
    here from the bound. This is the statement of wave 4's
    `CZetaRegular.tendsto_sub_one_mul_zetaCont` (there via holomorphy of the regular part);
    `zeta_residue_one_tendsto_eq` records that the two coincide. The residue of the completed
    `Λ` is wave 5's `FEResidue.completedZeta_residue_one`.
  * `Rpower_base1` is `Real.one_rpow` through `CoqReals.Rpower_eq_rpow`.

  FINDINGS. All true as stated, with the hypotheses used. The constant `2` is not sharp near
  `1`: `((s − 1)ζ(s) − 1)/(s − 1) = ζ(s) − 1/(s − 1) → γ` (wave 6
  `CZetaRegular5.zetaCont_sub_pole_tendsto`; `residue_slope_tendsto`), so the best constant as
  `s → 1` is Euler's `γ ≈ 0.577`; equivalently `s ↦ (s − 1)ζ(s)` (the regular function
  `CZetaRegular.Breg`) has value `1` and derivative `γ` at `1` (`hasDerivAt_Breg_one`).
  The header's "Bfn holomorphic at 1" is wave 4's `CZetaRegular.differentiableAt_Breg`.
  Nothing here concerns zeros of ζ. Rocq axioms: closed; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaEM
import TDLean.Spectral.CZetaRegular
import TDLean.Spectral.CZetaRegular3
import TDLean.Spectral.CZetaRegular5

namespace TDLean.Spectral.ZetaResidue

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CZeta
  TDLean.Spectral.ZetaTrap TDLean.Spectral.ZetaEM

/-- ORACLE: spectral-theory/ZetaResidue.v : Rpower_base1. -/
theorem Rpower_base1 (y : ℝ) : Rpower 1 y = 1 := by
  rw [Rpower_eq_rpow one_pos, Real.one_rpow]

/-! ## The regular part is bounded -/

/-- ORACLE: spectral-theory/ZetaResidue.v : Cmod_htermC_0. -/
theorem Cmod_htermC_0 (s : ℂ) (hs : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) : ‖htermC s 0‖ ≤ Kh s := by
  have hb := Cmod_htermC_bound s 0 hs hs1
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hb
  exact hb

/-- ORACLE: spectral-theory/ZetaResidue.v : Hsum_bound.
The regular part `Hsum s = ζ(s) − 1/(s−1) − 1/2` is bounded by `2·Kh s`. -/
theorem Hsum_bound (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : ‖Hsum s H0 H1‖ ≤ 2 * Kh s := by
  have ht := htermC_tail s H0 H1 0
  rw [CSeries.Cpsum_eq, sum_range_one] at ht
  simp only [Nat.cast_zero, zero_add, Rpower_base1, mul_one, div_one] at ht
  have hh := Cmod_htermC_0 s H0.le H1
  calc ‖Hsum s H0 H1‖ = ‖(Hsum s H0 H1 - htermC s 0) + htermC s 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖Hsum s H0 H1 - htermC s 0‖ + ‖htermC s 0‖ := norm_add_le _ _
    _ ≤ 2 * Kh s := by linarith

/-- ORACLE: spectral-theory/ZetaResidue.v : Kh_near_one. -/
theorem Kh_near_one (s : ℂ) (hd : ‖s - 1‖ ≤ 2⁻¹) : Kh s ≤ 5 / 8 := by
  have hs : ‖s‖ ≤ 3 / 2 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  have hs1 : ‖s + 1‖ ≤ 5 / 2 := by
    calc ‖s + 1‖ = ‖(s - 1) + 2‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 2 := by rw [Complex.norm_two]; linarith
  have h0 := norm_nonneg s
  have h1 := norm_nonneg (s + 1)
  unfold Kh
  nlinarith [mul_le_mul hs hs1 h1 (by norm_num)]

/-! ## The residue -/

/-- ORACLE: spectral-theory/ZetaResidue.v : zeta_residue_bound.
`|(s − 1)ζ(s) − 1| ≤ 2|s − 1|` for `Re s > 0`, `s ≠ 1`, `|s − 1| ≤ 1/2`. -/
theorem zeta_residue_bound (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (hd : ‖s - 1‖ ≤ 2⁻¹) :
    ‖(s - 1) * zetaC s H0 H1 - 1‖ ≤ 2 * ‖s - 1‖ := by
  have hne : s - 1 ≠ 0 := fun h => H1 (by linear_combination -h)
  have hsplit : (s - 1) * zetaC s H0 H1 - 1
      = (s - 1) * (((2⁻¹ : ℝ) : ℂ) + Hsum s H0 H1) := by
    rw [zetaC_trapezoid s H0 H1]; field_simp; ring
  rw [hsplit, norm_mul]
  have hreg : ‖((2⁻¹ : ℝ) : ℂ) + Hsum s H0 H1‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [Hsum_bound s H0 H1, Kh_near_one s hd]
  have := norm_nonneg (s - 1)
  nlinarith

/-- ORACLE: spectral-theory/ZetaResidue.v : zeta_residue_one.
`(s − 1)ζ(s) → 1` as `s → 1`, in ε–δ form with the domain proofs quantified. -/
theorem zeta_residue_one (eps : ℝ) (he : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0), ‖s - 1‖ < del →
      ‖(s - 1) * zetaC s H0 H1 - 1‖ < eps := by
  refine ⟨min 2⁻¹ (eps / 2), lt_min (by norm_num) (by linarith), fun s H0 H1 hd => ?_⟩
  have hd2 : ‖s - 1‖ ≤ 2⁻¹ := hd.le.trans (min_le_left _ _)
  have hd3 : ‖s - 1‖ < eps / 2 := hd.trans_le (min_le_right _ _)
  linarith [zeta_residue_bound s H0 H1 hd2]

/-! ## For the repository's ζ -/

/-- `zeta_residue_bound` for `TDLean.Zeta.zetaCont`. -/
theorem zetaCont_residue_bound (s : ℂ) (H0 : 0 < s.re) (hs1 : s ≠ 1) (hd : ‖s - 1‖ ≤ 2⁻¹) :
    ‖(s - 1) * TDLean.Zeta.zetaCont s - 1‖ ≤ 2 * ‖s - 1‖ := by
  have H1 : 1 - s ≠ 0 := fun h => hs1 (by linear_combination -h)
  rw [← zetaC_eq_zetaCont s H0 H1]
  exact zeta_residue_bound s H0 H1 hd

/-- `zeta_residue_one` as a filter limit, proved from the bound. -/
theorem zeta_residue_one_tendsto :
    Tendsto (fun s => (s - 1) * TDLean.Zeta.zetaCont s) (𝓝[≠] 1) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro eps he
  refine ⟨min 2⁻¹ (eps / 2), lt_min (by norm_num) (by linarith), fun s hs1 hd => ?_⟩
  rw [dist_eq_norm] at hd ⊢
  have hd2 : ‖s - 1‖ ≤ 2⁻¹ := hd.le.trans (min_le_left _ _)
  have hd3 : ‖s - 1‖ < eps / 2 := hd.trans_le (min_le_right _ _)
  have hre : 0 < s.re := by
    have := abs_re_le_norm (s - 1)
    rw [sub_re, one_re] at this
    linarith [neg_abs_le (s.re - 1)]
  linarith [zetaCont_residue_bound s hre hs1 hd2]

/-- It is wave 4's `CZetaRegular.tendsto_sub_one_mul_zetaCont` (same proposition). -/
theorem zeta_residue_one_tendsto_eq :
    zeta_residue_one_tendsto = CZetaRegular.tendsto_sub_one_mul_zetaCont := rfl

/-! ## The constant `2` is not sharp: the slope is `γ` -/

/-- `((s − 1)ζ(s) − 1)/(s − 1) → γ` as `s → 1`, `s ≠ 1` (wave 6
`CZetaRegular5.zetaCont_sub_pole_tendsto`). -/
theorem residue_slope_tendsto :
    Tendsto (fun s => ((s - 1) * TDLean.Zeta.zetaCont s - 1) / (s - 1)) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  refine (CZetaRegular5.zetaCont_sub_pole_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - 1 ≠ 0 := sub_ne_zero.2 hs
  field_simp

/-- The regular function `Breg s = 1 + (s − 1)·zetaDiffSum s` (`= (s − 1)ζ(s)` for `s ≠ 1`)
has derivative `γ` at `s = 1`. -/
theorem hasDerivAt_Breg_one :
    HasDerivAt CZetaRegular.Breg (Real.eulerMascheroniConstant : ℂ) 1 := by
  have hd := (TDLean.Zeta.differentiableAt_zetaDiffSum (s₀ := 1) (by simp)).hasDerivAt
  have h := ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).mul hd
  have h2 := h.const_add 1
  simp only [id, sub_self, zero_mul, add_zero, one_mul] at h2
  rw [CZetaRegular3.zetaDiffSum_one_eq_eulerMascheroni] at h2
  exact h2

end TDLean.Spectral.ZetaResidue
