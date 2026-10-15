/-
  TDLean.Spectral.ZetaLineNonzero

  ORACLE: spectral-theory/ZetaLineNonzero.v

  WHAT IS PROVED. **`ζ(1 + it) ≠ 0` for every real `t ≠ 0`** (`zetaC_line_nonzero`), for
  Rocq's `zetaC` (= the repository's `TDLean.Zeta.zetaCont`), by the Hadamard–de la Vallée
  Poussin argument as the Rocq file runs it: with `σ = 1 + u`, `u → 0⁺`, the 3-4-1 inequality
  (`ThreeFourOne.tfo_zeta`) gives `1 ≤ |ζ(σ)|³|ζ(σ+it)|⁴|ζ(σ+2it)|`, while
  * `|ζ(σ)| ≤ 2/(σ−1)` on `(1,2]` (`zeta_cont_pole`, via the regular part `Σ gterm ∈ [0,1]`,
    `gterm_partial_bound`, `reg_bound`, and `|ζ(σ)| = zeta_cont σ`, `real_zeta_mod`);
  * `|ζ(σ+it)|/(σ−1) → |ζ'(1+it)|` if `ζ(1+it) = 0` (differentiability at the zero);
  * `|ζ(σ+2it)|` stays bounded (continuity at `1+2it`);
  so `1 ≤ 8·(|ζ(σ+it)|/(σ−1))⁴·|ζ(σ+2it)|·(σ−1) → 0`. Plus `zetaC_congr` (`zetaC` respects
  equality of points). All 5 Rocq results are ported with their names.

  TRANSCRIPTION. `mkC x y` is `(⟨x, y⟩ : ℂ)`, `Cmod` is `‖·‖`, `Cminus C1 s ≠ C0` is
  `1 − s ≠ 0`; `proj1_sig (gterm_cv s _ _)` is `Σ' n, gterm s n`; `sum_f_R0 f N` is
  `Σ_{n ∈ range (N+1)} f n`. Rocq's `ε`–`δ` instance of holomorphy (`zetaC_holo`) is used here
  through mathlib's `HasDerivAt.tendsto_slope_zero` along `σ ↓ 1`, the same estimate in limit
  form; Rocq's explicit choice of `σ = 1 + 1/(N+1)` is replaced by an eventually-argument.

  IDENTIFICATIONS (beyond Rocq). `zetaCont_line_nonzero`: `TDLean.Zeta.zetaCont (1 + it) ≠ 0`;
  `zetaCont_ne_zero_of_one_le_re'`: no zero on the closed half-plane `Re s ≥ 1` minus the pole
  (with `ThreeFourOne.zetaSeries_ne_zero` for `Re s > 1`). The repository already has an
  independent proof via `−ζ'/ζ` and zero orders (`TDLean.Zeta.zetaCont_ne_zero_of_re_eq_one`,
  `TDLean.Zeta.NonVanishing`); the proof here uses the Euler-product 3-4-1 route instead.

  FINDINGS. All true as stated; nothing vacuous. The theorem is exactly non-vanishing ON the
  line `Re s = 1`; it says nothing about zeros with `Re s < 1` (no zero-free region, nothing
  about the Riemann hypothesis). The header's "equivalent to the Prime Number Theorem" is
  commentary, not a theorem of the file. Axioms: Rocq closed; Lean the standard three.
-/
import TDLean.Spectral.ThreeFourOne
import TDLean.Spectral.CZetaHolo
import TDLean.Spectral.Ell2ZetaCont

namespace TDLean.Spectral.ZetaLineNonzero

open Complex Filter Topology Set Finset TDLean.Spectral.CZeta
open TDLean.Spectral.ZetaContinuation TDLean.Spectral.Ell2ZetaCont

/-! ## 0. `zetaC` is a congruence in its point -/

/-- ORACLE: spectral-theory/ZetaLineNonzero.v : zetaC_congr. -/
theorem zetaC_congr (s s' : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H0' : 0 < s'.re)
    (H1' : 1 - s' ≠ 0) (E : s = s') : zetaC s H0 H1 = zetaC s' H0' H1' := by
  subst E; rfl

/-! ## 1. the regular part of `zeta_cont` lies in `[0, 1]` -/

/-- ORACLE: spectral-theory/ZetaLineNonzero.v : gterm_partial_bound. -/
theorem gterm_partial_bound (s : ℝ) (N : ℕ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) :
    0 ≤ ∑ n ∈ range (N + 1), gterm s n ∧ ∑ n ∈ range (N + 1), gterm s n ≤ 1 :=
  ⟨sum_nonneg fun n _ => (g_bound s n Hs0 Hs1).1, gterm_partial_le_one s Hs0 Hs1 (N + 1)⟩

/-- ORACLE: spectral-theory/ZetaLineNonzero.v : reg_bound.
`0 ≤ Σ' gterm s n ≤ 1` (Rocq: the limit chosen by `gterm_cv`). -/
theorem reg_bound (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) :
    0 ≤ ∑' n, gterm s n ∧ ∑' n, gterm s n ≤ 1 :=
  ⟨tsum_nonneg fun n => (g_bound s n Hs0 Hs1).1,
    Real.tsum_le_of_sum_range_le (fun n => (g_bound s n Hs0 Hs1).1)
      (gterm_partial_le_one s Hs0 Hs1)⟩

/-- ORACLE: spectral-theory/ZetaLineNonzero.v : zeta_cont_pole.
The simple pole: `zeta_cont s ≤ 2/(s−1)` on `(1, 2]`. -/
theorem zeta_cont_pole (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hlt : 1 < s) (Hle : s ≤ 2) :
    zeta_cont s ≤ 2 / (s - 1) := by
  have hr := (reg_bound s Hs0 Hs1).2
  have hpos : 0 < s - 1 := by linarith
  have hinv : 1 ≤ (s - 1)⁻¹ := (one_le_inv₀ hpos).2 (by linarith)
  rw [zeta_cont, div_eq_mul_inv]
  linarith

/-- ORACLE: spectral-theory/ZetaLineNonzero.v : real_zeta_mod.
On the real axis, `|zetaC s| = zeta_cont s` for `s > 1`. -/
theorem real_zeta_mod (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (H0 : 0 < (⟨s, 0⟩ : ℂ).re)
    (H1 : 1 - (⟨s, 0⟩ : ℂ) ≠ 0) (Hs : 1 < s) : ‖zetaC ⟨s, 0⟩ H0 H1‖ = zeta_cont s := by
  have h : zetaC ⟨s, 0⟩ H0 H1 = (zeta_cont s : ℂ) := zetaC_agree s Hs0 Hs1 H0 H1
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have := (reg_bound s Hs0 Hs1).1
  have : 0 < (s - 1)⁻¹ := inv_pos.2 (by linarith)
  rw [zeta_cont]; linarith

/-- The pole bound for the repository's ζ: `|ζ(σ)| ≤ 2/(σ−1)` on `(1, 2]`. -/
theorem norm_zetaCont_real_le (σ : ℝ) (h1 : 1 < σ) (h2 : σ ≤ 2) :
    ‖TDLean.Zeta.zetaCont ⟨σ, 0⟩‖ ≤ 2 / (σ - 1) := by
  have H0 : 0 < (⟨σ, 0⟩ : ℂ).re := by simp; linarith
  have H1 : 1 - (⟨σ, 0⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← zetaC_eq_zetaCont _ H0 H1, real_zeta_mod σ (by linarith) h1.ne' H0 H1 h1]
  exact zeta_cont_pole σ (by linarith) h1.ne' h1 h2

/-! ## 2. the zero-free line -/

/-- **`ζ(1 + it) ≠ 0` for `t ≠ 0`** (repository ζ), by 3-4-1 as in the Rocq proof. -/
theorem zetaCont_line_nonzero (t : ℝ) (ht : t ≠ 0) : TDLean.Zeta.zetaCont ⟨1, t⟩ ≠ 0 := by
  intro hz
  set ζ := TDLean.Zeta.zetaCont
  set z1 : ℂ := ⟨1, t⟩ with hz1def
  set z2 : ℂ := ⟨1, 2 * t⟩ with hz2def
  have hz1 : z1 ≠ 1 := fun h => ht (by simpa [z1] using congrArg Complex.im h)
  have hz2 : z2 ≠ 1 := fun h => ht (by simpa [z2] using congrArg Complex.im h)
  have hd1 := (TDLean.Zeta.differentiableAt_zetaCont (by simp [z1]) hz1).hasDerivAt
  have hc2 := (TDLean.Zeta.differentiableAt_zetaCont (by simp [z2]) hz2).continuousAt
  have hofReal : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using (ne_of_gt (show (0 : ℝ) < u from hu))
  have hB : Tendsto (fun u : ℝ => ‖ζ (z1 + u)‖ / u) (𝓝[>] 0) (𝓝 ‖deriv ζ z1‖) := by
    refine (hd1.tendsto_slope_zero.comp hofReal).norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0 : ℝ) < u := hu
    simp only [Function.comp_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu']
    rw [show TDLean.Zeta.zetaCont z1 = 0 from hz, sub_zero, div_eq_inv_mul]
  have hC : Tendsto (fun u : ℝ => ‖ζ (z2 + u)‖) (𝓝[>] 0) (𝓝 ‖ζ z2‖) := by
    have h0 : Tendsto (fun u : ℝ => z2 + (u : ℂ)) (𝓝[>] 0) (𝓝 z2) := by
      have := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).const_add z2).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    exact (hc2.tendsto.comp h0).norm
  have hU : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hG : Tendsto (fun u : ℝ => 8 * (‖ζ (z1 + u)‖ / u) ^ 4 * ‖ζ (z2 + u)‖ * u) (𝓝[>] 0)
      (𝓝 0) := by
    have := (((hB.pow 4).const_mul 8).mul hC).mul hU
    simpa using this
  have hsmall := hG.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hbig : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ 8 * (‖ζ (z1 + u)‖ / u) ^ 4 * ‖ζ (z2 + u)‖ * u := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    obtain ⟨hu0, hu1⟩ := hu
    have hσ : 1 < 1 + u := by linarith
    have tfo := ThreeFourOne.tfo_zetaSeries (1 + u) t hσ
    have hre : ∀ y : ℝ, 1 < (⟨1 + u, y⟩ : ℂ).re := fun y => by simp; linarith
    rw [← TDLean.Zeta.zetaCont_eq_zetaSeries (hre 0), ← TDLean.Zeta.zetaCont_eq_zetaSeries (hre t),
      ← TDLean.Zeta.zetaCont_eq_zetaSeries (hre (2 * t))] at tfo
    have e1 : (⟨1 + u, t⟩ : ℂ) = z1 + u := Complex.ext (by simp [z1]) (by simp [z1])
    have e2 : (⟨1 + u, 2 * t⟩ : ℂ) = z2 + u := Complex.ext (by simp [z2]) (by simp [z2])
    rw [e1, e2] at tfo
    have hA : ‖ζ ⟨1 + u, 0⟩‖ ≤ 2 / u := by
      have := norm_zetaCont_real_le (1 + u) hσ (by linarith)
      rwa [show 1 + u - 1 = u by ring] at this
    set A := ‖ζ ⟨1 + u, 0⟩‖
    set B := ‖ζ (z1 + u)‖
    set C := ‖ζ (z2 + u)‖
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    have hC0 : 0 ≤ C := norm_nonneg _
    have h3 : A ^ 3 ≤ (2 / u) ^ 3 := pow_le_pow_left₀ hA0 hA 3
    have hle : A ^ 3 * B ^ 4 * C ≤ (2 / u) ^ 3 * B ^ 4 * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hC0
    have heq : (2 / u) ^ 3 * B ^ 4 * C = 8 * (B / u) ^ 4 * C * u := by
      field_simp; ring
    linarith
  obtain ⟨u, h1, h2⟩ := (hsmall.and hbig).exists
  linarith

/-- ORACLE: spectral-theory/ZetaLineNonzero.v : zetaC_line_nonzero.
**The zero-free line**: `zetaC (1 + it) ≠ 0` for every real `t ≠ 0`. -/
theorem zetaC_line_nonzero (t : ℝ) (Ht : t ≠ 0) (H0 : 0 < (⟨1, t⟩ : ℂ).re)
    (H1 : 1 - (⟨1, t⟩ : ℂ) ≠ 0) : zetaC ⟨1, t⟩ H0 H1 ≠ 0 := by
  rw [zetaC_eq_zetaCont]; exact zetaCont_line_nonzero t Ht

/-- No zero of the repository's ζ on `Re s ≥ 1`, `s ≠ 1` (3-4-1 route; cf. the independent
`TDLean.Zeta.zetaCont_ne_zero_of_one_le_re`). -/
theorem zetaCont_ne_zero_of_one_le_re' {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    TDLean.Zeta.zetaCont s ≠ 0 := by
  rcases lt_or_eq_of_le hs with h | h
  · rw [TDLean.Zeta.zetaCont_eq_zetaSeries h]
    have := ThreeFourOne.zetaSeries_ne_zero s.re s.im h
    rwa [show (⟨s.re, s.im⟩ : ℂ) = s from rfl] at this
  · have hsim : s.im ≠ 0 := fun him => hs1 (Complex.ext (by simp [← h]) (by simp [him]))
    have := zetaCont_line_nonzero s.im hsim
    rwa [show (⟨1, s.im⟩ : ℂ) = s from Complex.ext (by simp [← h]) rfl] at this

end TDLean.Spectral.ZetaLineNonzero
