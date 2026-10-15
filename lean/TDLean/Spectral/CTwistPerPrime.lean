/-
  TDLean.Spectral.CTwistPerPrime

  ORACLE: spectral-theory/CTwistPerPrime.v

  WHAT IS PROVED. All four Rocq results and the definition `Lc`.
  * `dchar_index_add`: `χ_a(n) χ_b(n) = χ_{a+b}(n)` for every `p, g, a, b, n` (no hypotheses;
    the exponent is `a · dlog`, so this is `pow_add`); `dchar_sq`: `χ_a(n)² = χ_{2a}(n)`.
  * `Lc c r = −½ log(1 − 2rc + r²)`, so `L θ r = Lc (cos θ) r` (`L_is_Lc`), and the 3-4-1
    per-prime inequality in the cosine parameter: for `0 ≤ r < 1`, `−1 ≤ c ≤ 1`,
    `0 ≤ 3 Lc 1 r + 4 Lc c r + Lc (2c² − 1) r` (`per_prime_log_c`), from
    `EulerFactorLog.per_prime_log` at `φ = arccos c`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `dcharMC_index_add`: `dcharMC a * dcharMC b = dcharMC (a + b)` as mathlib Dirichlet
    characters (`MulChar` product), the dual group law the Rocq header describes.
  * `Lc_eq_neg_log_norm`: for every `z : ℂ`, `Lc (Re z / ‖z‖) ‖z‖ = −log ‖1 − z‖` — the
    cosine parameter is produced algebraically, no argument function needed (as the header says).
  * `three_four_one_complex`: for `‖z‖ < 1`,
    `0 ≤ −3 log(1 − ‖z‖) − 4 log ‖1 − z‖ − log ‖1 − z²/‖z‖‖`; with `z = χ(q) q^{−s}` (`|χ(q)|=1`)
    the last point is `χ(q)² q^{−σ−2it}`, the per-prime form used toward `L(1+it, χ) ≠ 0`.

  FINDINGS. All true as stated, none vacuous. `dchar_index_add` needs no hypothesis on `p`, `g`.
  Nothing about `L(1+it, χ) ≠ 0` itself is proved here. `Lc` uses `Real.log`, as `L` does in
  `EulerFactorLog`, so `L_is_Lc` is definitional; the literal Rocq `Lc` (Rocq `ln`, `0` on
  `(−∞, 0]`) agrees for `|c| ≤ 1`, where `1 − 2rc + r² ≥ 0` (`Lc_eq_coq`). For `|c| > 1` the
  two differ (Rocq gives `0` where `Real.log` gives `log |·|`), irrelevant to every use here.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerFactorLog
import TDLean.Spectral.DirichletModP

namespace TDLean.Spectral.CTwistPerPrime

open Complex
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC)
open TDLean.Spectral.EulerFactorLog (L per_prime_log)

/-! ## 1. the dual group law for `dchar` -/

/-- ORACLE: spectral-theory/CTwistPerPrime.v : dchar_index_add.
`χ_a(n) χ_b(n) = χ_{a+b}(n)`, for all `p, g, a, b, n`. -/
theorem dchar_index_add (p g a b n : ℕ) :
    dchar p g a n * dchar p g b n = dchar p g (a + b) n := by
  unfold dchar
  split_ifs
  · ring
  · rw [← pow_add, add_mul]

/-- ORACLE: spectral-theory/CTwistPerPrime.v : dchar_sq. `χ_a(n)² = χ_{2a}(n)`. -/
theorem dchar_sq (p g a n : ℕ) : dchar p g a n * dchar p g a n = dchar p g (2 * a) n := by
  rw [dchar_index_add, two_mul]

/-- **Beyond Rocq.** The dual group law for mathlib Dirichlet characters:
`dcharMC a * dcharMC b = dcharMC (a + b)` in `DirichletCharacter ℂ p`. -/
theorem dcharMC_index_add (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (a b : ℕ) :
    dcharMC p g hp hg hord a * dcharMC p g hp hg hord b = dcharMC p g hp hg hord (a + b) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  ext u
  have hx : ((u : ZMod p).val : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  rw [MulChar.coeToFun_mul, Pi.mul_apply, ← hx, ← dchar_eq_dcharMC, ← dchar_eq_dcharMC,
    ← dchar_eq_dcharMC, dchar_index_add]

/-! ## 2. the 3-4-1 inequality, reparametrised by `c = cos φ` -/

/-- ORACLE: spectral-theory/CTwistPerPrime.v : Lc. `Lc c r = −½ log (1 − 2rc + r²)`. -/
noncomputable def Lc (c r : ℝ) : ℝ := -2⁻¹ * Real.log (1 - 2 * r * c + r ^ 2)

/-- The literal Rocq `Lc` (Rocq's `ln`) is `Lc` whenever `|c| ≤ 1`. -/
theorem Lc_eq_coq (c r : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) :
    -2⁻¹ * CoqReals.ln (1 - 2 * r * c + r ^ 2) = Lc c r := by
  have h0 : 0 ≤ 1 - 2 * r * c + r ^ 2 := by
    rw [← Real.cos_arccos hc.1 hc.2]; exact EulerFactorLog.quad_nonneg _ r
  rcases h0.lt_or_eq with h | h
  · rw [CoqReals.ln_of_pos h, Lc]
  · rw [CoqReals.ln_of_nonpos h.symm.le, Lc, ← h, Real.log_zero]

/-- ORACLE: spectral-theory/CTwistPerPrime.v : L_is_Lc. -/
theorem L_is_Lc (th r : ℝ) : L th r = Lc (Real.cos th) r := rfl

/-- ORACLE: spectral-theory/CTwistPerPrime.v : per_prime_log_c.
The 3-4-1 per-prime inequality in the cosine parameter `c ∈ [−1, 1]`. -/
theorem per_prime_log_c (c r : ℝ) (hr : 0 ≤ r ∧ r < 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    0 ≤ 3 * Lc 1 r + 4 * Lc c r + Lc (2 * c * c - 1) r := by
  have H := per_prime_log (Real.arccos c) r hr
  rw [L_is_Lc, L_is_Lc, L_is_Lc, Real.cos_zero, Real.cos_arccos hc.1 hc.2, Real.cos_two_mul,
    Real.cos_arccos hc.1 hc.2] at H
  convert H using 3; ring

/-! ## Beyond Rocq: the cosine parameter of a complex number -/

/-- **`Lc (Re z / ‖z‖) ‖z‖ = −log ‖1 − z‖`** for every `z : ℂ` (also `z = 0`). -/
theorem Lc_eq_neg_log_norm (z : ℂ) : Lc (z.re / ‖z‖) ‖z‖ = -Real.log ‖1 - z‖ := by
  have hq : 1 - 2 * ‖z‖ * (z.re / ‖z‖) + ‖z‖ ^ 2 = normSq (1 - z) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have e1 : ‖z‖ * (z.re / ‖z‖) = z.re := by field_simp
    rw [mul_assoc, e1, ← Complex.normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im]
    ring
  rw [Lc, hq, Complex.norm_def, Real.log_sqrt (normSq_nonneg _)]
  ring

/-- `Lc 1 r = −log (1 − r)` (for every `r`, `Real.log` being even). -/
theorem Lc_one (r : ℝ) : Lc 1 r = -Real.log (1 - r) := by
  rw [Lc, show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring, Real.log_pow]
  push_cast; ring

/-- **Beyond Rocq: the 3-4-1 inequality at a complex point.** For `‖z‖ < 1`,
`0 ≤ −3 log(1 − ‖z‖) − 4 log ‖1 − z‖ − log ‖1 − z²/‖z‖‖`. -/
theorem three_four_one_complex (z : ℂ) (hz : ‖z‖ < 1) :
    0 ≤ -3 * Real.log (1 - ‖z‖) - 4 * Real.log ‖1 - z‖ - Real.log ‖1 - z ^ 2 / ‖z‖‖ := by
  set r := ‖z‖ with hr
  set c := z.re / r with hc
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    rcases eq_or_ne r 0 with h0 | h0
    · rw [hc, h0, div_zero]; norm_num
    have hpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have := abs_re_le_norm z
    rw [← hr] at this
    constructor
    · rw [hc, le_div_iff₀ hpos]; linarith [neg_abs_le z.re]
    · rw [hc, div_le_iff₀ hpos]; linarith [le_abs_self z.re]
  have H := per_prime_log_c c r ⟨norm_nonneg _, hz⟩ hc1
  have h2 : Lc (2 * c * c - 1) r = -Real.log ‖1 - z ^ 2 / (r : ℂ)‖ := by
    rcases eq_or_ne r 0 with h0 | h0
    · have hz0 : z = 0 := norm_eq_zero.1 (hr ▸ h0)
      simp [Lc, h0, hz0]
    have hw : ‖z ^ 2 / (r : ℂ)‖ = r := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        ← hr, sq, mul_div_assoc, div_self h0, mul_one]
    rw [← Lc_eq_neg_log_norm, hw]
    congr 1
    have hre : (z ^ 2 / (r : ℂ)).re = (z.re ^ 2 - z.im ^ 2) / r := by
      rw [Complex.div_ofReal_re, sq, mul_re, sq, sq]
    have hrr : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [hr, ← Complex.normSq_eq_norm_sq, normSq_apply]; ring
    rw [hre, hc]
    field_simp
    linear_combination -hrr
  have h1 : Lc c r = -Real.log ‖1 - z‖ := Lc_eq_neg_log_norm z
  rw [Lc_one r, h1, h2] at H
  linarith

end TDLean.Spectral.CTwistPerPrime
