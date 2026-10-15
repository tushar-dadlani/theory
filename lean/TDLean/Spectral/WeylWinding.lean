/-
  TDLean.Spectral.WeylWinding

  ORACLE: spectral-theory/WeylWinding.v

  WHAT THE ROCQ FILE PROVES. For `Wxi t = cayley (Ξ t)` (`WeylFunction.Wxi`,
  `cayley z = (z − i)/(z + i)`, `Ξ = xir`):
  * `Im (cayley x) · (x² + 1) = −2x` for real `x` (`cayley_RtoC_Im`, `Wxi_Im_num`), so
    `Im Wxi t` has the sign of `−Ξ(t)`: `= 0 ↔ Ξ = 0`, `> 0 ↔ Ξ < 0`, `< 0 ↔ Ξ > 0`
    (`Wxi_Im_zero_iff`, `Wxi_Im_pos_iff`, `Wxi_Im_neg_iff`; `xir_denom_pos`);
  * `Wxi t ≠ 1` (`Wxi_never_one`); `Wxi t = −1 ↔ Im Wxi t = 0` (`Wxi_antipode_iff`);
  * if `Ξ` changes sign on `[a, b]` there is `t ∈ (a, b)` with `Wxi t = −1`, and the imaginary
    parts at `a`, `b` have the opposite signs (`weyl_halfwinding_up`, `weyl_halfwinding_down`);
  * for an increasing sample with parity-alternating signs of `Ξ`, each gap contains a `t`
    with `Wxi t = −1` (`weyl_winding_count`).
  All 11 Rocq results are ported with their names.

  WHAT IT DOES NOT PROVE. No winding number is computed or counted, and every crossing
  statement is CONDITIONAL on sign hypotheses about `Ξ` that the file does not establish. The
  "half-windings" are the sign changes of `Ξ` (`ZeroCounting`) read through `cayley`.

  MATHLIB / REPOSITORY IDENTIFICATIONS AND BEYOND ROCQ.
  * `Wxi_phase`: `Wxi t = exp(i θ(t))` with the continuous phase `θ(t) = 2 arctan Ξ(t) − π`
    (`Real.arctan`), `θ(t) ∈ (−2π, 0)` (`phase_mem`), `θ(t) = −π ↔ Ξ(t) = 0` (`phase_eq_neg_pi`).
    Hence the honest reading of "winding": the phase is a continuous lift that never leaves
    `(−2π, 0)`, so `Wxi` never completes a turn; the "half-windings" go back and forth through
    `θ = −π`, i.e. through `Wxi = −1`.
  * `Wxi_im_eq`, `Wxi_re_eq`: the explicit formula
    `Wxi t = ((Ξ² − 1) − 2Ξ i)/(Ξ² + 1)`.
  * `Wxi_antipode_count`: with the kernel-checked signs `Ξ(14) > 0`, `Ξ(15) < 0`, `Ξ(22) > 0`,
    `Ξ(26) < 0` (`XirSignChange`, `SecondZeroChk22`, `ThirdZeroChk26`), `Wxi = −1` at three
    points `14 < t₁ < 15 < t₂ < 22 < t₃ < 26`.

  FINDINGS. All Rocq statements true as stated; the crossing theorems are conditional; the
  name "winding" is not borne out (the total winding is zero, `phase_mem`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.SelfAdjointExtension
import TDLean.Spectral.WeylFunction
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.ThirdZeroChk26

namespace TDLean.Spectral.WeylWinding

open Complex
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.BerryKeatingDilation (spec Bxi spec_Bxi_xir)
open TDLean.Spectral.SelfAdjointExtension (cayley)
open TDLean.Spectral.WeylFunction (Wxi uDir uDir_ne_C1 zeros_are_Dirichlet_phase cayley_eq_uDir)

/-! ## A. The imaginary part of the Weyl phase tracks `−Ξ` -/

/-- ORACLE: spectral-theory/WeylWinding.v : cayley_RtoC_Im.
`Im (cayley x) · (x² + 1) = −2x`. -/
theorem cayley_RtoC_Im (x : ℝ) : (cayley x).im * (x * x + 1) = -(2 * x) := by
  have hd := SelfAdjointExtension.ofReal_add_I_ne_zero x
  have hn : normSq ((x : ℂ) + I) = x * x + 1 := by simp [normSq_apply]
  rw [cayley, div_im]
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, hn]
  field_simp
  ring

/-- `Re (cayley x) · (x² + 1) = x² − 1` (as in `WeylFunction.cayley_RtoC_Re`). -/
theorem cayley_RtoC_Re (x : ℝ) : (cayley x).re * (x * x + 1) = x * x - 1 :=
  WeylFunction.cayley_RtoC_Re x

/-- ORACLE: spectral-theory/WeylWinding.v : Wxi_Im_num. -/
theorem Wxi_Im_num (t : ℝ) : (Wxi t).im * (xir t * xir t + 1) = -(2 * xir t) :=
  cayley_RtoC_Im _

/-- ORACLE: spectral-theory/WeylWinding.v : xir_denom_pos. -/
theorem xir_denom_pos (t : ℝ) : 0 < xir t * xir t + 1 := by nlinarith [mul_self_nonneg (xir t)]

/-- ORACLE: spectral-theory/WeylWinding.v : Wxi_Im_zero_iff. -/
theorem Wxi_Im_zero_iff (t : ℝ) : (Wxi t).im = 0 ↔ xir t = 0 := by
  have HN := Wxi_Im_num t; have Hd := xir_denom_pos t
  constructor
  · intro h; rw [h] at HN; linarith
  · intro h; rw [h] at HN; simpa using HN

/-- ORACLE: spectral-theory/WeylWinding.v : Wxi_Im_pos_iff. -/
theorem Wxi_Im_pos_iff (t : ℝ) : 0 < (Wxi t).im ↔ xir t < 0 := by
  have HN := Wxi_Im_num t; have Hd := xir_denom_pos t
  constructor
  · intro h; nlinarith
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' Hd.le]

/-- ORACLE: spectral-theory/WeylWinding.v : Wxi_Im_neg_iff. -/
theorem Wxi_Im_neg_iff (t : ℝ) : (Wxi t).im < 0 ↔ 0 < xir t := by
  have HN := Wxi_Im_num t; have Hd := xir_denom_pos t
  constructor
  · intro h; nlinarith
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith [mul_nonneg h' Hd.le]

/-! ## B. `Wxi` avoids `+1`; `−1` is its only real value -/

/-- ORACLE: spectral-theory/WeylWinding.v : Wxi_never_one. `Wxi t ≠ 1`. -/
theorem Wxi_never_one (t : ℝ) : Wxi t ≠ 1 := by
  intro H
  have Him : (Wxi t).im = 0 := by rw [H]; rfl
  have HD := (zeros_are_Dirichlet_phase t).1 ((spec_Bxi_xir t).2 ((Wxi_Im_zero_iff t).1 Him))
  rw [H] at HD
  exact uDir_ne_C1 HD.symm

/-- ORACLE: spectral-theory/WeylWinding.v : Wxi_antipode_iff.
`Wxi t = −1 ↔ Im Wxi t = 0`. -/
theorem Wxi_antipode_iff (t : ℝ) : Wxi t = uDir ↔ (Wxi t).im = 0 := by
  constructor
  · intro H; rw [H]; simp [uDir]
  · intro H
    exact (zeros_are_Dirichlet_phase t).1 ((spec_Bxi_xir t).2 ((Wxi_Im_zero_iff t).1 H))

/-! ## C. A sign change of `Ξ` is a crossing of `−1` -/

/-- ORACLE: spectral-theory/WeylWinding.v : weyl_halfwinding_up.
`Ξ(a) < 0 < Ξ(b)` ⟹ `Wxi t = −1` for some `t ∈ (a, b)`, `Im Wxi a > 0 > Im Wxi b`. -/
theorem weyl_halfwinding_up (a b : ℝ) (hab : a < b) (ha : xir a < 0) (hb : 0 < xir b) :
    ∃ t, (a < t ∧ t < b) ∧ Wxi t = uDir ∧ 0 < (Wxi a).im ∧ (Wxi b).im < 0 := by
  obtain ⟨t, ht, hs⟩ := ZeroCounting.sign_change_zero_up a b hab ha hb
  exact ⟨t, ht, (zeros_are_Dirichlet_phase t).1 hs, (Wxi_Im_pos_iff a).2 ha,
    (Wxi_Im_neg_iff b).2 hb⟩

/-- ORACLE: spectral-theory/WeylWinding.v : weyl_halfwinding_down.
`Ξ(a) > 0 > Ξ(b)` ⟹ `Wxi t = −1` for some `t ∈ (a, b)`, `Im Wxi a < 0 < Im Wxi b`. -/
theorem weyl_halfwinding_down (a b : ℝ) (hab : a < b) (ha : 0 < xir a) (hb : xir b < 0) :
    ∃ t, (a < t ∧ t < b) ∧ Wxi t = uDir ∧ (Wxi a).im < 0 ∧ 0 < (Wxi b).im := by
  obtain ⟨t, ht, hs⟩ := ZeroCounting.sign_change_zero_down a b hab ha hb
  exact ⟨t, ht, (zeros_are_Dirichlet_phase t).1 hs, (Wxi_Im_neg_iff a).2 ha,
    (Wxi_Im_pos_iff b).2 hb⟩

/-! ## D. Alternating samples -/

/-- ORACLE: spectral-theory/WeylWinding.v : weyl_winding_count.
For `s 0 < … < s n` with parity-alternating signs of `Ξ`, each gap `(s i, s (i+1))`, `i < n`,
contains a `t` with `Wxi t = −1`. (Conditional; no winding number is involved.) -/
theorem weyl_winding_count (s : ℕ → ℝ) (n : ℕ) (Hmono : ∀ i, i < n → s i < s (i + 1))
    (Hsign : ∀ i, i ≤ n → ZeroCounting.alt_sign s i) :
    ∀ i, i < n → ∃ t, (s i < t ∧ t < s (i + 1)) ∧ Wxi t = uDir := by
  intro i hi
  obtain ⟨t, ht, hs⟩ := ZeroCounting.alternation_zeros s n Hmono Hsign i hi
  exact ⟨t, ht, (zeros_are_Dirichlet_phase t).1 hs⟩

/-! ## E. Beyond Rocq: the explicit formula and the continuous phase -/

/-- `Re Wxi t = (Ξ² − 1)/(Ξ² + 1)`. -/
theorem Wxi_re_eq (t : ℝ) : (Wxi t).re = (xir t ^ 2 - 1) / (xir t ^ 2 + 1) := by
  have h := cayley_RtoC_Re (xir t)
  rw [eq_div_iff (by nlinarith [sq_nonneg (xir t)])]
  change (cayley (xir t)).re * _ = _
  nlinarith [h]

/-- `Im Wxi t = −2Ξ/(Ξ² + 1)`. -/
theorem Wxi_im_eq (t : ℝ) : (Wxi t).im = -(2 * xir t) / (xir t ^ 2 + 1) := by
  have h := Wxi_Im_num t
  rw [eq_div_iff (by nlinarith [sq_nonneg (xir t)])]
  nlinarith [h]

/-- The phase of `cayley x`: `cayley x = exp(i (2 arctan x − π))`. -/
theorem cayley_eq_exp (x : ℝ) :
    cayley x = Complex.exp (((2 * Real.arctan x - Real.pi : ℝ) : ℂ) * I) := by
  have hd : (0 : ℝ) < x * x + 1 := by nlinarith [mul_self_nonneg x]
  have hs : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi, Real.cos_two_mul, Real.cos_arctan]
    have h := cayley_RtoC_Re x
    have e : (cayley x).re = (x * x - 1) / (x * x + 1) := by
      rw [eq_div_iff hd.ne']; exact h
    rw [e, div_pow, one_pow, hs]
    field_simp
    ring
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi, Real.sin_two_mul, Real.cos_arctan,
      Real.sin_arctan]
    have h := cayley_RtoC_Im x
    have e : (cayley x).im = -(2 * x) / (x * x + 1) := by
      rw [eq_div_iff hd.ne']; exact h
    rw [e]
    field_simp
    rw [hs]
    ring

/-- The continuous phase `θ(t) = 2 arctan Ξ(t) − π`. -/
noncomputable def phase (t : ℝ) : ℝ := 2 * Real.arctan (xir t) - Real.pi

/-- `Wxi t = exp(i θ(t))`. -/
theorem Wxi_phase (t : ℝ) : Wxi t = Complex.exp ((phase t : ℂ) * I) := cayley_eq_exp _

/-- `θ` is continuous. -/
theorem continuous_phase : Continuous phase :=
  ((Real.continuous_arctan.comp CoherenceSingularity.continuous_xir).const_mul 2).sub
    continuous_const

/-- `θ(t) ∈ (−2π, 0)`: the lift never leaves one turn, so `Wxi` has winding number zero on
every interval. -/
theorem phase_mem (t : ℝ) : phase t ∈ Set.Ioo (-(2 * Real.pi)) 0 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (xir t)
  have h2 := Real.arctan_lt_pi_div_two (xir t)
  constructor <;> simp only [phase] <;> linarith

/-- `θ(t) = −π ↔ Ξ(t) = 0`. -/
theorem phase_eq_neg_pi (t : ℝ) : phase t = -Real.pi ↔ xir t = 0 := by
  simp only [phase]
  constructor
  · intro h
    have : Real.arctan (xir t) = 0 := by linarith
    rwa [Real.arctan_eq_zero_iff] at this
  · intro h; rw [h, Real.arctan_zero]; ring

/-- **Three kernel-checked crossings of `−1`.** `Wxi tᵢ = −1` for some
`14 < t₁ < 15 < t₂ < 22 < t₃ < 26` (from the certified signs of `Ξ` at `14, 15, 22, 26`). -/
theorem Wxi_antipode_count :
    ∃ t₁ t₂ t₃ : ℝ, (14 < t₁ ∧ t₁ < 15) ∧ (15 < t₂ ∧ t₂ < 22) ∧ (22 < t₃ ∧ t₃ < 26) ∧
      Wxi t₁ = uDir ∧ Wxi t₂ = uDir ∧ Wxi t₃ = uDir := by
  obtain ⟨t₁, h₁, w₁, -, -⟩ := weyl_halfwinding_down 14 15 (by norm_num)
    XirSignChange.xir_14_pos XirSignChange.xir_15_neg
  obtain ⟨t₂, h₂, w₂, -, -⟩ := weyl_halfwinding_up 15 22 (by norm_num)
    XirSignChange.xir_15_neg SecondZeroChk22.xir_22_pos
  obtain ⟨t₃, h₃, w₃, -, -⟩ := weyl_halfwinding_down 22 26 (by norm_num)
    SecondZeroChk22.xir_22_pos ThirdZeroChk26.xir_26_neg
  exact ⟨t₁, t₂, t₃, h₁, h₂, h₃, w₁, w₂, w₃⟩

end TDLean.Spectral.WeylWinding
