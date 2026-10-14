/-
  TDLean.Spectral.CZetaRegular2

  ORACLE: spectral-theory/CZetaRegular2.v

  What the Rocq file proves. For `ell n = 1/(n+1) − ln((n+2)/(n+1))`:
  `ln x ≤ x − 1` (`ln_le_x1`), `0 < n+1` (`Snpos`), `0 ≤ ell n ≤ 1/(n+1) − 1/(n+2)`
  (`ell_nonneg`, `ell_upper`), the telescoping sum `Σ_{n≤N} (1/(n+1) − 1/(n+2)) =
  1 − 1/(N+2)` (`tele_sum`), and that the partial sums of `ell` converge (`ell_cv`, a `sig`),
  whose limit is named `ellsum`.

  Transcription. Coq `ln` is `Real.log` on positive arguments (`CoqReals.ln_of_pos`); every
  `ln` here is applied to a positive number, so the transcription is exact. `sum_f_R0 f N`
  is `∑ i ∈ range (N + 1), f i` (`CoqReals.sum_f_R0_eq`), `Un_cv` is `Tendsto`.

  mathlib identification (new edge). `Σ_{n<N} ell n = harmonic N − log (N + 1)`, which is
  mathlib's `Real.eulerMascheroniSeq N` (`sum_ell_eq_eulerMascheroniSeq`). Hence the Coq
  constant `ellsum` IS the Euler–Mascheroni constant: `ellsum_eq_eulerMascheroniConstant`,
  and `HasSum ell γ` (`hasSum_ell`). The Coq header only says "~ Euler–Mascheroni"; it is
  equality. Bounds `1/2 < ellsum < 2/3` follow from mathlib.

  Findings. All statements correct as stated. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CoqReals
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace TDLean.Spectral.CZetaRegular2

open Filter Topology Finset Real

/-- ORACLE: spectral-theory/CZetaRegular2.v : ln_le_x1.
    `log x ≤ x − 1` for `x > 0` (mathlib `Real.log_le_sub_one_of_pos`). -/
theorem ln_le_x1 (x : ℝ) (hx : 0 < x) : log x ≤ x - 1 := log_le_sub_one_of_pos hx

/-- ORACLE: spectral-theory/CZetaRegular2.v : Snpos. -/
theorem Snpos (n : ℕ) : (0 : ℝ) < (n + 1 : ℕ) := by positivity

/-- Coq `ell n = 1/(n+1) − ln((n+2)/(n+1))`. -/
noncomputable def ell (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ - log (((n : ℝ) + 2) / ((n : ℝ) + 1))

/-- Bridge: the Coq `ln` in `ell` is `Real.log` (its argument is positive). -/
theorem ell_coq (n : ℕ) :
    ell n = ((n : ℝ) + 1)⁻¹ - CoqReals.ln (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  rw [ell, CoqReals.ln_of_pos (by positivity)]

/-- ORACLE: spectral-theory/CZetaRegular2.v : ell_nonneg. -/
theorem ell_nonneg (n : ℕ) : 0 ≤ ell n := by
  have ha : (0 : ℝ) < n + 1 := by positivity
  have h := ln_le_x1 (((n : ℝ) + 2) / ((n : ℝ) + 1)) (by positivity)
  have : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = ((n : ℝ) + 1)⁻¹ := by field_simp; ring
  rw [ell]; linarith

/-- ORACLE: spectral-theory/CZetaRegular2.v : ell_upper. -/
theorem ell_upper (n : ℕ) : ell n ≤ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
  have ha : (0 : ℝ) < n + 1 := by positivity
  have hb : (0 : ℝ) < n + 2 := by positivity
  have h := ln_le_x1 (((n : ℝ) + 1) / ((n : ℝ) + 2)) (by positivity)
  have hinv : log (((n : ℝ) + 2) / ((n : ℝ) + 1)) = - log (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    rw [← log_inv, inv_div]
  have : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -((n : ℝ) + 2)⁻¹ := by field_simp; ring
  rw [ell, hinv]; linarith

/-- ORACLE: spectral-theory/CZetaRegular2.v : tele_sum.
    `Σ_{n≤N} (1/(n+1) − 1/(n+2)) = 1 − 1/(N+2)` (mathlib `Finset.sum_range_sub'`). -/
theorem tele_sum (N : ℕ) :
    ∑ n ∈ range (N + 1), (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) = 1 - ((N : ℝ) + 2)⁻¹ := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Telescoping: `Σ_{n<N} ell n = harmonic N − log (N+1)`, mathlib's
    `Real.eulerMascheroniSeq N`. -/
theorem sum_ell_eq_eulerMascheroniSeq (N : ℕ) :
    ∑ n ∈ range N, ell n = eulerMascheroniSeq N := by
  induction N with
  | zero => simp [eulerMascheroniSeq]
  | succ N ih =>
    rw [sum_range_succ, ih, eulerMascheroniSeq, eulerMascheroniSeq, ell, harmonic_succ,
      log_div (by positivity) (by positivity)]
    push_cast
    rw [show ((N : ℝ) + 1 + 1) = N + 2 by ring]; ring

/-- `HasSum ell γ`: the series of `ell` sums (unconditionally) to Euler's constant. -/
theorem hasSum_ell : HasSum ell eulerMascheroniConstant := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ell_nonneg _).2 ?_
  simpa only [sum_ell_eq_eulerMascheroniSeq] using tendsto_eulerMascheroniSeq

/-- ORACLE: spectral-theory/CZetaRegular2.v : ell_cv.
    The partial sums of `ell` converge (Coq: a `sig`; here `∃`, witnessed by `γ`). -/
theorem ell_cv : ∃ L, Tendsto (fun N => ∑ n ∈ range N, ell n) atTop (𝓝 L) :=
  ⟨_, hasSum_ell.tendsto_sum_nat⟩

/-- ORACLE: spectral-theory/CZetaRegular2.v : ellsum.
    The limit of the partial sums of `ell`. -/
noncomputable def ellsum : ℝ := ∑' n, ell n

/-- ORACLE: spectral-theory/CZetaRegular2.v : ellsum_cv. -/
theorem ellsum_cv : Tendsto (fun N => ∑ n ∈ range N, ell n) atTop (𝓝 ellsum) := by
  rw [ellsum, hasSum_ell.tsum_eq]; exact hasSum_ell.tendsto_sum_nat

/-- The Coq `ellsum_cv` verbatim: `Un_cv (sum_f_R0 ell) ellsum`. -/
theorem ellsum_cv_coq : CoqReals.Un_cv (CoqReals.sum_f_R0 ell) ellsum := by
  rw [CoqReals.Un_cv_iff, show CoqReals.sum_f_R0 ell = fun N => ∑ n ∈ range (N + 1), ell n
    from funext (CoqReals.sum_f_R0_eq ell)]
  exact (tendsto_add_atTop_iff_nat (f := fun N => ∑ n ∈ range N, ell n) 1).2 ellsum_cv

/-- The Coq constant `ellsum` is the Euler–Mascheroni constant. -/
theorem ellsum_eq_eulerMascheroniConstant : ellsum = eulerMascheroniConstant :=
  hasSum_ell.tsum_eq

theorem ellsum_bounds : 1 / 2 < ellsum ∧ ellsum < 2 / 3 := by
  rw [ellsum_eq_eulerMascheroniConstant]
  exact ⟨one_half_lt_eulerMascheroniConstant, eulerMascheroniConstant_lt_two_thirds⟩

end TDLean.Spectral.CZetaRegular2
