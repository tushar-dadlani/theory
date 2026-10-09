/-
  TDLean.Float.Strassen -- the rounding-error bound for one level of Strassen.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  Strassen's scheme (`Inference.Bilinear.strassen`, over ℝ) has growth factor 12 at the
  diagonal output entries and 4 off the diagonal (`strassen_growth_le`) -- the 12 that
  `scripts/matmul/fp_sim.py` reports. So, with pre-additions in `Rin` and products/sums in
  `Racc` (`strassen_err`):

      |Ĉ_ab − C_ab| ≤ ((1+θ(u_acc,8))·(1+θ(u_in,5))²·(1+u_acc) − 1) · 12 · max|A| · max|B|,

  against the classical bound θ(u_acc, 3) · Σ_j |A_aj||B_jb| (`classical_err`). To first
  order the Strassen bound is ≈ 12·(10·u_in + 9·u_acc)·max|A|·max|B|: with bf16 pre-additions
  (u_in = 2⁻⁸) it is dominated by the input precision, while the classical bound only sees
  the fp32 accumulator (u_acc = 2⁻²⁴). Upper bounds only.
-/
import TDLean.Float.MatMul
import TDLean.Inference.Bilinear

namespace TDLean.Float

open Finset TDLean.Omega

/-- Strassen's scheme with real coefficients. -/
noncomputable def strassenR : Alg ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 7) :=
  (⟨Inference.Bilinear.strassen.U, Inference.Bilinear.strassen.V,
    Inference.Bilinear.strassen.W⟩ : Alg ℤ (Fin 2) (Fin 2) (Fin 2) (Fin 7)).map
    (Int.castRingHom ℝ)

theorem strassenR_valid : strassenR.Valid :=
  Alg.Valid.map (show (⟨Inference.Bilinear.strassen.U, Inference.Bilinear.strassen.V,
    Inference.Bilinear.strassen.W⟩ : Alg ℤ (Fin 2) (Fin 2) (Fin 2) (Fin 7)).Valid from
    Inference.Bilinear.strassen_brent) _

/-- Strassen's growth factor: 12 on the diagonal, 4 off it. -/
theorem strassen_growth_le (a b : Fin 2) : growth strassenR a b ≤ 12 := by
  fin_cases a <;> fin_cases b <;>
    simp [growth, strassenR, Alg.map, Inference.Bilinear.strassen, Fin.sum_univ_succ,
      Fintype.sum_prod_type] <;> norm_num

/-- **One level of Strassen in floating point.** -/
theorem strassen_err (Rin Racc : RoundModel) (X Y : Fin 2 → Fin 2 → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hX : ∀ i j, |X i j| ≤ α) (hY : ∀ j l, |Y j l| ≤ β)
    (a b : Fin 2) :
    |fastEval Rin Racc strassenR X Y a b - ∑ j, X a j * Y j b| ≤
      ((1 + theta Racc.u 8) * ((1 + theta Rin.u 5) * (1 + theta Rin.u 5) * (1 + Racc.u)) - 1) *
        (12 * α * β) := by
  have h := fast_err Rin Racc strassenR_valid X Y hα hβ hX hY a b
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have := strassen_growth_le a b
    have : 0 ≤ α * β := mul_nonneg hα hβ
    nlinarith
  · have h1 := theta_nonneg Racc.u_nonneg 8
    have h2 := theta_nonneg Rin.u_nonneg 5
    have h3 := Racc.u_nonneg
    have : 1 ≤ (1 + theta Rin.u 5) * (1 + theta Rin.u 5) := by nlinarith
    have : 1 ≤ (1 + theta Rin.u 5) * (1 + theta Rin.u 5) * (1 + Racc.u) := by nlinarith
    nlinarith

end TDLean.Float
