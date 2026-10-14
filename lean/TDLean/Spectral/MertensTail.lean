/-
  TDLean.Spectral.MertensTail

  ORACLE: spectral-theory/MertensTail.v

  WHAT IS PROVED. The single Rocq result `mertens_tail`: for `M, N ≥ 1`,
      `Σ_{d≤N} Λ(d)/d − Σ_{d≤M} Λ(d)/d ≤ log N − log M + 2·(2 log 2 + 2)`,
  by two applications of Mertens' bound `MertensVonMangoldt.mertens_lam`.

  REPOSITORY IDENTIFICATIONS. `msum N = ∑ d ∈ Icc 1 N, Λ d / d`
  (`MertensVonMangoldt.msum_eq`), `Λ = ArithmeticFunction.vonMangoldt`, `Kup = 2 log 2 + 2`
  (`ChebyshevBound.Kup`). Stated over mathlib's sum in `mertens_tail_vonMangoldt`.
  mathlib's `NumberTheory.Chebyshev` is not used.

  FINDINGS. True as stated, not vacuous. The hypotheses `1 ≤ M`, `1 ≤ N` are unnecessary
  (`mertens_lam'` holds at `0`): `mertens_tail'`. The proof actually gives the sharper
  `msum N − msum M ≤ log N − log M + Kup + 1` using the one-sided lower bound
  `−1 ≤ msum M − log M` (`mertens_tail_sharp`, `M ≥ 1`).
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensVonMangoldt

namespace TDLean.Spectral.MertensTail

open Finset ArithmeticFunction TDLean.Spectral.ChebyshevBound
  TDLean.Spectral.MertensVonMangoldt

/-- The tail bound with no hypothesis on `M`, `N`. -/
theorem mertens_tail' (M N : ℕ) :
    msum N - msum M ≤ Real.log N - Real.log M + 2 * Kup := by
  have hN := abs_le.mp (mertens_lam' N)
  have hM := abs_le.mp (mertens_lam' M)
  linarith [hN.2, hM.1]

/-- ORACLE: spectral-theory/MertensTail.v : mertens_tail.
    `msum N − msum M ≤ log N − log M + 2 Kup` for `M, N ≥ 1`. -/
theorem mertens_tail (M N : ℕ) (_hM : 1 ≤ M) (_hN : 1 ≤ N) :
    msum N - msum M ≤ Real.log N - Real.log M + 2 * Kup :=
  mertens_tail' M N

/-- The tail bound over mathlib's von Mangoldt function. -/
theorem mertens_tail_vonMangoldt (M N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - ∑ d ∈ Icc 1 M, Λ d / (d : ℝ) ≤
      Real.log N - Real.log M + 2 * (2 * Real.log 2 + 2) := by
  have := mertens_tail' M N
  rw [msum_eq, msum_eq] at this
  simpa [Kup] using this

/-- Sharper constant: `Kup + 1` instead of `2 Kup`, from `−1 ≤ msum M − log M`. -/
theorem mertens_tail_sharp (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    msum N - msum M ≤ Real.log N - Real.log M + (Kup + 1) := by
  have h1 := mertens_lam_two_sided N hN
  have h2 := mertens_lam_two_sided M hM
  linarith [h1.2, h2.1]

end TDLean.Spectral.MertensTail
