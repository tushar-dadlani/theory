/-
  TDLean.Spectral.Slog2Swap

  ORACLE: spectral-theory/Slog2Swap.v

  WHAT IS PROVED. One exact identity, the `log²` analogue of Chebyshev's
  `log N! = Σ_{d≤N} Λ(d) ⌊N/d⌋` (`Chebyshev.order_swap_identity`):
  * `Slog2_swap`: `Σ_{m≤N} log² m = Σ_{d≤N} Lam2(d) ⌊N/d⌋`, every `N`, where
    `Lam2 d = Λ(d) log d + Σ_{e∣d} Λ(e)Λ(d/e)`.
  Proof: `Σ_{d∣n} Lam2 d = log² n` (`SelbergSymmetry.logsq_dsum`) summed over `n ≤ N`, then
  the hyperbola swap (`SelbergSum.hyperbola_swap`). The single Rocq result is ported.

  MATHLIB IDENTIFICATIONS. `Slog2_swap_sum` is the Finset form; it is the summatory form of
  `(Λ·log + Λ * Λ) * ζ = log·log` (`SelbergSymmetry.logsq_dsum_arith`), i.e. of `f * ζ = g`
  giving `Σ_{n≤N} g n = Σ_{d≤N} f d ⌊N/d⌋`.

  FINDINGS. True as stated, no hypothesis needed (at `N = 0` both sides are `0`). No
  asymptotics: the header's "log² Selberg inequality (star)" is not in this file. Rocq
  "Axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergSum

namespace TDLean.Spectral.Slog2Swap

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_ext)
open TDLean.Spectral.SelbergSymmetry (Lam2 logsq_dsum')
open TDLean.Spectral.SelbergSum (Slog2 Slog2_eq Rls_seq)

/-- Finset form: `Σ_{m≤N} log² m = Σ_{d≤N} Lam2 d · ⌊N/d⌋`. -/
theorem Slog2_swap_sum (N : ℕ) :
    ∑ m ∈ Icc 1 N, Real.log m ^ 2 = ∑ d ∈ Icc 1 N, Lam2 d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Icc 1 N,
      Real.log n ^ 2 = ∑ d ∈ n.divisors, (fun d (_ : ℕ) => Lam2 d) d (n / d) :=
    fun n _ => (logsq_dsum' n).symm
  rw [sum_congr rfl h1, SelbergSymmetry.sum_Icc_divisors (fun d (_ : ℕ) => Lam2 d) N]
  refine sum_congr rfl fun d _ => ?_
  simp [mul_comm]

/-- ORACLE: spectral-theory/Slog2Swap.v : Slog2_swap.
    `Slog2 N = Σ_{d≤N} Lam2(d) ⌊N/d⌋`. -/
theorem Slog2_swap (N : ℕ) :
    Slog2 N = Rls (List.range' 1 N) (fun d => Lam2 d * ((N / d : ℕ) : ℝ)) := by
  rw [Slog2_eq, Rls_seq, Slog2_swap_sum]

end TDLean.Spectral.Slog2Swap
