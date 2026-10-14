/-
  TDLean.Spectral.ErdosSelberg

  ORACLE: spectral-theory/ErdosSelberg.v

  WHAT IS PROVED. The one Rocq theorem, `selberg_Rabs`: with `ψ(N) = Σ_{n≤N} Λ(n)`,
  `R(N) = ψ(N) − N` (`SelbergEndgame.Rem`) and integer division `N/d`, for `N ≥ 1`,
    `|R(N)| log N ≤ Σ_{d≤N} Λ(d) |R(N/d)| + (89 + 3 Kup) N`,   `Kup = 2 log 2 + 2`.
  It is the triangle inequality applied to the unconditional Selberg inequality
  `SelbergPsiForm.selberg_inequality` (`|Rform N| ≤ (89 + 3 Kup) N`), using `Λ ≥ 0` and
  `log N ≥ 0`. Only this entry inequality is proved: the Erdős–Selberg averaging argument
  it is meant to feed is absent here (as in Rocq).

  BEYOND ROCQ.
  * `selberg_Rabs_sharp`: the same with the smaller constant `55 + 4 log 2 + Kup`
    (`SelbergPsiForm.selberg_inequality_sharp`).
  * `selberg_Rabs_PNT`: the statement over the repository's `TDLean.PNT.psi` with real
    division `N/d` (`SelbergRForm.PNT_psi_div`).
  * `selberg_Rabs_of_bound`: the general step — any `|Rform N| ≤ C N` yields the
    self-referential bound with constant `C`.

  REPOSITORY IDENTIFICATIONS. Rocq `Lam` = `ArithmeticFunction.vonMangoldt`, `Rls (seq 1 N)`
  = `∑ d ∈ Icc 1 N` (`SelbergSum.Rls_seq`), `psi` = `TDLean.PNT.psi` on naturals.

  FINDINGS. True as stated, not vacuous. The header's constant `C = 89 + 3 Kup` matches.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergPsiForm
import TDLean.Spectral.MobiusOverD

namespace TDLean.Spectral.ErdosSelberg

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.ChebyshevBound (Kup lpos)
open TDLean.Spectral.SelbergEndgame (Rem)
open TDLean.Spectral.SelbergRForm (Rform)

/-- The general step: from `|Rform N| ≤ C N`,
`|R(N)| log N ≤ Σ_{d≤N} Λ(d) |R(N/d)| + C N`. -/
theorem selberg_Rabs_of_bound (C : ℝ) (N : ℕ) (hN : 1 ≤ N) (hS : |Rform N| ≤ C * N) :
    |Rem N| * Real.log N ≤ ∑ d ∈ Icc 1 N, Λ d * |Rem (N / d)| + C * N := by
  have hlog : 0 ≤ Real.log N := lpos N hN
  have h1 : |Rem N * Real.log N| = |Rem N| * Real.log N := by
    rw [abs_mul, abs_of_nonneg hlog]
  have h2 : |∑ d ∈ Icc 1 N, Λ d * Rem (N / d)| ≤ ∑ d ∈ Icc 1 N, Λ d * |Rem (N / d)| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun d _ => ?_))
    rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  have h3 : Rem N * Real.log N = Rform N - ∑ d ∈ Icc 1 N, Λ d * Rem (N / d) := by
    rw [Rform]; ring
  rw [← h1, h3]
  calc _ ≤ |Rform N| + |∑ d ∈ Icc 1 N, Λ d * Rem (N / d)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- ORACLE: spectral-theory/ErdosSelberg.v : selberg_Rabs.
For `N ≥ 1`: `|R(N)| log N ≤ Σ_{d≤N} Λ(d) |R(⌊N/d⌋)| + (89 + 3 Kup) N`, `R = ψ − id`. -/
theorem selberg_Rabs (N : ℕ) (hN : 1 ≤ N) :
    |Rem N| * Real.log N
      ≤ Rls (List.range' 1 N) (fun d => Λ d * |Rem (N / d)|) + (88 + 3 * Kup + 1) * N := by
  rw [SelbergSum.Rls_seq]
  exact selberg_Rabs_of_bound _ N hN (SelbergPsiForm.selberg_inequality N hN)

/-- Beyond Rocq: the sharper constant `55 + 4 log 2 + Kup`. -/
theorem selberg_Rabs_sharp (N : ℕ) (hN : 1 ≤ N) :
    |Rem N| * Real.log N
      ≤ ∑ d ∈ Icc 1 N, Λ d * |Rem (N / d)| + (54 + 4 * Real.log 2 + Kup + 1) * N :=
  selberg_Rabs_of_bound _ N hN (SelbergPsiForm.selberg_inequality_sharp N hN)

/-- Beyond Rocq: `selberg_Rabs` over `TDLean.PNT.psi` with real division:
`|ψ(N) − N| log N ≤ Σ_{d≤N} Λ(d) |ψ(N/d) − ⌊N/d⌋| + (89 + 3 Kup) N`. -/
theorem selberg_Rabs_PNT (N : ℕ) (hN : 1 ≤ N) :
    |TDLean.PNT.psi N - N| * Real.log N
      ≤ ∑ d ∈ Icc 1 N, Λ d * |TDLean.PNT.psi ((N : ℝ) / d) - ⌊(N : ℝ) / d⌋₊|
        + (88 + 3 * Kup + 1) * N := by
  have h := selberg_Rabs N hN
  rw [SelbergSum.Rls_seq] at h
  have e : ∀ d ∈ Icc 1 N, Λ d * |Rem (N / d)|
      = Λ d * |TDLean.PNT.psi ((N : ℝ) / d) - ⌊(N : ℝ) / d⌋₊| := by
    intro d _
    rw [SelbergRForm.PNT_psi_div, Nat.floor_div_natCast, Nat.floor_natCast, Rem]
  rw [sum_congr rfl e, Rem, psi_eq_PNT_psi] at h
  exact h

end TDLean.Spectral.ErdosSelberg
