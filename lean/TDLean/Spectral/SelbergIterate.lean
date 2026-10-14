/-
  TDLean.Spectral.SelbergIterate

  ORACLE: spectral-theory/SelbergIterate.v

  WHAT IS PROVED. One exact combinatorial identity (`selberg2_reindex`): for every `N` and
  every `f : ℕ → ℝ`,
      `Σ_{d≤N} (Λ(d)/d) Σ_{e≤N/d} (Λ(e)/e) f(⌊N/(de)⌋) = Σ_{n≤N} ((Λ∗Λ)(n)/n) f(⌊N/n⌋)`,
  the hyperbola reindexing `k = de` of the double sum (via `SelbergSum.hyperbola_swap`). Plus
  the list-sum helper `Rls_scal_r`. Both Rocq results ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `Lam` is `ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`), `Rls (seq 1 N)` is `∑ n ∈ Icc 1 N`
  (`SelbergSum.Rls_seq`), `Rls (divisors n) (fun d => Lam d * Lam (n/d))` is the Dirichlet
  convolution `(Λ * Λ) n` in `ArithmeticFunction ℝ` (`lamlam_eq_mul`). The mathlib form is
  `selberg2_reindex_mathlib`. The header's "`(Lam*Lam)(k) = Lam_2(k) − Lam(k) ln k`" is the
  definition of `SelbergSymmetry.Lam2` (`lamlam_eq_Lam2_sub`). With `f = ψ` (the repository's
  `TDLean.PNT.psi`, through `SelbergRForm.PNT_psi_div`) the identity is the reindexing step of
  the iterated ψ-form (`selberg2_reindex_psi`):
      `Σ_{de≤N} Λ(d)Λ(e)/(de) · ψ(N/(de)) = Σ_{n≤N} (Λ∗Λ)(n)/n · ψ(N/n)`.

  HOW FAR TOWARD THE PNT. Not far. The header describes the Erdős–Selberg / Wright route:
  iterate the R-form inequality once, reindex, and get the "log² Selberg inequality (star)" —
  `|R(x)| log² x` bounded by a weighted average of `|R(x/n)|` with weights of total mass
  `≈ log² x`, up to `O(x log x)` — from which the PNT follows by a further averaging argument.
  This file proves only the reindexing identity; it contains no inequality, no (star), no averaging and no PNT. The repository proves the input it would need
  (Selberg's symmetry formula, `SumLogSq.selberg_symmetry_formula`, and the unconditional R-form
  bound `SumLogSq.selberg_R_form_bound : ∃ C, ∀ N ≥ 1, |Rform N| ≤ C N`) and the companion
  weight estimate `Σ_{n≤N} Λ₂(n)/n = log² N + O(log N)` (`SmoothingLemma.lam2_over_n_bound`),
  but neither Rocq nor Lean derives (star) or the PNT from them. The repository's PNT
  (`TDLean.PNT.tendsto_psi : ψ(x)/x → 1`) comes from Newman's analytic route; this file does
  not reach it independently.

  FINDINGS. True and correctly stated; nothing vacuous. The header's sentence "(star) follows
  from selberg_average + Mertens WITHOUT any degree-2 symmetry formula" is a remark about a
  derivation not in the file. Rocq "axiom-clean"; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.SelbergRForm
import TDLean.Spectral.SumLogSq
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.ChebyshevBound

namespace TDLean.Spectral.SelbergIterate

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_ext Rls_scal Rls_divisors)
open TDLean.Spectral.VonMangoldtGlobal (divisors Lam Lam_eq_vonMangoldt in_divisors)
open TDLean.Spectral.SelbergSum (hyperbola_swap Rls_seq)
open TDLean.Spectral.SelbergSymmetry (Lam2)

/-- ORACLE: spectral-theory/SelbergIterate.v : Rls_scal_r. -/
theorem Rls_scal_r (l : List ℕ) (g : ℕ → ℝ) (c : ℝ) :
    Rls l (fun x => g x * c) = Rls l g * c := by
  simp [Rls, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/SelbergIterate.v : selberg2_reindex. -/
theorem selberg2_reindex (N : ℕ) (f : ℕ → ℝ) :
    Rls (List.range' 1 N)
      (fun d => Lam d / d *
        Rls (List.range' 1 (N / d)) (fun e => Lam e / e * f (N / (d * e))))
    = Rls (List.range' 1 N)
      (fun n => Rls (divisors n) (fun d => Lam d * Lam (n / d)) / n * f (N / n)) := by
  have h1 : Rls (List.range' 1 N)
      (fun d => Lam d / d *
        Rls (List.range' 1 (N / d)) (fun e => Lam e / e * f (N / (d * e))))
      = Rls (List.range' 1 N) (fun d => Rls (List.range' 1 (N / d))
          (fun e => Lam d / d * (Lam e / e) * f (N / (d * e)))) := by
    refine Rls_ext _ _ _ fun d _ => ?_
    rw [Rls_scal]
    exact Rls_ext _ _ _ fun e _ => by ring
  rw [h1, ← hyperbola_swap (fun d e => Lam d / d * (Lam e / e) * f (N / (d * e))) N]
  refine Rls_ext _ _ _ fun n hn => ?_
  rw [List.mem_range'_1] at hn
  have hR : Rls (divisors n) (fun d => Lam d * Lam (n / d)) / n * f (N / n)
      = Rls (divisors n) (fun d => Lam d * Lam (n / d) * ((n : ℝ)⁻¹ * f (N / n))) := by
    rw [Rls_scal_r]; ring
  rw [hR]
  refine Rls_ext _ _ _ fun d hd => ?_
  obtain ⟨⟨hd1, -⟩, k, hk⟩ := (in_divisors n d).1 hd
  have hnd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
  have hprod : d * (n / d) = n := by rw [hnd, hk]
  have hk0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; omega
    exact_mod_cast this
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hn : (n : ℝ) = d * k := by rw [hk]; push_cast; ring
  rw [hprod, hnd, hn]
  field_simp

/-! ## mathlib form -/

/-- `Σ_{d∣n} Λ(d)Λ(n/d)` is the Dirichlet square `(Λ * Λ) n`. -/
theorem lamlam_eq_mul (n : ℕ) :
    Rls (divisors n) (fun d => Lam d * Lam (n / d))
      = ((Λ : ArithmeticFunction ℝ) * Λ) n := by
  rw [Rls_divisors, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Λ a * Λ b)]
  simp only [Lam_eq_vonMangoldt]

/-- The header's `(Λ∗Λ)(k) = Λ₂(k) − Λ(k) log k` (the definition of `Lam2`). -/
theorem lamlam_eq_Lam2_sub (n : ℕ) :
    ((Λ : ArithmeticFunction ℝ) * Λ) n = Lam2 n - Λ n * Real.log n := by
  rw [← lamlam_eq_mul, Lam2, Lam_eq_vonMangoldt]; ring

/-- `selberg2_reindex` over `Finset` sums with mathlib's `Λ` and `Λ * Λ`. -/
theorem selberg2_reindex_mathlib (N : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Icc 1 N, Λ d / d * ∑ e ∈ Icc 1 (N / d), Λ e / e * f (N / (d * e))
      = ∑ n ∈ Icc 1 N, ((Λ : ArithmeticFunction ℝ) * Λ) n / n * f (N / n) := by
  have h := selberg2_reindex N f
  simp only [Rls_seq, lamlam_eq_mul] at h
  simp only [Lam_eq_vonMangoldt] at h
  exact h

/-- The reindexing with `f = ψ`, the repository's `TDLean.PNT.psi` at the real points
`N/(de)`, `N/n`: the step that turns the once-iterated ψ-form into a single sum. -/
theorem selberg2_reindex_psi (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d / d *
        ∑ e ∈ Icc 1 (N / d), Λ e / e * TDLean.PNT.psi ((N : ℝ) / (d * e : ℕ))
      = ∑ n ∈ Icc 1 N,
          ((Λ : ArithmeticFunction ℝ) * Λ) n / n * TDLean.PNT.psi ((N : ℝ) / n) := by
  simp only [SelbergRForm.PNT_psi_div]
  exact selberg2_reindex_mathlib N (fun m => Chebyshev.psi m)

end TDLean.Spectral.SelbergIterate
