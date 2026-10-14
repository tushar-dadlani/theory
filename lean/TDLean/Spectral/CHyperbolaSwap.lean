/-
  TDLean.Spectral.CHyperbolaSwap

  ORACLE: spectral-theory/CHyperbolaSwap.v

  WHAT IS PROVED. All three Rocq results. `Re_Cls_double`, `Im_Cls_double`: `Re`/`Im` pass
  through a nested `Cls` into a nested `Rls`; `Chyperbola_swap`: for every `F : ℕ → ℕ → ℂ`,
  `Σ_{n≤N} Σ_{d∣n} F(d, n/d) = Σ_{d≤N} Σ_{m≤N/d} F(d, m)` (Rocq lists `seq 1 N`, `divisors n`),
  obtained, as in Rocq, from the real `SelbergSum.hyperbola_swap` on real and imaginary parts.

  MATHLIB IDENTIFICATIONS. `Chyperbola_swap_finset` is the same identity over `Finset.Icc` and
  `Nat.divisors` (`CListSum.Cls_eq_finset_sum`, `VonMangoldtGlobal.divisors_toFinset`);
  `Chyperbola_swap_dirichlet` is its convolution instance
  `∑_{n ∈ [1,N]} (f * g) n = ∑_{d ∈ [1,N]} f d ∑_{m ∈ [1,N/d]} g m` for
  `f g : ArithmeticFunction ℂ`, which is `CHyperIter.Chyper_iter_dirichlet` (wave 2).

  FINDINGS. True as stated, none vacuous. Duplicates `CHyperIter.Chyper_iter_gen` (which uses
  an `if n % d = 0` filter in place of the divisor list). Axioms: the standard three.
-/
import TDLean.Spectral.CHyperIter
import TDLean.Spectral.CListSum
import TDLean.Spectral.SelbergSum

namespace TDLean.Spectral.CHyperbolaSwap

open Finset
open TDLean.Spectral.CListSum (Cls Re_Cls Im_Cls Cls_eq_finset_sum)
open TDLean.Spectral.RealMobius (Rls Rls_ext)
open TDLean.Spectral.VonMangoldtGlobal (divisors divisors_nodup divisors_toFinset)

/-- ORACLE: spectral-theory/CHyperbolaSwap.v : Re_Cls_double. -/
theorem Re_Cls_double (N : ℕ) (h : ℕ → List ℕ) (G : ℕ → ℕ → ℂ) :
    (Cls (List.range' 1 N) (fun n => Cls (h n) (fun d => G n d))).re
      = Rls (List.range' 1 N) (fun n => Rls (h n) (fun d => (G n d).re)) := by
  rw [Re_Cls]; exact Rls_ext _ _ _ fun n _ => Re_Cls _ _

/-- ORACLE: spectral-theory/CHyperbolaSwap.v : Im_Cls_double. -/
theorem Im_Cls_double (N : ℕ) (h : ℕ → List ℕ) (G : ℕ → ℕ → ℂ) :
    (Cls (List.range' 1 N) (fun n => Cls (h n) (fun d => G n d))).im
      = Rls (List.range' 1 N) (fun n => Rls (h n) (fun d => (G n d).im)) := by
  rw [Im_Cls]; exact Rls_ext _ _ _ fun n _ => Im_Cls _ _

/-- ORACLE: spectral-theory/CHyperbolaSwap.v : Chyperbola_swap.
`Σ_{n≤N} Σ_{d∣n} F(d, n/d) = Σ_{d≤N} Σ_{m≤N/d} F(d, m)` over `ℂ`. -/
theorem Chyperbola_swap (F : ℕ → ℕ → ℂ) (N : ℕ) :
    Cls (List.range' 1 N) (fun n => Cls (divisors n) (fun d => F d (n / d)))
      = Cls (List.range' 1 N) (fun d => Cls (List.range' 1 (N / d)) (fun m => F d m)) := by
  apply Complex.ext
  · rw [Re_Cls_double N divisors (fun n d => F d (n / d)),
      Re_Cls_double N (fun d => List.range' 1 (N / d)) (fun d m => F d m)]
    exact SelbergSum.hyperbola_swap (fun d m => (F d m).re) N
  · rw [Im_Cls_double N divisors (fun n d => F d (n / d)),
      Im_Cls_double N (fun d => List.range' 1 (N / d)) (fun d m => F d m)]
    exact SelbergSum.hyperbola_swap (fun d m => (F d m).im) N

private theorem Cls_range' (f : ℕ → ℂ) (N : ℕ) :
    Cls (List.range' 1 N) f = ∑ n ∈ Icc 1 N, f n := by
  rw [Cls_eq_finset_sum _ List.nodup_range']
  congr 1; ext x; simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]; omega

private theorem Cls_divisors (f : ℕ → ℂ) (n : ℕ) :
    Cls (divisors n) f = ∑ d ∈ n.divisors, f d := by
  rw [Cls_eq_finset_sum _ (divisors_nodup n), divisors_toFinset]

/-- `Chyperbola_swap` over `Finset.Icc` and `Nat.divisors`. -/
theorem Chyperbola_swap_finset (F : ℕ → ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d (n / d)
      = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m := by
  have h := Chyperbola_swap F N
  simp only [Cls_range', Cls_divisors] at h
  exact h

/-- The Dirichlet-convolution instance: the summatory function of `f * g` as a hyperbola sum
(= `CHyperIter.Chyper_iter_dirichlet`). -/
theorem Chyperbola_swap_dirichlet (f g : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (f * g) n = ∑ d ∈ Icc 1 N, f d * ∑ m ∈ Icc 1 (N / d), g m :=
  CHyperIter.Chyper_iter_dirichlet f g N

end TDLean.Spectral.CHyperbolaSwap
