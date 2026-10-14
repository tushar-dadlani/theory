/-
  TDLean.Spectral.SmoothingLemma

  ORACLE: spectral-theory/SmoothingLemma.v

  WHAT IS PROVED. The logarithmic average of Selberg's `Λ₂ = Λ·log + Λ∗Λ`:
      `|Σ_{n≤N} Λ₂(n)/n − log² N| ≤ K log N + (K + log 2)(log N + K)`,  `K = 2 log 2 + 2`,
  for `N ≥ 1` (`lam2_over_n_bound`), i.e. `Σ_{n≤N} Λ₂(n)/n = log² N + O(log N)`. Route (the
  Rocq file's): split `Λ₂(n)/n` (`lam2_over_n_split`); reindex the `Λ∗Λ` piece by the hyperbola
  swap, `Σ_{n≤N} (Λ∗Λ)(n)/n = Σ_{d≤N} (Λ(d)/d) msum(⌊N/d⌋)` (`lamlam_over_n`), where
  `msum M = Σ_{m≤M} Λ(m)/m` (`msum_Rls`); use Mertens per term,
  `|msum(⌊N/d⌋) − (log N − log d)| ≤ K + log 2` (`msum_log_diff`). The two copies of
  `Σ Λ(d) log d / d` cancel, so only Mertens' first theorem
  (`MertensVonMangoldt.mertens_lam`) is used. Helper `Rls_scal_r`. All 6 Rocq results ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `Lam = ArithmeticFunction.vonMangoldt`,
  `Lam2 n = (Λ.pmul log + Λ * Λ) n` (`SelbergSymmetry.Lam2_eq_arith`), `Rls (seq 1 N)` is
  `∑ n ∈ Icc 1 N` (`SelbergSum.Rls_seq`), `msum N = ∑ d ∈ Icc 1 N, Λ d / d`
  (`MertensVonMangoldt.msum_eq`). Mathlib form: `lam2_over_n_bound_mathlib`, and the
  `O`-statement `lam2_over_n_isBigO` (with `Asymptotics.IsBigO`).

  IDENTIFICATION. This is the logarithmically weighted ("smoothed") form of Selberg's
  formula: by partial summation Selberg's `Σ_{n≤x} Λ₂(n) = 2x log x + O(x)`
  (`SumLogSq.selberg_symmetry_formula`) implies it, since `∫ 2 log t / t dt = log² x`. The
  converse fails in strength: this estimate follows from Mertens' `Σ Λ(d)/d = log N + O(1)`
  alone (as proved here), and Mertens is a Chebyshev-strength fact, so the smoothed formula
  carries no information beyond Chebyshev and cannot by itself yield the PNT. In the
  Erdős–Selberg/Wright route it is the total-mass estimate for the weights `Λ₂(n)/n` that appear
  in the iterated inequality (`SelbergIterate`); nothing here derives that inequality or the PNT.
  The repository's PNT (`TDLean.PNT.tendsto_psi`) is Newman's analytic route.

  FINDINGS. True and correctly stated; nothing vacuous. Rocq "axiom-clean"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.MobiusOverD
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TDLean.Spectral.SmoothingLemma

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_ext Rls_scal Rls_divisors)
open TDLean.Spectral.VonMangoldtGlobal (divisors Lam Lam_eq_vonMangoldt in_divisors)
open TDLean.Spectral.SelbergSum (hyperbola_swap Rls_seq)
open TDLean.Spectral.SelbergSymmetry (Lam2 Rls_add)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq mertens_lam)
open TDLean.Spectral.ChebyshevBound (Kup)

/-- ORACLE: spectral-theory/SmoothingLemma.v : Rls_scal_r. -/
theorem Rls_scal_r (l : List ℕ) (f : ℕ → ℝ) (c : ℝ) :
    Rls l (fun x => f x * c) = Rls l f * c := by
  simp [Rls, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/SmoothingLemma.v : msum_Rls. -/
theorem msum_Rls (m : ℕ) : msum m = Rls (List.range' 1 m) (fun d => Lam d / d) := by
  rw [msum_eq, Rls_seq]; simp only [Lam_eq_vonMangoldt]

/-! ## the per-term estimate -/

/-- ORACLE: spectral-theory/SmoothingLemma.v : msum_log_diff.
`|msum ⌊N/d⌋ − (log N − log d)| ≤ K + log 2` for `1 ≤ d ≤ N`. -/
theorem msum_log_diff (N d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    |msum (N / d) - (Real.log N - Real.log d)| ≤ Kup + Real.log 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set m := N / d with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).2 hdN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlndiv : Real.log N - Real.log d = Real.log ((N : ℝ) / d) :=
    (Real.log_div hN0.ne' hd0.ne').symm
  rw [hlndiv]
  have hmert := mertens_lam m hm1
  have hupper : (m : ℝ) ≤ (N : ℝ) / d := by
    rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self N d
  have hlower : (N : ℝ) / d < 2 * m := by
    rw [div_lt_iff₀ hd0]
    have h1 := Nat.div_add_mod N d
    have h2 := Nat.mod_lt N (show d > 0 by omega)
    have : N < 2 * m * d := by
      have : d * m ≤ m * d := le_of_eq (mul_comm _ _)
      nlinarith
    exact_mod_cast this
  have hl1 : Real.log m ≤ Real.log ((N : ℝ) / d) := Real.log_le_log hm0 hupper
  have hl2 : Real.log ((N : ℝ) / d) ≤ Real.log m + Real.log 2 := by
    rw [← Real.log_mul hm0.ne' (by norm_num)]
    exact Real.log_le_log (div_pos hN0 hd0) (by linarith)
  calc |msum m - Real.log ((N : ℝ) / d)|
      ≤ |msum m - Real.log m| + |Real.log m - Real.log ((N : ℝ) / d)| := abs_sub_le _ _ _
    _ ≤ Kup + Real.log 2 := by
        rw [abs_of_nonpos (a := Real.log m - _) (by linarith)]; linarith

/-! ## split and reindex -/

/-- ORACLE: spectral-theory/SmoothingLemma.v : lam2_over_n_split. -/
theorem lam2_over_n_split (N : ℕ) :
    Rls (List.range' 1 N) (fun n => Lam2 n / n)
      = Rls (List.range' 1 N) (fun n => Lam n * Real.log n / n)
        + Rls (List.range' 1 N)
            (fun n => (n : ℝ)⁻¹ * Rls (divisors n) (fun d => Lam d * Lam (n / d))) := by
  rw [← Rls_add]
  exact Rls_ext _ _ _ fun n _ => by rw [Lam2]; ring

/-- ORACLE: spectral-theory/SmoothingLemma.v : lamlam_over_n.
`Σ_{n≤N} (Λ∗Λ)(n)/n = Σ_{d≤N} (Λ(d)/d) msum ⌊N/d⌋`. -/
theorem lamlam_over_n (N : ℕ) :
    Rls (List.range' 1 N)
        (fun n => (n : ℝ)⁻¹ * Rls (divisors n) (fun d => Lam d * Lam (n / d)))
      = Rls (List.range' 1 N) (fun d => Lam d / d * msum (N / d)) := by
  have h1 : Rls (List.range' 1 N)
        (fun n => (n : ℝ)⁻¹ * Rls (divisors n) (fun d => Lam d * Lam (n / d)))
      = Rls (List.range' 1 N) (fun n => Rls (divisors n)
          (fun d => Lam d / d * (Lam (n / d) / (n / d : ℕ)))) := by
    refine Rls_ext _ _ _ fun n hn => ?_
    rw [Rls_scal]
    refine Rls_ext _ _ _ fun d hd => ?_
    obtain ⟨⟨hd1, -⟩, k, hk⟩ := (in_divisors n d).1 hd
    have hnd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
    have hk0 : (k : ℝ) ≠ 0 := by
      have : k ≠ 0 := by rintro rfl; rw [List.mem_range'_1] at hn; omega
      exact_mod_cast this
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hn' : (n : ℝ) = d * k := by rw [hk]; push_cast; ring
    rw [hnd, hn']
    field_simp
  rw [h1, hyperbola_swap (fun d m => Lam d / d * (Lam m / m)) N]
  refine Rls_ext _ _ _ fun d _ => ?_
  rw [msum_Rls, Rls_scal]

/-! ## the smoothing bound -/

/-- ORACLE: spectral-theory/SmoothingLemma.v : lam2_over_n_bound.
`|Σ_{n≤N} Λ₂(n)/n − log² N| ≤ K log N + (K + log 2)(log N + K)`, `K = 2 log 2 + 2`. -/
theorem lam2_over_n_bound (N : ℕ) (hN : 1 ≤ N) :
    |Rls (List.range' 1 N) (fun n => Lam2 n / n) - Real.log N * Real.log N|
      ≤ Kup * Real.log N + (Kup + Real.log 2) * (Real.log N + Kup) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hln0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hmertN := mertens_lam N hN
  set errorterm := Rls (List.range' 1 N)
    (fun d => Lam d / d * (msum (N / d) - (Real.log N - Real.log d))) with herr_def
  have heq : Rls (List.range' 1 N) (fun n => Lam2 n / n)
      = Rls (List.range' 1 N) (fun d => Lam d / d * Real.log N) + errorterm := by
    rw [herr_def, lam2_over_n_split, lamlam_over_n, ← Rls_add, ← Rls_add]
    refine Rls_ext _ _ _ fun x hx => ?_
    rw [List.mem_range'_1] at hx
    have : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    field_simp; ring
  have hP : Rls (List.range' 1 N) (fun d => Lam d / d * Real.log N) = Real.log N * msum N := by
    rw [Rls_scal_r, msum_Rls]; ring
  rw [heq, hP]
  have hmsum0 : 0 ≤ msum N := by
    rw [msum_eq]; exact sum_nonneg fun d _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have herr : |errorterm| ≤ (Kup + Real.log 2) * msum N := by
    rw [herr_def]
    refine (MobiusOverD.Rls_abs _ _).trans ?_
    refine (MobiusOverD.Rls_le _ _ (fun d => Lam d / d * (Kup + Real.log 2)) ?_).trans ?_
    · intro d hd
      rw [List.mem_range'_1] at hd
      have hdd : 0 ≤ Lam d / d := by
        rw [Lam_eq_vonMangoldt]; exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_of_nonneg hdd]
      exact mul_le_mul_of_nonneg_left (msum_log_diff N d (by omega) (by omega)) hdd
    · rw [Rls_scal_r, msum_Rls]; ring_nf; exact le_refl _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ Kup := by unfold Kup; linarith
  have hms : msum N ≤ Real.log N + Kup := by
    have := le_abs_self (msum N - Real.log N); linarith
  have hsplit : Real.log N * msum N + errorterm - Real.log N * Real.log N
      = Real.log N * (msum N - Real.log N) + errorterm := by ring
  rw [hsplit]
  calc |Real.log N * (msum N - Real.log N) + errorterm|
      ≤ |Real.log N * (msum N - Real.log N)| + |errorterm| := abs_add_le _ _
    _ ≤ Real.log N * Kup + (Kup + Real.log 2) * (Real.log N + Kup) := by
        rw [abs_mul, abs_of_nonneg hln0]
        gcongr
        exact herr.trans (mul_le_mul_of_nonneg_left hms (by linarith))
    _ = _ := by ring

/-! ## mathlib form -/

/-- `lam2_over_n_bound` over `Finset` sums with mathlib's `Λ`, `Λ₂ = Λ·log + Λ * Λ`. -/
theorem lam2_over_n_bound_mathlib (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N,
        (pmul (Λ : ArithmeticFunction ℝ) log + (Λ : ArithmeticFunction ℝ) * Λ) n / n
      - Real.log N ^ 2|
      ≤ Kup * Real.log N + (Kup + Real.log 2) * (Real.log N + Kup) := by
  have h := lam2_over_n_bound N hN
  rw [Rls_seq] at h
  simp only [TDLean.Spectral.SelbergSymmetry.Lam2_eq_arith] at h
  rw [sq]; exact h

/-- `Σ_{n≤N} Λ₂(n)/n = log² N + O(log N)` as `N → ∞`. -/
theorem lam2_over_n_isBigO :
    (fun N : ℕ => ∑ n ∈ Icc 1 N,
        (pmul (Λ : ArithmeticFunction ℝ) log + (Λ : ArithmeticFunction ℝ) * Λ) n / n
      - Real.log N ^ 2) =O[Filter.atTop] (fun N : ℕ => Real.log N) := by
  refine Asymptotics.IsBigO.of_bound (Kup + (Kup + Real.log 2) * (1 + Kup)) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ Kup := by unfold Kup; linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N)]
  refine (lam2_over_n_bound_mathlib N (by omega)).trans ?_
  have : Real.log N + Kup ≤ (1 + Kup) * Real.log N := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ Kup + Real.log 2)]

end TDLean.Spectral.SmoothingLemma
