/-
  TDLean.Spectral.SelbergAverage

  ORACLE: spectral-theory/SelbergAverage.v

  WHAT IS PROVED. All three Rocq results and the definition `Vrem`. With `R(n) = ψ(n) − n`
  (`SelbergEndgame.Rem`) and `Vrem n = |R(n)|/n`:
  * `Vrem_nonneg`; `Vrem_bound`: `Vrem N ≤ Kup − 1` for `N ≥ 1`;
  * **`selberg_average`** (averaged Selberg inequality): for `N ≥ 1`,
    `Vrem N · log N ≤ Σ_{d≤N} (Λ(d)/d) Vrem ⌊N/d⌋ + (88 + 3 Kup + 1)`,
    from `ErdosSelberg.selberg_Rabs` divided by `N` and `d ⌊N/d⌋ ≤ N`.
  Rocq's `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`) and
  `Rls (seq 1 N)` is `Rls (List.range' 1 N)` `= Σ_{d ∈ Icc 1 N}` (`SelbergSum.Rls_seq`).

  BEYOND ROCQ.
  * `selberg_average_of`: any constant `C` in the `selberg_Rabs` form gives the averaged
    form with `C`; `selberg_average_sharp` with `54 + 4 log 2 + Kup + 1`;
    `selberg_average_sum`: the statement over `Σ_{d ∈ Icc 1 N}`.
  * `Vrem_eq_abs_Vsig`: `Vrem = |Vsig|`; `Vrem_eq_PNT`: `Vrem n = |ψ(n) − n|/n` for
    `TDLean.PNT.psi`; `Vrem_zero`, `Vrem_bound_all` (the bound holds for `N = 0` too).
  * `Vrem_tendsto_zero`: `Vrem N → 0`, from the repository's prime number theorem
    (`SelbergEndgame.Rem_div_tendsto_zero`, Newman's route), not from this inequality.

  FINDINGS. True as stated, none vacuous. The inequality is an `O(1)` self-referential bound;
  by itself it does not force `Vrem → 0` (that is the Erdős–Selberg bootstrap, not here).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ErdosSelberg
import TDLean.Spectral.SelbergAverageSigned

namespace TDLean.Spectral.SelbergAverage

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergEndgame (Rem Rem_bound Rem_eq_PNT)
open TDLean.Spectral.SelbergAverageSigned (Vsig Kup_sub_one_nonneg)

/-- ORACLE (definition): spectral-theory/SelbergAverage.v : Vrem. `|R(N)|/N`. -/
noncomputable def Vrem (N : ℕ) : ℝ := |Rem N| / N

/-- ORACLE: spectral-theory/SelbergAverage.v : Vrem_nonneg. -/
theorem Vrem_nonneg (N : ℕ) : 0 ≤ Vrem N :=
  div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)

/-- ORACLE: spectral-theory/SelbergAverage.v : Vrem_bound. `Vrem N ≤ Kup − 1` for `N ≥ 1`. -/
theorem Vrem_bound (N : ℕ) (hN : 1 ≤ N) : Vrem N ≤ Kup - 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Vrem, div_le_iff₀ hN0]
  exact Rem_bound N

theorem Vrem_zero : Vrem 0 = 0 := by simp [Vrem]

/-- `Vrem_bound` without `N ≥ 1`. -/
theorem Vrem_bound_all (N : ℕ) : Vrem N ≤ Kup - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Vrem_zero]; exact Kup_sub_one_nonneg
  · exact Vrem_bound N hN

/-- One term: `Λ(d) |R(⌊N/d⌋)| / N ≤ (Λ(d)/d) Vrem ⌊N/d⌋` for `1 ≤ d ≤ N`. -/
theorem term_le (N d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    Λ d * |Rem (N / d)| / N ≤ Λ d / d * Vrem (N / d) := by
  have hm1 : 1 ≤ N / d := (Nat.one_le_div_iff (by omega)).2 hdN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm0 : (0 : ℝ) < (N / d : ℕ) := by exact_mod_cast hm1
  have hprod : (d : ℝ) * (N / d : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N d
  have hA : 0 ≤ Λ d * |Rem (N / d)| := mul_nonneg vonMangoldt_nonneg (abs_nonneg _)
  have e : Λ d / d * Vrem (N / d) = Λ d * |Rem (N / d)| / ((d : ℝ) * (N / d : ℕ)) := by
    rw [Vrem]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_left hA (mul_pos hd0 hm0) hprod

/-- The averaged inequality from any constant `C` in the `selberg_Rabs` form (beyond Rocq). -/
theorem selberg_average_of (C : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hS : |Rem N| * Real.log N ≤ ∑ d ∈ Icc 1 N, Λ d * |Rem (N / d)| + C * N) :
    Vrem N * Real.log N ≤ ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d) + C := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : Vrem N * Real.log N = |Rem N| * Real.log N / N := by rw [Vrem]; ring
  rw [e1, div_le_iff₀ hN0]
  have hsum : (∑ d ∈ Icc 1 N, Λ d * |Rem (N / d)|) / N ≤ ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d) := by
    rw [sum_div]
    exact sum_le_sum fun d hd => by
      simp only [mem_Icc] at hd; exact term_le N d hd.1 hd.2
  have := (div_le_iff₀ hN0).1 hsum
  nlinarith

/-- `selberg_average` over `Σ_{d ∈ Icc 1 N}`. -/
theorem selberg_average_sum (N : ℕ) (hN : 1 ≤ N) :
    Vrem N * Real.log N ≤ ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d) + (88 + 3 * Kup + 1) := by
  refine selberg_average_of _ N hN ?_
  have h := ErdosSelberg.selberg_Rabs N hN
  rwa [SelbergSum.Rls_seq] at h

/-- ORACLE: spectral-theory/SelbergAverage.v : selberg_average.
**Averaged Selberg inequality**: for `N ≥ 1`,
`Vrem N · log N ≤ Σ_{d≤N} (Λ(d)/d) Vrem ⌊N/d⌋ + (88 + 3 Kup + 1)`. -/
theorem selberg_average (N : ℕ) (hN : 1 ≤ N) :
    Vrem N * Real.log N
      ≤ Rls (List.range' 1 N) (fun d => Λ d / d * Vrem (N / d)) + (88 + 3 * Kup + 1) := by
  rw [SelbergSum.Rls_seq]; exact selberg_average_sum N hN

/-- With the sharper constant `54 + 4 log 2 + Kup + 1` (beyond Rocq). -/
theorem selberg_average_sharp (N : ℕ) (hN : 1 ≤ N) :
    Vrem N * Real.log N
      ≤ ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d) + (54 + 4 * Real.log 2 + Kup + 1) :=
  selberg_average_of _ N hN (ErdosSelberg.selberg_Rabs_sharp N hN)

/-- `Vrem = |Vsig|`. -/
theorem Vrem_eq_abs_Vsig (N : ℕ) : Vrem N = |Vsig N| := by
  rw [Vrem, Vsig, abs_div, Nat.abs_cast]

/-- `Vrem n = |ψ(n) − n|/n` for the repository's `TDLean.PNT.psi`. -/
theorem Vrem_eq_PNT (n : ℕ) : Vrem n = |TDLean.PNT.psi n - n| / n := by
  rw [Vrem, Rem_eq_PNT]

/-- `Vrem N → 0` (the prime number theorem, `SelbergEndgame.Rem_div_tendsto_zero`). -/
theorem Vrem_tendsto_zero : Tendsto Vrem atTop (𝓝 0) := by
  have h := SelbergEndgame.Rem_div_tendsto_zero.abs
  rw [abs_zero] at h
  refine h.congr fun N => ?_
  rw [Vrem, abs_div, Nat.abs_cast]

end TDLean.Spectral.SelbergAverage
