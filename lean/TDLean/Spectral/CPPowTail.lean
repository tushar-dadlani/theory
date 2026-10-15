/-
  TDLean.Spectral.CPPowTail

  ORACLE: spectral-theory/CPPowTail.v

  WHAT IS PROVED. With `bpp n = Λ(n) − [n prime] log n` (`Λ` on prime powers `p^k`, `k ≥ 2`),
  `Σ_{n ≤ M+1} bpp(n) n^{−σ} ≤ Kpp = 2 + Tpp` for every `σ ≥ 1` (`ppow_tail_bound`), where
  `Tpp = Σ_n log n · n^{−3/2}`. Route as in Rocq: `Σ_{n ≤ N} bpp n = ψ(N) − θ(N) ≤ √N log N`
  (`bpp_psum`, `PsiThetaTail.psi_minus_theta_bound`), Abel summation against `1/n`
  (`AbelSummation.abel_summation`), `log x ≤ 2√x` and the per-term majorant
  `√x log x (1/x − 1/(x+1)) ≤ log x · x^{−3/2}` (`step_bound`). All 15 Rocq results and the
  definitions `bpp`, `s32`, `Tpp`, `Kpp` are ported.

  TRANSCRIPTION. Rocq's `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`;
  `bpp_eq_coq`); `tterm`, `theta`, `psi`, `Rsum` are `ChebyshevPrime.tterm`/`theta`,
  `Chebyshev.psi`, `ChebyshevBound.Rsum`; `sum_f_R0 f M` is `Σ_{k ∈ range (M+1)}`; `INR (S k)`
  is `((k + 1 : ℕ) : ℝ)`; `Rpower x y` (`x ≥ 1`) is `x ^ y`. `Tpp` is the limit chosen from
  `CVonMangoldtSeries.blam_sum_cv`; it is `Σ' n, blam s32 n` (`Tpp_eq_tsum`). Rocq's `Hs32`
  (a `Lemma` used as a proof term) is a theorem here.

  MATHLIB IDENTIFICATION. `bpp n = if n.Prime then 0 else Λ n` (`bpp_eq_ite`), and
  `0 < bpp n ↔ IsPrimePow n ∧ ¬ n.Prime` (`bpp_pos_iff`): the header's "prime powers with
  exponent ≥ 2".

  BEYOND ROCQ. For `σ ≥ 1` the full series converges, with the same bound:
  `Summable (fun k ↦ bpp (k+1) (k+1)^{−σ})` and `Σ' ≤ Kpp` (`ppow_tail_tsum_le`).

  FINDINGS. All true as stated, none vacuous. `Rsum_minus` and `sum_f_R0_opp` are
  `Finset.sum_sub_distrib` / `Finset.sum_neg_distrib`; `blam_nonneg` holds for every `s`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.Ell2Primes
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.PsiThetaTail
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CZetaTerm2
import TDLean.Spectral.CVonMangoldtSeries
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Spectral.AbelSummation
import TDLean.Spectral.RealMobius
import TDLean.Spectral.CLWeightAnti

namespace TDLean.Spectral.CPPowTail

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.ChebyshevBound (Rsum psi_Rsum)
open TDLean.Spectral.ChebyshevPrime (tterm theta tterm_nonneg)
open TDLean.Spectral.CVonMangoldtSeries (blam blam_sum_cv summable_blam)
open TDLean.Spectral.AbelSummation (sumR abel_summation)

/-! ## Part A: `bpp` and its partial sums -/

/-- ORACLE (definition): spectral-theory/CPPowTail.v : bpp. `Λ(n) − [n prime] log n`. -/
noncomputable def bpp (n : ℕ) : ℝ := Λ n - tterm n

/-- The literal Rocq `bpp` (with Rocq's `Lam`). -/
theorem bpp_eq_coq (n : ℕ) : VonMangoldtGlobal.Lam n - tterm n = bpp n := by
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt, bpp]

theorem tterm_eq_ite (n : ℕ) : tterm n = if n.Prime then Real.log n else 0 := by
  simp [tterm, PrimePowerReindex.primeb]

/-- `bpp` is `Λ` off the primes. -/
theorem bpp_eq_ite (n : ℕ) : bpp n = if n.Prime then 0 else Λ n := by
  rw [bpp, tterm_eq_ite]
  split_ifs with h
  · rw [vonMangoldt_apply_prime h, sub_self]
  · rw [sub_zero]

/-- `bpp n > 0` exactly on prime powers that are not primes. -/
theorem bpp_pos_iff (n : ℕ) : 0 < bpp n ↔ IsPrimePow n ∧ ¬ n.Prime := by
  rw [bpp_eq_ite]
  split_ifs with h
  · simp [h]
  · simp [h, vonMangoldt_pos_iff]

/-- ORACLE: spectral-theory/CPPowTail.v : Rsum_minus. -/
theorem Rsum_minus (f g : ℕ → ℝ) (a n : ℕ) :
    Rsum (fun x => f x - g x) a n = Rsum f a n - Rsum g a n := by
  simp only [Rsum, sum_sub_distrib]

/-- ORACLE: spectral-theory/CPPowTail.v : bpp_sum. `Σ_{n ≤ N} bpp n = ψ(N) − θ(N)`. -/
theorem bpp_sum (N : ℕ) : Rsum bpp 1 N = psi N - theta N := by
  rw [psi_Rsum, theta, ← Rsum_minus]; rfl

/-- ORACLE: spectral-theory/CPPowTail.v : bpp_nonneg. -/
theorem bpp_nonneg (n : ℕ) : 0 ≤ bpp n := by
  rw [bpp_eq_ite]; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

/-- ORACLE: spectral-theory/CPPowTail.v : bpp_psum. -/
theorem bpp_psum (M : ℕ) : ∑ k ∈ range (M + 1), bpp (k + 1) = psi (M + 1) - theta (M + 1) := by
  rw [← bpp_sum, Rsum]
  exact sum_congr rfl fun k _ => by rw [add_comm]

/-- ORACLE: spectral-theory/CPPowTail.v : sum_f_R0_opp. -/
theorem sum_f_R0_opp (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ range (M + 1), -f k = -∑ k ∈ range (M + 1), f k := sum_neg_distrib f

/-- ORACLE: spectral-theory/CPPowTail.v : bpp_psum_nonneg. -/
theorem bpp_psum_nonneg (M : ℕ) : 0 ≤ ∑ k ∈ range (M + 1), bpp (k + 1) :=
  sum_nonneg fun _ _ => bpp_nonneg _

theorem bpp_one : bpp 1 = 0 := by rw [bpp_eq_ite]; simp

/-- ORACLE: spectral-theory/CPPowTail.v : bpp_psum_bound.
`Σ_{n ≤ M+1} bpp n ≤ √(M+1) log(M+1)`. -/
theorem bpp_psum_bound (M : ℕ) :
    ∑ k ∈ range (M + 1), bpp (k + 1) ≤
      Real.sqrt ((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) := by
  rcases M with _ | M
  · simp [bpp_one]
  · rw [bpp_psum]
    exact (PsiThetaTail.psi_minus_theta_bound (M + 1 + 1) (by omega)).2

/-! ## Part B: the majorant `log n · n^{−3/2}` -/

/-- ORACLE (definition): spectral-theory/CPPowTail.v : s32. -/
noncomputable def s32 : ℂ := ⟨3 / 2, 0⟩

/-- ORACLE: spectral-theory/CPPowTail.v : Hs32. -/
theorem Hs32 : 1 < s32.re := by norm_num [s32]

/-- ORACLE (definition): spectral-theory/CPPowTail.v : Tpp. The limit of `Σ blam s32`. -/
noncomputable def Tpp : ℝ := Classical.choose (blam_sum_cv s32 Hs32)

/-- ORACLE: spectral-theory/CPPowTail.v : Tpp_spec. -/
theorem Tpp_spec : Tendsto (fun N => ∑ n ∈ range (N + 1), blam s32 n) atTop (𝓝 Tpp) :=
  Classical.choose_spec (blam_sum_cv s32 Hs32)

/-- `Tpp = Σ' n, log(n+1) (n+1)^{−3/2}`. -/
theorem Tpp_eq_tsum : Tpp = ∑' n, blam s32 n :=
  tendsto_nhds_unique Tpp_spec
    ((tendsto_add_atTop_iff_nat 1).2 (summable_blam s32 Hs32).hasSum.tendsto_sum_nat)

/-- ORACLE: spectral-theory/CPPowTail.v : blam_nonneg. -/
theorem blam_nonneg (s : ℂ) (n : ℕ) : 0 ≤ blam s n := by
  unfold blam
  refine mul_nonneg (Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) ?_
  rw [CoqReals.Rpower]; exact (Real.exp_pos _).le

/-- ORACLE: spectral-theory/CPPowTail.v : Tpp_ub. -/
theorem Tpp_ub (N : ℕ) : ∑ n ∈ range (N + 1), blam s32 n ≤ Tpp := by
  refine Monotone.ge_of_tendsto (f := fun N => ∑ n ∈ range (N + 1), blam s32 n) ?_ Tpp_spec N
  exact monotone_nat_of_le_succ fun M => by
    simp only [sum_range_succ _ (M + 1)]; linarith [blam_nonneg s32 (M + 1)]

/-- ORACLE: spectral-theory/CPPowTail.v : ln_over_sqrt_le2. `log x ≤ 2√x` for `x ≥ 1`. -/
theorem ln_over_sqrt_le2 (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := CZetaTerm2.ln_le_rpow (1 / 2) x (by norm_num) hx
  rwa [← Real.sqrt_eq_rpow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h

/-- ORACLE: spectral-theory/CPPowTail.v : step_bound.
`√x log x (1/x − 1/(x+1)) ≤ log x · x^{−3/2}` at `x = k + 1`. -/
theorem step_bound (k : ℕ) :
    Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 + 1 : ℕ) : ℝ)⁻¹) ≤ blam s32 k := by
  set x : ℝ := ((k + 1 : ℕ) : ℝ) with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hx0 : 0 < x := by linarith
  have hy : ((k + 1 + 1 : ℕ) : ℝ) = x + 1 := by rw [hxdef]; push_cast; ring
  have hln : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hblam : blam s32 k = Real.log x * (x * Real.sqrt x)⁻¹ := by
    have hx' : (k : ℝ) + 1 = x := by rw [hxdef]; push_cast; ring
    rw [blam, hx', CoqReals.Rpower_eq_rpow hx0, show -s32.re = -(1 + 1 / 2) by norm_num [s32],
      Real.rpow_neg hx0.le, Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hy, hblam]
  have hdiff : x⁻¹ - (x + 1)⁻¹ ≤ (x * x)⁻¹ := by
    rw [inv_sub_inv hx0.ne' (by linarith)]
    rw [div_eq_mul_inv, show x + 1 - x = 1 by ring, one_mul]
    exact inv_anti₀ (by positivity) (by nlinarith)
  calc Real.sqrt x * Real.log x * (x⁻¹ - (x + 1)⁻¹)
      ≤ Real.sqrt x * Real.log x * (x * x)⁻¹ :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = Real.log x * (x * Real.sqrt x)⁻¹ := by
        field_simp
        nlinarith [hss]

/-! ## Part C: the bound -/

/-- ORACLE (definition): spectral-theory/CPPowTail.v : Kpp. -/
noncomputable def Kpp : ℝ := 2 + Tpp

theorem Tpp_nonneg : 0 ≤ Tpp := (blam_nonneg s32 0).trans (by simpa using Tpp_ub 0)

/-- ORACLE: spectral-theory/CPPowTail.v : ppow_tail_bound1.
`Σ_{k ≤ M} bpp(k+1)/(k+1) ≤ Kpp`. -/
theorem ppow_tail_bound1 (M : ℕ) :
    ∑ k ∈ range (M + 1), bpp (k + 1) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Kpp := by
  rcases M with _ | M
  · simp only [zero_add, range_one, sum_singleton, bpp_one, zero_mul, Kpp]
    linarith [Tpp_nonneg]
  have hab := abel_summation (fun k => bpp (k + 1)) (fun k => ((k + 1 : ℕ) : ℝ)⁻¹) M
  simp only [sumR] at hab
  rw [hab]
  set A : ℕ → ℝ := fun k => ∑ i ∈ range (k + 1), bpp (i + 1) with hA
  have hhead : A (M + 1) * ((M + 1 + 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
    set y : ℝ := ((M + 1 + 1 : ℕ) : ℝ) with hydef
    have hy1 : 1 ≤ y := by rw [hydef]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hy0 : 0 < y := by linarith
    have hAy : A (M + 1) ≤ Real.sqrt y * Real.log y := bpp_psum_bound (M + 1)
    have hln : Real.log y ≤ 2 * Real.sqrt y := ln_over_sqrt_le2 y hy1
    have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    rw [mul_inv_le_iff₀ hy0]
    nlinarith
  have htail : -∑ k ∈ range (M + 1), A k * (((k + 1 + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
      ≤ Tpp := by
    refine le_trans ?_ (Tpp_ub M)
    rw [← sum_neg_distrib]
    refine sum_le_sum fun k _ => ?_
    have hAk : A k ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
      bpp_psum_bound k
    have hd0 : 0 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 + 1 : ℕ) : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ _)
    calc -(A k * (((k + 1 + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹))
        = A k * (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 + 1 : ℕ) : ℝ)⁻¹) := by ring
      _ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 + 1 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hAk hd0
      _ ≤ blam s32 k := step_bound k
  unfold Kpp
  linarith

/-- ORACLE: spectral-theory/CPPowTail.v : ppow_tail_bound.
**`Σ_{n ≤ M+1} bpp(n) n^{−σ} ≤ Kpp` for every `σ ≥ 1`.** -/
theorem ppow_tail_bound (sig : ℝ) (M : ℕ) (hs : 1 ≤ sig) :
    ∑ k ∈ range (M + 1), bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) ≤ Kpp := by
  refine le_trans (sum_le_sum fun k _ => ?_) (ppow_tail_bound1 M)
  have hx1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have h : ((k + 1 : ℕ) : ℝ) ^ (-sig) ≤ ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
    CLWeightAnti.Rpower_exp_anti _ _ _ hx1 (by linarith)
  rw [Real.rpow_neg_one] at h
  exact mul_le_mul_of_nonneg_left h (bpp_nonneg _)

/-- The literal Rocq `ppow_tail_bound` (Rocq's `Lam`, `Rpower`, `sum_f_R0`). -/
theorem ppow_tail_bound_coq (sig : ℝ) (M : ℕ) (hs : 1 ≤ sig) :
    CoqReals.sum_f_R0 (fun k => (VonMangoldtGlobal.Lam (k + 1) - tterm (k + 1)) *
      CoqReals.Rpower ((k + 1 : ℕ) : ℝ) (-sig)) M ≤ Kpp := by
  rw [CoqReals.sum_f_R0_eq]
  refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) (ppow_tail_bound sig M hs)
  rw [bpp_eq_coq, CoqReals.Rpower_eq_rpow (by positivity)]

/-- **Beyond Rocq**: for `σ ≥ 1` the series `Σ bpp(n) n^{−σ}` converges, with sum `≤ Kpp`. -/
theorem ppow_tail_tsum_le (sig : ℝ) (hs : 1 ≤ sig) :
    Summable (fun k : ℕ => bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig)) ∧
      ∑' k : ℕ, bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) ≤ Kpp := by
  have hnn : ∀ k : ℕ, 0 ≤ bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) :=
    fun k => mul_nonneg (bpp_nonneg _) (by positivity)
  have hb : ∀ n, ∑ k ∈ range n, bpp (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) ≤ Kpp := by
    intro n
    rcases n with _ | n
    · simp only [range_zero, sum_empty, Kpp]; linarith [Tpp_nonneg]
    · exact ppow_tail_bound sig n hs
  have hS := summable_of_sum_range_le hnn hb
  exact ⟨hS, hS.tsum_le_of_sum_range_le hb⟩

end TDLean.Spectral.CPPowTail
