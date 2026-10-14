/-
  TDLean.Spectral.MertensPrime

  ORACLE: spectral-theory/MertensPrime.v

  WHAT IS PROVED. All five Rocq results and the four definitions. With
  `mprime N = Σ_{p ≤ N prime} log p / p` and `msum N = Σ_{d ≤ N} Λ(d)/d`
  (`MertensVonMangoldt.msum`):
  * `tterm_le_Lam`: `[p prime] log p ≤ Λ(p)` termwise; `mprime_le_msum`;
  * `mprime_upper`: `mprime N ≤ log N + Kup`;
  * `ppTail N = msum N − mprime N ≥ 0` (`ppTail_nonneg`);
  * `mertens_prime_of_tail`: if `ppTail` is bounded (`HigherPPTailBounded`), then
    `|mprime N − log N| ≤ C` (Mertens' first theorem for primes).

  BEYOND ROCQ. Rocq leaves `HigherPPTailBounded` deferred. Here it is proved:
  `ppTail_le_eight`: `ppTail N ≤ 8` for every `N`, by bounding each `Λ(d)/d` with `d = p^k`,
  `k ≥ 2` by the `(p, k)` term of `Σ_{p ≤ N} Σ_k log p/p^(k+2)` and using
  `MertensTailAnalytic.higher_prime_power_tail_le`. Hence `higherPPTailBounded` and the
  unconditional `mertens_prime`: `|Σ_{p ≤ N} log p/p − log N| ≤ Kup + 8` for all `N`
  (`Kup = 2 log 2 + 2`). `mprime_eq`: `mprime N = Σ_{p ∈ [1,N], p prime} log p / p`.

  PENDING / NOT CLAIMED. `MertensSecond` (`Σ_{p ≤ N} 1/p − log log N` converges) is a Rocq
  `Definition` of a target `Prop`, never asserted in Rocq; it is transcribed as a `def` and
  not proved here (it needs Abel summation against `1/log`). Proved downstream:
  `MertensSecondThm.mertens_second_converges`.

  TRANSCRIPTION. Rocq `Lam` is `VonMangoldtGlobal.Lam` (`= Λ`, `Lam_eq_vonMangoldt`);
  `tterm`, `iterm`, `Rsum`, `Kup`, `msum`, `mertens_lam` are the ported ones; `INR` is the cast.

  FINDINGS. All true; nothing vacuous (`HigherPPTailBounded` holds, so
  `mertens_prime_of_tail` has content). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.MertensTailAnalytic
import TDLean.Spectral.ChebyshevPrime

namespace TDLean.Spectral.MertensPrime

open Finset ArithmeticFunction TDLean.Spectral.ChebyshevBound TDLean.Spectral.ChebyshevPrime
  TDLean.Spectral.MertensVonMangoldt TDLean.Spectral.PrimePowerReindex

/-- ORACLE (definition): spectral-theory/MertensPrime.v : mprime. `Σ_{p ≤ N} log p / p`. -/
noncomputable def mprime (N : ℕ) : ℝ := Rsum (fun d => tterm d / d) 1 N

/-- `mprime N = Σ_{p ∈ [1, N] prime} log p / p`. -/
theorem mprime_eq (N : ℕ) :
    mprime N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / p := by
  rw [mprime, Rsum_one_eq, sum_filter]
  exact sum_congr rfl fun d _ => by unfold tterm primeb; split_ifs <;> simp_all

/-- `tterm d ≤ Λ d`. -/
theorem tterm_le_vonMangoldt (d : ℕ) : tterm d ≤ Λ d := by
  unfold tterm
  split_ifs with h
  · rw [vonMangoldt_apply_prime (by simpa [primeb] using h)]
  · exact vonMangoldt_nonneg

/-- ORACLE: spectral-theory/MertensPrime.v : tterm_le_Lam. `[d prime] log d ≤ Λ(d)`. -/
theorem tterm_le_Lam (d : ℕ) : tterm d ≤ VonMangoldtGlobal.Lam d := by
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt]; exact tterm_le_vonMangoldt d

/-- ORACLE: spectral-theory/MertensPrime.v : mprime_le_msum. -/
theorem mprime_le_msum (N : ℕ) : mprime N ≤ msum N :=
  Rsum_le _ _ _ _ fun d _ _ =>
    div_le_div_of_nonneg_right (tterm_le_vonMangoldt d) (Nat.cast_nonneg d)

/-- ORACLE: spectral-theory/MertensPrime.v : mprime_upper. -/
theorem mprime_upper (N : ℕ) (hN : 1 ≤ N) : mprime N ≤ Real.log N + Kup := by
  have hm := mertens_lam N hN
  have := mprime_le_msum N
  linarith [le_abs_self (msum N - Real.log N)]

/-- ORACLE (definition): spectral-theory/MertensPrime.v : ppTail. -/
noncomputable def ppTail (N : ℕ) : ℝ := msum N - mprime N

/-- ORACLE: spectral-theory/MertensPrime.v : ppTail_nonneg. -/
theorem ppTail_nonneg (N : ℕ) : 0 ≤ ppTail N := by
  unfold ppTail; linarith [mprime_le_msum N]

/-- ORACLE (definition): spectral-theory/MertensPrime.v : HigherPPTailBounded.
The higher-prime-power tail is bounded (proved: `higherPPTailBounded`). -/
def HigherPPTailBounded : Prop := ∃ C : ℝ, ∀ N, 1 ≤ N → ppTail N ≤ C

/-- ORACLE: spectral-theory/MertensPrime.v : mertens_prime_of_tail. -/
theorem mertens_prime_of_tail (h : HigherPPTailBounded) :
    ∃ C : ℝ, ∀ N, 1 ≤ N → |mprime N - Real.log N| ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Kup + C, fun N hN => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hC N hN; have := abs_le.1 (mertens_lam N hN); unfold ppTail at *; linarith
  · have := abs_le.1 (mertens_lam N hN); have := mprime_le_msum N
    linarith [(ppTail_nonneg 1).trans (hC 1 le_rfl)]

/-- ORACLE (definition): spectral-theory/MertensPrime.v : primeRecip. `Σ_{p ≤ N} 1/p`. -/
noncomputable def primeRecip (N : ℕ) : ℝ := Rsum (fun d => iterm d / d) 1 N

/-- ORACLE (definition): spectral-theory/MertensPrime.v : MertensSecond.
`Σ_{p ≤ N} 1/p − log log N` converges (Mertens' second theorem). A target only: neither the
Rocq file nor this module asserts it. Proved in `MertensSecondThm.mertens_second_converges`. -/
def MertensSecond : Prop :=
  ∃ M : ℝ, Filter.Tendsto (fun N : ℕ => primeRecip N - Real.log (Real.log N)) Filter.atTop
    (nhds M)

/-! ## Beyond Rocq: the tail is bounded -/

/-- The double sum `Σ_{p ≤ N prime} Σ_{j < N} [p^(j+2) = d] log p/p^(j+2)`. -/
noncomputable def ppRep (N d : ℕ) : ℝ :=
  ∑ p ∈ (range (N + 1)).filter Nat.Prime, ∑ j ∈ range N,
    if p ^ (j + 2) = d then Real.log p / (p : ℝ) ^ (j + 2) else 0

theorem ppRep_term_nonneg (p j d : ℕ) :
    0 ≤ if p ^ (j + 2) = d then Real.log p / (p : ℝ) ^ (j + 2) else 0 := by
  split_ifs
  · exact div_nonneg (Real.log_natCast_nonneg p) (by positivity)
  · exact le_rfl

theorem ppRep_nonneg (N d : ℕ) : 0 ≤ ppRep N d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ppRep_term_nonneg _ _ _

/-- Each tail term `(Λ(d) − [d prime] log d)/d`, `d ≤ N`, is bounded by its representations
`d = p^(j+2)`. -/
theorem tail_term_le (N d : ℕ) (hd : d ≤ N) : (Λ d - tterm d) / d ≤ ppRep N d := by
  by_cases hpp : IsPrimePow d
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      rw [pow_one] at hd ⊢
      rw [vonMangoldt_apply_prime hp, tterm, if_pos (by simpa [primeb] using hp), sub_self,
        zero_div]
      exact ppRep_nonneg N p
    · have hnp : ¬ (p ^ k).Prime := fun h => by have := Nat.Prime.eq_one_of_pow h; omega
      rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp, tterm,
        if_neg (by simpa [primeb] using hnp), sub_zero]
      have hpN : p ≤ N := (Nat.le_self_pow (by omega) p).trans hd
      have hkN : k - 2 < N := by
        have := Nat.lt_pow_self (n := k) hp.one_lt
        have := Nat.pow_le_pow_left hp.two_le k
        omega
      have hterm : Real.log p / ((p ^ k : ℕ) : ℝ) =
          if p ^ (k - 2 + 2) = p ^ k then Real.log p / (p : ℝ) ^ (k - 2 + 2) else 0 := by
        rw [if_pos (by congr 1; omega), show k - 2 + 2 = k by omega, Nat.cast_pow]
      rw [hterm]
      refine le_trans ?_ (single_le_sum (fun q _ => sum_nonneg fun j _ => ppRep_term_nonneg q j _)
        (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩))
      exact single_le_sum (fun j _ => ppRep_term_nonneg p j _) (mem_range.2 hkN)
  · have hnp : ¬ d.Prime := fun h => hpp h.isPrimePow
    rw [vonMangoldt_eq_zero_iff.2 hpp, tterm, if_neg (by simpa [primeb] using hnp), sub_zero,
      zero_div]
    exact ppRep_nonneg N d

/-- **The higher-prime-power tail is bounded**: `ppTail N ≤ 8` for every `N`. -/
theorem ppTail_le_eight (N : ℕ) : ppTail N ≤ 8 := by
  have hT : ppTail N = ∑ d ∈ Icc 1 N, (Λ d - tterm d) / d := by
    rw [ppTail, msum_eq, mprime, Rsum_one_eq, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sub_div .. |>.symm
  calc ppTail N ≤ ∑ d ∈ Icc 1 N, ppRep N d := by
        rw [hT]; exact sum_le_sum fun d hd => tail_term_le N d (mem_Icc.1 hd).2
    _ = ∑ p ∈ (range (N + 1)).filter Nat.Prime, ∑ j ∈ range N,
          if p ^ (j + 2) ∈ Icc 1 N then Real.log p / (p : ℝ) ^ (j + 2) else 0 := by
        unfold ppRep
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_ite_eq _ _ _
    _ ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, ∑ j ∈ range N,
          Real.log p / (p : ℝ) ^ (j + 2) := by
        refine sum_le_sum fun p _ => sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact div_nonneg (Real.log_natCast_nonneg p) (by positivity)
    _ ≤ 8 := MertensTailAnalytic.higher_prime_power_tail_le N N

/-- Rocq's deferred `HigherPPTailBounded` holds (with `C = 8`). -/
theorem higherPPTailBounded : HigherPPTailBounded := ⟨8, fun N _ => ppTail_le_eight N⟩

/-- **Mertens' first theorem for primes**, unconditionally:
`|Σ_{p ≤ N} log p / p − log N| ≤ Kup + 8` for every `N`. -/
theorem mertens_prime (N : ℕ) : |mprime N - Real.log N| ≤ Kup + 8 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have := ppTail_le_eight N; have := abs_le.1 (mertens_lam' N); unfold ppTail at *; linarith
  · have := abs_le.1 (mertens_lam' N); have := mprime_le_msum N; linarith

/-- `mertens_prime` as a sum over primes. -/
theorem mertens_prime_sum (N : ℕ) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / p - Real.log N| ≤ Kup + 8 := by
  rw [← mprime_eq]; exact mertens_prime N

end TDLean.Spectral.MertensPrime
