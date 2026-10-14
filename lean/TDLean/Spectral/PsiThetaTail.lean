/-
  TDLean.Spectral.PsiThetaTail

  ORACLE: spectral-theory/PsiThetaTail.v

  WHAT IS PROVED. All seven Rocq results: `Σ (f − g) = Σ f − Σ g` over lists
  (`Rlsum_map_minus`); `inner N p = log p · #{k ∈ [1, N+1] : p^k ≤ N}` (`inner_count`);
  `log p ≤ inner N p` for `2 ≤ p ≤ N` (`inner_ge_lnp`) with equality when `N < p²`
  (`inner_eq_lnp_large`); `ψ(N) ≤ Σ_{p ≤ N} inner N p` (`psi_le_sum_inner`);
  `θ(N) = Σ_{p ≤ N} log p` over the list `primes N` (`theta_eq_sum_lnp`); and the headline
  `0 ≤ ψ(N) − θ(N) ≤ √N log N` for `N ≥ 2` (`psi_minus_theta_bound`).

  REPOSITORY IDENTIFICATIONS. `ψ − θ` is the repository's `TDLean.PNT.psiErr`
  (`TDLean.PNT.psi_eq_theta_add`). `PNT_psiErr_le` gives `psiErr x ≤ √x log x` for every real
  `x ≥ 2`, sharper than the brick's `TDLean.PNT.psiErr_le_rpow` (`144 x^{3/4} / log 2`).
  `psi_sub_theta_div_tendsto_zero`: `(ψ(N) − θ(N))/N → 0` from the bound alone (no PNT),
  so `ψ(N)/N → 1 ↔ θ(N)/N → 1` (`psi_tendsto_iff_theta_tendsto`), the header's "Step 4a
  bridge". (Both sides hold by the repository's PNT.)

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevPrime
import TDLean.PNT.Transfer

namespace TDLean.Spectral.PsiThetaTail

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.ChebyshevBound (Rsum Rsum_one_eq PNT_psi_floor)
open TDLean.Spectral.ChebyshevPrime (theta tterm theta_le_psi theta_eq_PNT_theta INR_sqrt_le)
open TDLean.Spectral.PrimePowerReindex (primeb primes gN Rlsum Rlsum_eq_sum
  sum_map_ite_const inner_le inner_eq_sum ln_INR_nonneg)

/-- ORACLE: spectral-theory/PsiThetaTail.v : Rlsum_map_minus. -/
theorem Rlsum_map_minus {A : Type*} (f g : A → ℝ) (l : List A) :
    Rlsum (l.map fun x => f x - g x) = Rlsum (l.map f) - Rlsum (l.map g) := by
  induction l with
  | nil => simp [Rlsum]
  | cons a l ih => simp only [List.map_cons, PrimePowerReindex.Rlsum_cons, ih]; ring

/-- ORACLE: spectral-theory/PsiThetaTail.v : inner_count. -/
theorem inner_count (N p : ℕ) :
    PrimePowerReindex.inner N p = Real.log p *
      ((List.range' 1 (N + 1)).filter (fun k => decide (p ^ k ≤ N))).length := by
  rw [PrimePowerReindex.inner, Rlsum_eq_sum, ← sum_map_ite_const]
  congr 1; refine List.map_congr_left fun k _ => ?_
  simp [gN]

/-- The exponent list for `p ≥ 2`, `p ≤ N < p²` is `[1]`. -/
theorem filter_eq_one (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) (hpp : N < p * p) :
    (List.range' 1 (N + 1)).filter (fun k => decide (p ^ k ≤ N)) = [1] := by
  rw [List.range'_succ, List.filter_cons, if_pos (by simpa using hpN), List.filter_eq_nil_iff.2]
  intro k hk
  rw [List.mem_range'] at hk
  have : p * p ≤ p ^ k := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  simp only [decide_eq_true_eq, not_le]; omega

/-- ORACLE: spectral-theory/PsiThetaTail.v : inner_ge_lnp. -/
theorem inner_ge_lnp (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) :
    Real.log p ≤ PrimePowerReindex.inner N p := by
  rw [inner_count, List.range'_succ, List.filter_cons, if_pos (by simpa using hpN),
    List.length_cons]
  have := ln_INR_nonneg p (by omega)
  push_cast
  nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
    (((List.range' (1 + 1) N).filter (fun k => decide (p ^ k ≤ N))).length : ℝ))]

/-- ORACLE: spectral-theory/PsiThetaTail.v : inner_eq_lnp_large. -/
theorem inner_eq_lnp_large (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) (hpp : N < p * p) :
    PrimePowerReindex.inner N p = Real.log p := by
  rw [inner_count, filter_eq_one N p hp hpN hpp]; simp

/-- `Rlsum` over `primes N` is the `Finset` sum over the primes in `[1, N]`. -/
theorem Rlsum_primes (f : ℕ → ℝ) (N : ℕ) :
    Rlsum ((primes N).map f) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, f p := by
  have key : ∀ l : List ℕ, ((l.filter primeb).map f).sum
      = (l.map fun n => if Nat.Prime n then f n else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : Nat.Prime a <;> simp [primeb, h, ih]
  rw [Rlsum_eq_sum, primes, key, sum_filter, ← SelbergSum.Rls_seq]; rfl

/-- ORACLE: spectral-theory/PsiThetaTail.v : psi_le_sum_inner. -/
theorem psi_le_sum_inner (N : ℕ) (_hN : 2 ≤ N) :
    psi N ≤ Rlsum ((primes N).map (PrimePowerReindex.inner N)) := by
  rw [Rlsum_primes]
  set P := (Icc 1 N).filter Nat.Prime with hP
  set F : ℕ → ℕ → ℕ → ℝ := fun n p k => if p ^ k = n then Real.log p else 0 with hF
  have hFnn : ∀ n, ∀ p ∈ P, ∀ k, 0 ≤ F n p k := fun n p hp k => by
    simp only [hF]; split_ifs
    · exact ln_INR_nonneg p (mem_Icc.1 (mem_filter.1 hp).1).1
    · exact le_rfl
  have hpt : ∀ n ∈ Icc 1 N, Λ n ≤ ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F n p k := by
    intro n hn
    have hnN := (mem_Icc.1 hn).2
    by_cases hpp : IsPrimePow n
    · obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      have hqP : q ∈ P := mem_filter.2 ⟨mem_Icc.2 ⟨hq.one_lt.le,
        (Nat.le_self_pow hj.ne' q).trans hnN⟩, hq⟩
      have hjK : j ∈ Icc 1 (N + 1) :=
        mem_Icc.2 ⟨hj, by have := Nat.lt_pow_self (n := j) hq.one_lt; omega⟩
      rw [vonMangoldt_apply_pow hj.ne', vonMangoldt_apply_prime hq]
      calc Real.log q = F (q ^ j) q j := by simp [hF]
        _ ≤ ∑ k ∈ Icc 1 (N + 1), F (q ^ j) q k :=
          single_le_sum (f := fun k => F (q ^ j) q k) (fun k _ => hFnn _ q hqP k) hjK
        _ ≤ ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F (q ^ j) p k :=
          single_le_sum (f := fun p => ∑ k ∈ Icc 1 (N + 1), F (q ^ j) p k)
            (fun p hp => sum_nonneg fun k _ => hFnn _ p hp k) hqP
    · rw [vonMangoldt_apply, if_neg hpp]
      exact sum_nonneg fun p hp => sum_nonneg fun k _ => hFnn n p hp k
  have hswap : ∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F n p k
      = ∑ p ∈ P, PrimePowerReindex.inner N p := by
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm, inner_eq_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hF, gN]
    rw [sum_ite_eq]
    have hp1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (mem_Icc.1 (mem_filter.1 hp).1).1
    by_cases hk : p ^ k ≤ N
    · rw [if_pos (mem_Icc.2 ⟨hp1, hk⟩), if_pos hk]
    · rw [if_neg (fun h => hk (mem_Icc.1 h).2), if_neg hk]
  calc psi N = ∑ n ∈ Icc 1 N, Λ n := rfl
    _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F n p k := sum_le_sum hpt
    _ = ∑ p ∈ P, PrimePowerReindex.inner N p := hswap

/-- ORACLE: spectral-theory/PsiThetaTail.v : theta_eq_sum_lnp. -/
theorem theta_eq_sum_lnp (N : ℕ) :
    theta N = Rlsum ((primes N).map fun p : ℕ => Real.log (p : ℝ)) := by
  rw [Rlsum_primes, ChebyshevPrime.theta, Rsum_one_eq, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp [tterm, primeb]

/-- ORACLE: spectral-theory/PsiThetaTail.v : psi_minus_theta_bound.
**`0 ≤ ψ(N) − θ(N) ≤ √N log N`** for `N ≥ 2`. -/
theorem psi_minus_theta_bound (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ psi N - theta N ∧ psi N - theta N ≤ Real.sqrt N * Real.log N := by
  refine ⟨by linarith [theta_le_psi N], ?_⟩
  have hpsi := psi_le_sum_inner N hN
  rw [Rlsum_primes] at hpsi
  rw [theta_eq_sum_lnp, Rlsum_primes]
  set P := (Icc 1 N).filter Nat.Prime
  have hLN : 0 ≤ Real.log N := ln_INR_nonneg N (by omega)
  have hstep : ∀ p ∈ P, PrimePowerReindex.inner N p - Real.log p
      ≤ if p ≤ Nat.sqrt N then Real.log N else 0 := by
    intro p hp
    have hpr := (mem_filter.1 hp).2
    have hpN := (mem_Icc.1 (mem_filter.1 hp).1).2
    have hlp := ln_INR_nonneg p hpr.one_lt.le
    split_ifs with h
    · linarith [inner_le N p hpr.two_le hN]
    · have hpp : N < p * p := by
        have := Nat.lt_succ_sqrt N
        have h' : Nat.sqrt N + 1 ≤ p := by omega
        nlinarith
      rw [inner_eq_lnp_large N p hpr.two_le hpN hpp]; simp
  have hcard : (P.filter (· ≤ Nat.sqrt N)).card ≤ Nat.sqrt N := by
    calc (P.filter (· ≤ Nat.sqrt N)).card ≤ (Icc 1 (Nat.sqrt N)).card := by
          refine card_le_card fun p hp => ?_
          simp only [P, mem_filter, mem_Icc] at hp ⊢
          exact ⟨hp.1.1.1, hp.2⟩
      _ = Nat.sqrt N := by simp
  calc psi N - ∑ p ∈ P, Real.log p
        ≤ ∑ p ∈ P, (PrimePowerReindex.inner N p - Real.log p) := by
        rw [sum_sub_distrib]; linarith
    _ ≤ ∑ p ∈ P, if p ≤ Nat.sqrt N then Real.log N else 0 := sum_le_sum hstep
    _ = (P.filter (· ≤ Nat.sqrt N)).card * Real.log N := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt N * Real.log N := by
        refine mul_le_mul_of_nonneg_right ?_ hLN
        exact (Nat.cast_le.2 hcard).trans (INR_sqrt_le N)

/-- `ψ(N) − θ(N)` is the repository's `TDLean.PNT.psiErr` at `N`. -/
theorem psi_sub_theta_eq_psiErr (N : ℕ) : psi N - theta N = TDLean.PNT.psiErr N := by
  rw [psi_eq_PNT_psi, theta_eq_PNT_theta, TDLean.PNT.psi_eq_theta_add]; ring

/-- **`psiErr x ≤ √x log x`** for real `x ≥ 2` (the brick has `144 x^{3/4}/log 2`). -/
theorem PNT_psiErr_le (x : ℝ) (hx : 2 ≤ x) :
    TDLean.PNT.psiErr x ≤ Real.sqrt x * Real.log x := by
  have hN : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have ht : TDLean.PNT.theta x = theta ⌊x⌋₊ := by
    rw [theta_eq_PNT_theta, TDLean.PNT.theta, TDLean.PNT.theta, Nat.floor_natCast]
  have he : TDLean.PNT.psiErr x = psi ⌊x⌋₊ - theta ⌊x⌋₊ := by
    have := TDLean.PNT.psi_eq_theta_add x
    rw [PNT_psi_floor, ht] at this; linarith
  rw [he]
  refine (psi_minus_theta_bound _ hN).2.trans (mul_le_mul (Real.sqrt_le_sqrt hfl)
    (Real.log_le_log hN0 hfl) (ln_INR_nonneg _ (by omega)) (Real.sqrt_nonneg _))

/-- `(ψ(N) − θ(N))/N → 0`, from `psi_minus_theta_bound` alone. -/
theorem psi_sub_theta_div_tendsto_zero :
    Tendsto (fun N : ℕ => (psi N - theta N) / N) atTop (𝓝 0) := by
  -- `√N log N / N = 2 · log √N / √N → 0`
  have hy := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hup : Tendsto (fun N : ℕ => 2 * (Real.log (Real.sqrt N) / Real.sqrt N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hy.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
  filter_upwards [eventually_ge_atTop 2] with N hN
  · have := (psi_minus_theta_bound N hN).1; positivity
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
    have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    have hlog : Real.log (Real.sqrt N) = Real.log N / 2 := by
      rw [Real.log_sqrt hN0.le]
    rw [hlog, div_le_iff₀ hN0]
    have hb := (psi_minus_theta_bound N hN).2
    have e : 2 * (Real.log N / 2 / Real.sqrt N) * N = Real.sqrt N * Real.log N := by
      rw [show 2 * (Real.log N / 2 / Real.sqrt N) * N = Real.log N * (N / Real.sqrt N) by ring,
        Real.div_sqrt]; ring
    linarith

/-- `ψ(N)/N → 1 ↔ θ(N)/N → 1`. -/
theorem psi_tendsto_iff_theta_tendsto :
    Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) ↔
      Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1) := by
  have h0 := psi_sub_theta_div_tendsto_zero
  constructor <;> intro h
  · simpa [sub_div] using h.sub h0
  · simpa [sub_div] using h.add h0

end TDLean.Spectral.PsiThetaTail
