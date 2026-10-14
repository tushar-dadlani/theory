/-
  TDLean.Spectral.EulerProductZetaCont

  ORACLE: spectral-theory/EulerProductZetaCont.v

  WHAT IS PROVED. The Euler product for every real `s > 1`:
  `∏_{p ≤ N+1 prime} (1 − p^{−s})⁻¹ → zeta_cont s` (`euler_product_zeta`), by the squeeze of
  `EulerProductZeta` with the `s = 2` pieces replaced:
  * `z_nonneg`, `fug_lt1_s`, `fug_abs_lt1_s`: `0 ≤ n^{−s}`, `0 ≤ p^{−s} < 1`;
  * `recip_s_nodup_bound`: a sum of `n^{−s}` over distinct `n ≥ 1` is `≤ zeta_cont s`;
  * `euler_factor_le_zeta_s`: `∏_{p ∈ ps} (1 − p^{−s})⁻¹ ≤ zeta_cont s` (distinct primes);
  * `dzeta_le_euler`: `Σ_{n=1}^{N} n^{−s} ≤ ∏_{p ≤ N+1} (1 − p^{−s})⁻¹` (`s > 0`).
  All 7 Rocq results are ported.

  TRANSCRIPTION. `zeta_cont s Hs0 Hs1` is `Ell2ZetaCont.zeta_cont s` (the proofs are dropped,
  kept as unused hypotheses); `Rpower (IZR p) (−s)` is `(p : ℝ) ^ (−s)`; `prime` on `ℤ` is
  `ZPrime`; `primes_upto`, `Zfactor`, `Rlsum`, `gstates`, `code` as in waves 3–6;
  `diag_trace (z s) N = Σ_{n=1}^{N} n^{−s}` (`Ell2Zeta.diag_trace_eq`).

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * The limit is `Re ζ(s)` of the repository's `TDLean.Zeta.zetaSeries`
    (`euler_product_zetaSeries`; `Ell2ZetaCont.zeta_cont_eq_zetaSeries`) and `Σ' n^{−s}`
    (`tsum_z_eq_zeta_cont`).
  * The product is mathlib's Euler product over `Nat.primesBelow (N+2)`
    (`Zfactor_primes_upto_eq_s`); `zHom s : ℕ →*₀ ℝ`, `n ↦ n^{−s}`, is completely
    multiplicative, and `EulerProduct.eulerProduct_completely_multiplicative`
    (`NumberTheory.EulerProduct.Basic`) gives the same limit by an independent route
    (`euler_product_zeta_mathlib`).

  FINDINGS. All true as stated, nothing vacuous. The hypotheses `0 < s`, `s ≠ 1` (Rocq's
  arguments of `zeta_cont`) are implied by `1 < s`; the positivity hypothesis of
  `recip_s_nodup_bound` is unnecessary (`z s 0 = 0`). Generalises wave 6's `s = 2` result
  (`EulerProductZeta.euler_product_zeta2`) to the half-line `s > 1`; nothing about the
  continuation to `s ≤ 1` or ζ's zeros. Rocq classical Reals; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.PrimeFactorizationN
import TDLean.Spectral.PrimeFactorizationExists
import TDLean.Spectral.EulerReindex
import TDLean.Spectral.EulerReindexR
import TDLean.Spectral.EulerProductR
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.EulerProductZetaBound
import TDLean.Spectral.RecipSquareBound
import TDLean.Spectral.EulerFactorR
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2ZetaConverge
import TDLean.Spectral.Ell2ZetaCont
import Mathlib.NumberTheory.EulerProduct.Basic

namespace TDLean.Spectral.EulerProductZetaCont

open Filter Topology Finset TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.PrimeFactorizationExists TDLean.Spectral.EulerReindex
  TDLean.Spectral.EulerReindexR TDLean.Spectral.EulerProductR TDLean.Spectral.EulerProductZeta
  TDLean.Spectral.EulerProductZetaBound TDLean.Spectral.RecipSquareBound
  TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaConverge TDLean.Spectral.Ell2ZetaCont

/-! ## 1. Positivity -/

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : z_nonneg. -/
theorem z_nonneg (s : ℝ) (m : ℕ) : 0 ≤ z s m := Ell2ZetaConverge.z_nonneg s m

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : fug_lt1_s. `0 ≤ p^{−s} < 1`. -/
theorem fug_lt1_s (s : ℝ) (p : ℤ) (hs : 0 < s) (hp : ZPrime p) :
    0 ≤ (p : ℝ) ^ (-s) ∧ (p : ℝ) ^ (-s) < 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)⟩

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : fug_abs_lt1_s. -/
theorem fug_abs_lt1_s (s : ℝ) (p : ℤ) (hs : 0 < s) (hp : ZPrime p) : |(p : ℝ) ^ (-s)| < 1 := by
  obtain ⟨h0, h1⟩ := fug_lt1_s s p hs hp
  rwa [abs_of_nonneg h0]

/-! ## 2. The domination lemma -/

/-- For `s > 1`, `Σ' n, n^{−s} = zeta_cont s`. -/
theorem tsum_z_eq_zeta_cont {s : ℝ} (hs : 1 < s) : ∑' n, z s n = zeta_cont s := by
  have hsum := (summable_z_iff s).2 hs
  have h2 : Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 (∑' n, z s n)) :=
    (Ell2.tendsto_range_succ_of_summable hsum).congr fun N => by
      rw [zeta_partition, dzeta, sum_Icc_eq_sum_range _ (by simp [z])]
  exact tendsto_nhds_unique h2 (operator_zeta_eq_cont s hs)

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : recip_s_nodup_bound.
A sum of `n^{−s}` over a duplicate-free list is `≤ zeta_cont s` (`s > 1`; positivity of the
entries is not needed). -/
theorem recip_s_nodup_bound (s : ℝ) (_hs0 : 0 < s) (_hs1 : s ≠ 1) (hs : 1 < s) (L : List ℕ)
    (hnd : L.Nodup) (_hpos : ∀ m ∈ L, 1 ≤ m) : Rlsum (L.map (z s)) ≤ zeta_cont s := by
  rw [← tsum_z_eq_zeta_cont hs, Rlsum_eq_sum, ← List.sum_toFinset _ hnd]
  exact ((summable_z_iff s).2 hs).sum_le_tsum _ fun i _ => z_nonneg s i

/-! ## 3. Upper bound -/

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : euler_factor_le_zeta_s.
`∏_{p ∈ ps} (1 − p^{−s})⁻¹ ≤ zeta_cont s` for distinct primes and `s > 1`. -/
theorem euler_factor_le_zeta_s (s : ℝ) (_hs0 : 0 < s) (_hs1 : s ≠ 1) (hs : 1 < s) (ps : List ℤ)
    (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    Zfactor (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) ≤ zeta_cont s := by
  rw [← tsum_z_eq_zeta_cont hs]
  exact euler_factor_le_tsum_z s hs ps hpr hnd

/-! ## 4. Lower bound -/

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : dzeta_le_euler.
`Σ_{n=1}^{N} n^{−s} ≤ ∏_{p ≤ N+1} (1 − p^{−s})⁻¹` (`s > 0`). -/
theorem dzeta_le_euler (s : ℝ) (hs : 0 < s) (N : ℕ) :
    diag_trace (z s) N ≤ Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-s)) := by
  set ps := primes_upto (N + 1)
  have hpr : ∀ p ∈ ps, ZPrime p := primes_upto_Forall _
  have hnd : ps.Nodup := primes_upto_nodup _
  have hpr2 : ∀ p ∈ ps, 2 ≤ p := fun p hp => by have := (hpr p hp).one_lt; omega
  set codes := (gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat
  have hcnd : codes.Nodup := codes_nat_nodup ps hpr hnd N
  have hincl : Icc 1 N ⊆ codes.toFinset := by
    intro m hm
    rw [mem_Icc] at hm
    rw [List.mem_toFinset]
    have hsm : ∀ q, ZPrime q → q ∣ (m : ℤ) → q ∈ ps := fun q hq hd =>
      small_smooth N m hm.1 (by omega) q hq hd
    obtain ⟨ks, hlen, hcode⟩ := code_surj ps hpr hnd m (by omega) hsm
    have hb : ∀ e ∈ ks, e < N + 1 := by
      intro e he
      have hpow := entry_pow_le_code ps ks hpr2 hlen e he
      rw [hcode] at hpow
      have h2 : 2 ^ e ≤ m := by exact_mod_cast hpow
      have := nat_lt_pow2 e
      omega
    refine List.mem_map.2 ⟨ks, gstates_complete _ _ ks (by simp [hlen]) hb, ?_⟩
    rw [hcode]; simp
  have hsum : ∑ n ∈ Icc 1 N, z s n ≤ ∑ m ∈ codes.toFinset, z s m :=
    sum_le_sum_of_subset_of_nonneg hincl fun i _ _ => z_nonneg s i
  have hre : ∑ m ∈ codes.toFinset, z s m = Zpartial (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) N := by
    rw [euler_partial_reindex_Rs s ps N hpr, Rlsum_eq_sum, List.sum_toFinset _ hcnd,
      List.map_map]
    rfl
  rw [diag_trace_eq]
  refine hsum.trans (hre ▸ Zpartial_le_Zfactor _ (fun y hy => ?_) N)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  exact fug_lt1_s s p hs (hpr p hp)

/-! ## 5. The Euler product formula -/

/-- ORACLE: spectral-theory/EulerProductZetaCont.v : euler_product_zeta.
`∏_{p ≤ N+1 prime} (1 − p^{−s})⁻¹ → zeta_cont s` for every real `s > 1`. -/
theorem euler_product_zeta (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) (hs : 1 < s) :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-s))) atTop
      (𝓝 (zeta_cont s)) :=
  squeeze_const_upper _ _ _ (operator_zeta_eq_cont s hs) (dzeta_le_euler s hs0)
    fun _ => euler_factor_le_zeta_s s hs0 hs1 hs _ (primes_upto_Forall _) (primes_upto_nodup _)

/-- The limit is `Re ζ(s)` of the repository's from-scratch `zetaSeries`. -/
theorem euler_product_zetaSeries {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-s))) atTop
      (𝓝 (TDLean.Zeta.zetaSeries s).re) := by
  rw [← zeta_cont_eq_zetaSeries hs]
  exact euler_product_zeta s (by linarith) hs.ne' hs

/-! ## mathlib's Euler product -/

/-- `n ↦ n^{−s}` (`0 ↦ 0`) as a completely multiplicative function `ℕ →*₀ ℝ`. -/
noncomputable def zHom (s : ℝ) : ℕ →*₀ ℝ where
  toFun := z s
  map_zero' := by simp [z]
  map_one' := by simp [z]
  map_mul' a b := by
    simp only [z, Nat.cast_mul, mul_eq_zero]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [if_neg (by tauto), if_neg ha, if_neg hb,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

/-- The Rocq product is mathlib's Euler product over `Nat.primesBelow (B + 1)`. -/
theorem Zfactor_primes_upto_eq_s (s : ℝ) (B : ℕ) :
    Zfactor ((primes_upto B).map fun p : ℤ => (p : ℝ) ^ (-s))
      = ∏ p ∈ Nat.primesBelow (B + 1), (1 - (p : ℝ) ^ (-s))⁻¹ := by
  rw [Nat.primesBelow, Finset.prod_eq_multiset_prod, Finset.filter_val, Finset.range_val,
    Multiset.range, Multiset.filter_coe, Multiset.map_coe, Multiset.prod_coe, Zfactor,
    primes_upto, List.map_map, List.map_map]
  congr 1

/-- Cross-check by mathlib's `EulerProduct.eulerProduct_completely_multiplicative`, an
independent route to the same limit. -/
theorem euler_product_zeta_mathlib {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-s))) atTop
      (𝓝 (zeta_cont s)) := by
  have hsum : Summable (‖zHom s ·‖) := by
    refine ((summable_z_iff s).2 hs).congr fun n => ?_
    simp [zHom, abs_of_nonneg (z_nonneg s n)]
  have h := EulerProduct.eulerProduct_completely_multiplicative hsum
  have ht : ∑' n, zHom s n = zeta_cont s := tsum_z_eq_zeta_cont hs
  rw [ht] at h
  refine (h.comp (tendsto_add_atTop_nat 2)).congr fun N => ?_
  rw [Function.comp_apply, Zfactor_primes_upto_eq_s]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primesBelow hp).ne_zero
  simp [zHom, z, hp0]

end TDLean.Spectral.EulerProductZetaCont
