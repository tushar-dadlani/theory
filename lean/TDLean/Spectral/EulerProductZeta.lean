/-
  TDLean.Spectral.EulerProductZeta

  ORACLE: spectral-theory/EulerProductZeta.v

  WHAT IS PROVED. The Euler product for `ζ(2)`, unconditionally:
  `∏_{p ≤ N+1 prime} (1 − p^{−2})⁻¹ → ζ(2)` (`euler_product_zeta2`, `ζ(2)` = the limit of
  `ZetaConverge.zpart`), by a squeeze (`squeeze_const_upper`):
  * upper: `EulerProductZetaBound.euler_factor_le_zeta` (distinct primes);
  * lower: `zpart N ≤ ∏_{p ≤ N+1} (1 − p^{−2})⁻¹` (`zpart_le_euler`): every `m ≤ N+1` is
    `primes_upto (N+1)`-smooth (`small_smooth`), hence a coded number `code ps ks`
    (`PrimeFactorizationExists.code_surj`) with exponents `< N+1` (`entry_pow_le_code`,
    `nat_lt_pow2`), so an occupation state (`gstates_complete`); then the reindex
    `euler_partial_reindex_R` and `Zpartial ≤ Zfactor` (`Zpartial_le_Zfactor`).
  Helpers: `primes_upto` and its properties (`primes_upto_prime`, `_Forall`, `_nodup`,
  `_complete`), `pow_le_base`, `code_ge_1`, `sumf_nonneg`, `Zpartial_nonneg`. All 16 Rocq
  results are ported (and `primes_upto`).

  TRANSCRIPTION. Rocq `prime` on `Z` is `PrimeFactorizationN.ZPrime`; `primes_upto B` (Rocq:
  filter `prime_dec` over `map Z.of_nat (seq 0 (B+1))`) is the same list obtained as the
  casts of the natural primes in `List.range (B+1)` (`primes_upto_eq_filter`); `Un_cv` is
  `Tendsto · atTop (𝓝 ·)`; Rocq's `proj1_sig zeta2_converges` is
  `Classical.choose ZetaConverge.zeta2_converges`.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * The value: the limit is `π²/6` (`euler_product_zeta2_pi`, via `BaselZeta.basel_choose`,
    the repository's from-scratch Basel; mathlib's `ZetaValues` is not used) and
    `Re (TDLean.Zeta.zetaSeries 2)` (`euler_product_zeta2_zetaSeries`).
  * The product is mathlib's Euler product over `Nat.primesBelow (N+2)`
    (`Zfactor_primes_upto_eq`), with factors `(1 − invSq p)⁻¹`, `invSq` the completely
    multiplicative `n ↦ n^{−2}` of `PrimorialZeta`; mathlib's
    `EulerProduct.eulerProduct_completely_multiplicative` gives the same limit by an
    independent route (`euler_product_zeta2_mathlib`), as does wave 5's
    `PrimorialZeta.EP_nthPrime_tendsto` (indexed by the `n`-th prime instead).

  FINDINGS. All true as stated, nothing vacuous; the Rocq header's "the value π²/6 remains out
  of scope" is closed here. Rocq classical Reals; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.EulerProductZetaBound
import TDLean.Spectral.PrimeFactorizationExists
import TDLean.Spectral.PrimorialZeta
import TDLean.Spectral.EuclidPrimes

namespace TDLean.Spectral.EulerProductZeta

open Filter Topology Finset TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.PrimeFactorizationExists TDLean.Spectral.EulerReindex
  TDLean.Spectral.RecipSquareBound TDLean.Spectral.EulerProductR
  TDLean.Spectral.EulerProductZetaBound TDLean.Spectral.ZetaConverge

/-! ## 1. The primes up to a bound -/

/-- Rocq `primes_upto B`: the primes `≤ B`, increasing, as integers. -/
def primes_upto (B : ℕ) : List ℤ :=
  ((List.range (B + 1)).filter fun n => decide n.Prime).map fun n : ℕ => (n : ℤ)

/-- Rocq's form: filter the casts of `0, …, B` by primality. -/
theorem primes_upto_eq_filter (B : ℕ) [DecidablePred ZPrime] :
    primes_upto B = ((List.range (B + 1)).map fun n : ℕ => (n : ℤ)).filter
      fun z => decide (ZPrime z) := by
  rw [primes_upto, List.filter_map]
  congr 1
  refine List.filter_congr fun n _ => ?_
  simp [EuclidPrimes.zprime_natCast_iff]

/-- ORACLE: spectral-theory/EulerProductZeta.v : primes_upto_prime. -/
theorem primes_upto_prime (B : ℕ) (q : ℤ) (hq : q ∈ primes_upto B) : ZPrime q := by
  simp only [primes_upto, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨n, ⟨_, hn⟩, rfl⟩ := hq
  exact (EuclidPrimes.zprime_natCast_iff n).2 hn

/-- ORACLE: spectral-theory/EulerProductZeta.v : primes_upto_Forall. -/
theorem primes_upto_Forall (B : ℕ) : ∀ q ∈ primes_upto B, ZPrime q :=
  primes_upto_prime B

/-- ORACLE: spectral-theory/EulerProductZeta.v : primes_upto_nodup. -/
theorem primes_upto_nodup (B : ℕ) : (primes_upto B).Nodup :=
  ((List.nodup_range).filter _).map Nat.cast_injective

/-- ORACLE: spectral-theory/EulerProductZeta.v : primes_upto_complete. -/
theorem primes_upto_complete (B : ℕ) (q : ℤ) (hq : ZPrime q) (hle : q ≤ B) :
    q ∈ primes_upto B := by
  have h1 := hq.one_lt
  simp only [primes_upto, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨q.toNat, ⟨by omega, ?_⟩, by omega⟩
  rw [← EuclidPrimes.zprime_natCast_iff, Int.toNat_of_nonneg (by omega)]
  exact hq

/-! ## 2. `gstates` contains every bounded occupation vector -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : gstates_complete. -/
theorem gstates_complete (xs : List ℚ) (K : ℕ) (ks : List ℕ) (hlen : ks.length = xs.length)
    (hall : ∀ e ∈ ks, e < K) : ks ∈ gstates xs K :=
  (mem_gstates xs K ks).2 ⟨hlen, hall⟩

/-! ## 3. Exponents of a coded number are small -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : pow_le_base. -/
theorem pow_le_base (p : ℤ) (e : ℕ) (hp : 2 ≤ p) : (2 : ℤ) ^ e ≤ p ^ e :=
  pow_le_pow_left₀ (by norm_num) hp e

/-- ORACLE: spectral-theory/EulerProductZeta.v : code_ge_1. -/
theorem code_ge_1 (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, 1 ≤ p) : 1 ≤ code ps ks := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih =>
    cases ks with
    | nil => simp
    | cons k ks =>
      rw [code_cons]
      have h1 := one_le_pow₀ (n := k) (hpr p (by simp))
      have h2 := ih ks fun q hq => hpr q (by simp [hq])
      nlinarith

/-- ORACLE: spectral-theory/EulerProductZeta.v : entry_pow_le_code.
Every exponent `e` in `ks` has `2^e ≤ code ps ks`. -/
theorem entry_pow_le_code (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, 2 ≤ p)
    (hlen : ps.length = ks.length) (e : ℕ) (he : e ∈ ks) : (2 : ℤ) ^ e ≤ code ps ks := by
  induction ps generalizing ks with
  | nil => cases ks with
    | nil => simp at he
    | cons k ks => simp at hlen
  | cons p ps ih =>
    cases ks with
    | nil => simp at he
    | cons k ks =>
      have hp := hpr p (by simp)
      have hpr' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hpr q (by simp [hq])
      have hc := code_ge_1 ps ks fun q hq => by have := hpr' q hq; omega
      have hpk := one_le_pow₀ (n := k) (show (1 : ℤ) ≤ p by omega)
      rw [code_cons]
      rcases List.mem_cons.1 he with rfl | he'
      · have := pow_le_base p e hp; nlinarith
      · have := ih ks hpr' (by simpa using hlen) he'; nlinarith

/-- ORACLE: spectral-theory/EulerProductZeta.v : nat_lt_pow2. -/
theorem nat_lt_pow2 (e : ℕ) : e < 2 ^ e := Nat.lt_two_pow_self

/-! ## 4. Small numbers are smooth over `primes_upto` -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : small_smooth. -/
theorem small_smooth (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N + 1) (q : ℤ) (hq : ZPrime q)
    (hd : q ∣ (m : ℤ)) : q ∈ primes_upto (N + 1) := by
  refine primes_upto_complete _ q hq ?_
  have := Int.le_of_dvd (by omega) hd
  push_cast; omega

/-! ## 5. Partial Euler product `≤` Euler factor -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : sumf_nonneg. -/
theorem sumf_nonneg (f : ℕ → ℝ) (N : ℕ) (hf : ∀ k, 0 ≤ f k) :
    0 ≤ ∑ k ∈ range (N + 1), f k :=
  sum_nonneg fun k _ => hf k

/-- ORACLE: spectral-theory/EulerProductZeta.v : Zpartial_nonneg. -/
theorem Zpartial_nonneg (xs : List ℝ) (hall : ∀ x ∈ xs, 0 ≤ x ∧ x < 1) (K : ℕ) :
    0 ≤ Zpartial xs K := by
  induction xs with
  | nil => simp [Zpartial]
  | cons x xs ih =>
    have hx := hall x (by simp)
    have := ih fun y hy => hall y (by simp [hy])
    simp only [Zpartial, List.map_cons, List.prod_cons] at this ⊢
    exact mul_nonneg (sumf_nonneg _ K fun k => pow_nonneg hx.1 k) this

/-- ORACLE: spectral-theory/EulerProductZeta.v : Zpartial_le_Zfactor. -/
theorem Zpartial_le_Zfactor (xs : List ℝ) (hall : ∀ x ∈ xs, 0 ≤ x ∧ x < 1) (K : ℕ) :
    Zpartial xs K ≤ Zfactor xs := by
  induction xs with
  | nil => simp [Zpartial, Zfactor]
  | cons x xs ih =>
    have hx := hall x (by simp)
    have hall' : ∀ y ∈ xs, 0 ≤ y ∧ y < 1 := fun y hy => hall y (by simp [hy])
    have h0 := Zpartial_nonneg xs hall' K
    have h1 := ih hall'
    simp only [Zpartial, Zfactor, List.map_cons, List.prod_cons] at h0 h1 ⊢
    have hgeom : ∑ k ∈ range (K + 1), x ^ k ≤ (1 - x)⁻¹ := by
      rw [geom_sum_eq (by linarith [hx.2]) (K + 1), div_eq_mul_inv]
      have hinv : 0 < (x - 1)⁻¹ * (-1) := by
        have : x - 1 < 0 := by linarith [hx.2]
        nlinarith [inv_lt_zero.2 this]
      have e : (1 - x)⁻¹ = (x - 1)⁻¹ * (-1) := by
        rw [show 1 - x = -(x - 1) by ring, inv_neg]; ring
      rw [e]
      have : 0 ≤ x ^ (K + 1) := pow_nonneg hx.1 _
      have hneg : (x - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith [hx.2])
      nlinarith
    exact mul_le_mul hgeom h1 h0 (inv_nonneg.2 (by linarith [hx.2]))

/-! ## 6. The squeeze -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : squeeze_const_upper. -/
theorem squeeze_const_upper (a u : ℕ → ℝ) (L : ℝ) (Ha : Tendsto a atTop (𝓝 L))
    (Hau : ∀ N, a N ≤ u N) (HuL : ∀ N, u N ≤ L) : Tendsto u atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le Ha tendsto_const_nhds Hau HuL

/-! ## 7. The lower bound -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : zpart_le_euler.
`Σ_{m ≤ N+1} 1/m² ≤ ∏_{p ≤ N+1} (1 − p^{−2})⁻¹`. -/
theorem zpart_le_euler (N : ℕ) :
    zpart N ≤ Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) := by
  set ps := primes_upto (N + 1)
  have hpr : ∀ p ∈ ps, ZPrime p := primes_upto_Forall _
  have hnd : ps.Nodup := primes_upto_nodup _
  have hpr2 : ∀ p ∈ ps, 2 ≤ p := fun p hp => by have := (hpr p hp).one_lt; omega
  set codes := (gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat
  have hincl : List.range' 1 (N + 1) ⊆ codes := by
    intro m hm
    rw [List.mem_range'_1] at hm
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
  have hsum := incl_sum_le rr rr_nonneg codes (List.range' 1 (N + 1)) List.nodup_range' hincl
  rw [seqsum_zpart, ← euler_partial_reindex_R ps hpr N] at hsum
  refine hsum.trans (Zpartial_le_Zfactor _ (fun y hy => ?_) N)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr2 p hp
  refine ⟨by positivity, ?_⟩
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-! ## 8. The Euler product formula for `ζ(2)` -/

/-- ORACLE: spectral-theory/EulerProductZeta.v : euler_product_zeta2.
`∏_{p ≤ N+1 prime} (1 − p^{−2})⁻¹ → ζ(2)` (the limit of `zpart`). -/
theorem euler_product_zeta2 :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 (Classical.choose zeta2_converges)) :=
  squeeze_const_upper zpart _ _ (Classical.choose_spec zeta2_converges) zpart_le_euler
    fun _ => euler_factor_le_zeta _ (primes_upto_Forall _) (primes_upto_nodup _)
      (Classical.choose_spec zeta2_converges)

/-! ## The value and mathlib's Euler product -/

/-- The limit is `π²/6`. -/
theorem euler_product_zeta2_pi :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  rw [← BaselZeta.basel_choose]; exact euler_product_zeta2

/-- The limit is `Re ζ(2)` of the repository's from-scratch `zetaSeries`. -/
theorem euler_product_zeta2_zetaSeries :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 (TDLean.Zeta.zetaSeries 2).re) := by
  rw [← tendsto_nhds_unique (Classical.choose_spec zeta2_converges)
    zpart_tendsto_zetaSeries_two]
  exact euler_product_zeta2

/-- The Rocq product is mathlib's Euler product over `Nat.primesBelow (B + 1)`. -/
theorem Zfactor_primes_upto_eq (B : ℕ) :
    Zfactor ((primes_upto B).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)
      = ∏ p ∈ Nat.primesBelow (B + 1), (1 - PrimorialZeta.invSq p)⁻¹ := by
  rw [Nat.primesBelow, Finset.prod_eq_multiset_prod, Finset.filter_val, Finset.range_val,
    Multiset.range, Multiset.filter_coe, Multiset.map_coe, Multiset.prod_coe, Zfactor,
    primes_upto, List.map_map, List.map_map]
  congr 1

/-- Cross-check by mathlib's general Euler product
(`EulerProduct.eulerProduct_completely_multiplicative`), an independent route. -/
theorem euler_product_zeta2_mathlib :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative PrimorialZeta.summable_invSq
  rw [PrimorialZeta.tsum_invSq] at h
  refine (h.comp (tendsto_add_atTop_nat 2)).congr fun N => ?_
  rw [Function.comp_apply, Zfactor_primes_upto_eq]

end TDLean.Spectral.EulerProductZeta
