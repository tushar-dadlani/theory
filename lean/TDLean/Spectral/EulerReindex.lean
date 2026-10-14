/-
  TDLean.Spectral.EulerReindex

  ORACLE: spectral-theory/EulerReindex.v

  WHAT THE ROCQ FILE PROVES (over `Q`). With the fugacity `fug p = 1/p²` and
  `code ps ks = ∏ᵢ psᵢ^{ksᵢ}` (PrimeFactorizationN): the primon-gas weight of an occupation
  vector is `1/(code ps ks)²` (`weight_fug`), so the finite Euler product reindexes,
  `∏_{p ∈ ps} Σ_{k<K} p^{-2k} = Σ_{ks ∈ gstates} 1/(code ps ks)²` (`euler_reindex`); every
  state has length `|ps|` (`gstates_length`); for distinct primes the coded numbers are
  pairwise distinct (`codes_distinct`); both together (`euler_product_reindexed`). Helpers:
  `qpow_morph` (a setoid morphism declaration), `inj_pow`, `qpow_mul`, `qpow_inv`,
  `qpow_mult_exp`. All 10 results ported.

  MATHLIB IDENTIFICATIONS. `qpow x k = x ^ k` (`PrimonGas.qpow_eq_pow`), so the helpers are
  `Int.cast_pow`, `mul_pow`, `inv_pow`, `pow_mul`; `qsum`/`qprod` are `List.sum`/`List.prod`.
  Added: the states are exactly the length-`|ps|` vectors with entries `< K` (`mem_gstates`)
  and are pairwise distinct (`nodup_gstates`), so for distinct primes the coded numbers form
  a duplicate-free list (`nodup_codes`) and the identity is a `Finset` sum over the set of
  coded numbers, `∏_{p ∈ ps} Σ_{k<K} p^{-2k} = Σ_{m ∈ S} 1/m²` (`euler_reindex_finset`).
  Over `ℕ` the coded numbers are read back by `Nat.factorization` (PrimeFactorizationN's
  `factorization_codeN`, `code_natCast`).

  FINDINGS. All true as stated; nothing vacuous. `qpow_morph` is setoid bookkeeping: over
  Lean's normalised `ℚ` it is congruence. Nothing here is about ζ: `s = 2` is fixed, the sum
  is finite, and the "partial zeta sum" of the trailer is the sum of `1/m²` over the `K`-bounded
  `ps`-smooth numbers. Rocq is "Closed under the global context"; Lean
  `[propext, Classical.choice, Quot.sound]` (L1; mathlib's field structure on `ℚ`).
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.PrimeFactorizationN

namespace TDLean.Spectral.EulerReindex

open TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN

/-- ORACLE: spectral-theory/EulerReindex.v : qpow_morph. (Over `ℚ`, `==` is `=`.) -/
theorem qpow_morph (x y : ℚ) (h : x = y) (k : ℕ) : qpow x k = qpow y k := by rw [h]

/-- Rocq `fug p = 1 / p²`. -/
def fug (p : ℤ) : ℚ := (qpow (p : ℚ) 2)⁻¹

/-- ORACLE: spectral-theory/EulerReindex.v : inj_pow. -/
theorem inj_pow (a : ℤ) (k : ℕ) : ((a ^ k : ℤ) : ℚ) = qpow (a : ℚ) k := by
  rw [qpow_eq_pow]; push_cast; rfl

/-- ORACLE: spectral-theory/EulerReindex.v : qpow_mul. -/
theorem qpow_mul (x y : ℚ) (k : ℕ) : qpow (x * y) k = qpow x k * qpow y k := by
  simp [qpow_eq_pow, mul_pow]

/-- ORACLE: spectral-theory/EulerReindex.v : qpow_inv. -/
theorem qpow_inv (x : ℚ) (k : ℕ) : qpow x⁻¹ k = (qpow x k)⁻¹ := by
  simp [qpow_eq_pow, inv_pow]

/-- ORACLE: spectral-theory/EulerReindex.v : qpow_mult_exp. -/
theorem qpow_mult_exp (x : ℚ) (a b : ℕ) : qpow x (a * b) = qpow (qpow x a) b := by
  simp [qpow_eq_pow, pow_mul]

/-- ORACLE: spectral-theory/EulerReindex.v : weight_fug.
The primon-gas weight is the reciprocal square of the coded number. -/
theorem weight_fug (ps : List ℤ) (ks : List ℕ) :
    weight (ps.map fug) ks = (qpow ((code ps ks : ℤ) : ℚ) 2)⁻¹ := by
  induction ps generalizing ks with
  | nil => cases ks <;> simp [weight, qpow]
  | cons p ps ih =>
    cases ks with
    | nil => simp [weight, qpow]
    | cons k ks =>
      simp only [List.map_cons, weight, code_cons, ih, fug, qpow_eq_pow]
      push_cast
      rw [mul_pow, mul_inv, inv_pow, ← pow_mul, ← pow_mul, mul_comm k 2]

/-- ORACLE: spectral-theory/EulerReindex.v : euler_reindex.
The finite Euler product at `s = 2` is a sum of `1/m²` over the coded numbers. -/
theorem euler_reindex (ps : List ℤ) (K : ℕ) :
    qprod (ps.map fun p => psum (fug p) K)
      = qsum ((gstates (ps.map fug) K).map fun ks => (qpow ((code ps ks : ℤ) : ℚ) 2)⁻¹) := by
  rw [show (ps.map fun p => psum (fug p) K) = (ps.map fug).map (fun x => psum x K) by
    rw [List.map_map]; rfl, ← euler_product]
  exact qsum_map_ext _ _ _ (weight_fug ps)

/-- ORACLE: spectral-theory/EulerReindex.v : gstates_length. -/
theorem gstates_length (xs : List ℚ) (K : ℕ) (ks : List ℕ) (h : ks ∈ gstates xs K) :
    ks.length = xs.length := by
  induction xs generalizing ks with
  | nil => simp [gstates] at h; simp [h]
  | cons x xs ih =>
    simp only [gstates, List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, _, ks0, h0, rfl⟩ := h
    simp [ih ks0 h0]

/-- ORACLE: spectral-theory/EulerReindex.v : codes_distinct.
For distinct primes, distinct occupation states code to distinct numbers. -/
theorem codes_distinct (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup)
    (ks ks' : List ℕ) (hin : ks ∈ gstates (ps.map fug) K) (hin' : ks' ∈ gstates (ps.map fug) K)
    (hcode : code ps ks = code ps ks') : ks = ks' := by
  have h1 := gstates_length _ K ks hin
  have h2 := gstates_length _ K ks' hin'
  rw [List.length_map] at h1 h2
  exact code_inj ps ks ks' hpr hnd h1.symm h2.symm hcode

/-- ORACLE: spectral-theory/EulerReindex.v : euler_product_reindexed. -/
theorem euler_product_reindexed (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) :
    qprod (ps.map fun p => psum (fug p) K)
        = qsum ((gstates (ps.map fug) K).map fun ks => (qpow ((code ps ks : ℤ) : ℚ) 2)⁻¹) ∧
      ∀ ks ks', ks ∈ gstates (ps.map fug) K → ks' ∈ gstates (ps.map fug) K →
        code ps ks = code ps ks' → ks = ks' :=
  ⟨euler_reindex ps K, codes_distinct ps K hpr hnd⟩

/-! ## The states, and the sum over the set of coded numbers -/

/-- The occupation states are exactly the length-`|xs|` vectors with entries `< K`. -/
theorem mem_gstates (xs : List ℚ) (K : ℕ) (ks : List ℕ) :
    ks ∈ gstates xs K ↔ ks.length = xs.length ∧ ∀ k ∈ ks, k < K := by
  induction xs generalizing ks with
  | nil => cases ks <;> simp [gstates]
  | cons x xs ih =>
    cases ks with
    | nil => simp [gstates]
    | cons k ks =>
      simp only [gstates, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp, ih]
      constructor
      · rintro ⟨k', hk', ks', ⟨hl, hlt⟩, rfl, rfl⟩; exact ⟨by rw [hl], hk', hlt⟩
      · rintro ⟨hl, hk, hlt⟩; exact ⟨k, hk, ks, ⟨by omega, hlt⟩, rfl, rfl⟩

/-- The occupation states are pairwise distinct. -/
theorem nodup_gstates (xs : List ℚ) (K : ℕ) : (gstates xs K).Nodup := by
  induction xs with
  | nil => simp [gstates]
  | cons x xs ih =>
    simp only [gstates]
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => ih.map (List.cons_injective), ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨l1, _, rfl⟩ ⟨l2, _, h⟩
    exact hab (List.cons.inj h).1.symm

/-- For distinct primes, the coded numbers form a duplicate-free list. -/
theorem nodup_codes (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    ((gstates (ps.map fug) K).map (code ps)).Nodup :=
  (nodup_gstates _ K).map_on fun _ h1 _ h2 h => codes_distinct ps K hpr hnd _ _ h1 h2 h

/-- The finite Euler product at `s = 2` as a `Finset` sum of `1/m²` over the set of coded
`ps`-smooth numbers (exponents `< K`). -/
theorem euler_reindex_finset (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) :
    (ps.map fun p : ℤ => ∑ k ∈ Finset.range K, ((p : ℚ) ^ 2)⁻¹ ^ k).prod
      = ∑ m ∈ ((gstates (ps.map fug) K).map (code ps)).toFinset, ((m : ℚ) ^ 2)⁻¹ := by
  rw [List.sum_toFinset _ (nodup_codes ps K hpr hnd)]
  have h := euler_reindex ps K
  simp only [qprod_eq_prod, qsum_eq_sum, psum_eq_geom_sum, fug, qpow_eq_pow] at h
  rw [h, List.map_map]
  rfl

end TDLean.Spectral.EulerReindex
