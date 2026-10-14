/-
  TDLean.Spectral.EulerReindexR

  ORACLE: spectral-theory/EulerReindexR.v

  WHAT IS PROVED. The distributive reindex of the finite Euler product directly over ℝ, for a
  general real exponent `s`:
  * `R_euler_prod`: the sum over occupation states `gstates qs K` of the real Boltzmann weight
    `Rweight xs ks = ∏ xᵢ^{kᵢ}` is `∏_{x ∈ xs} Σ_{k<K} x^k` (the `ℝ` transcription of
    `PrimonGas.euler_product`; `qs` only fixes the length), through `Rinner_factor` and the
    list-sum helpers `Rlsum_map_scale_l/_r`, `Rlsum_map_ext`, `Rlsum_map_flat_map`;
  * `Rweight_code`: with fugacities `p^{−s}` the weight of `ks` is `(code ps ks)^{−s}`;
  * `z_Z2Nat`: `z s c = c^{−s}` for an integer `c ≥ 1` (`Ell2Zeta.z`);
  * `euler_partial_reindex_Rs`: `∏_{p ∈ ps} Σ_{k≤N} p^{−sk} = Σ_{ks} z s (code ps ks)`.
  All 9 Rocq results are ported (and the definition `Rweight`).

  TRANSCRIPTION. Rocq `prime` on `Z` is `PrimeFactorizationN.ZPrime`; `Rpower (IZR p) (−s)` is
  `(p : ℝ) ^ (−s)` (rpow; `CoqReals.Rpower_eq_rpow`, `p > 0`); `fold_right Rmult 1` is
  `List.prod`; `seq 0 K` is `List.range K`; `Rlsum` is `RecipSquareBound.Rlsum` (= `List.sum`).

  MATHLIB IDENTIFICATIONS. `R_euler_prod` is the distributive law `Finset.prod_univ_sum`
  (see `PrimonGas.euler_product_comm`, any commutative semiring); `Zpartial` tends to
  `Zfactor = ∏ (1 − p^{−s})⁻¹` (`EulerProductR.euler_product_R`). Beyond Rocq ("ready to
  squeeze"): for distinct primes and `s > 1` the reindex gives the general-`s` upper bound
  `∏_{p ∈ ps} (1 − p^{−s})⁻¹ ≤ Σ_n n^{−s}` (`euler_factor_le_tsum_z`), equal to `Re ζ(s)` of
  the repository's `TDLean.Zeta.zetaSeries` (`euler_factor_le_zetaSeries`).

  FINDINGS. All true as stated; `R_euler_prod` needs no relation between `xrs` and `qs` beyond
  equal length, and `Rlsum_map_*` are list identities. The Rocq file imports `CZetaTerm2` but
  uses nothing from it. Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerProductZetaBound
import TDLean.Spectral.Ell2ZetaConverge

namespace TDLean.Spectral.EulerReindexR

open Filter Topology Finset TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.EulerReindex TDLean.Spectral.RecipSquareBound TDLean.Spectral.EulerProductR
  TDLean.Spectral.EulerProductZetaBound TDLean.Spectral.Ell2Zeta

/-- Rocq `Rweight xs ks = ∏ xᵢ^{kᵢ}` over the paired lists. -/
def Rweight : List ℝ → List ℕ → ℝ
  | x :: xs', k :: ks' => x ^ k * Rweight xs' ks'
  | _, _ => 1

/-- ORACLE: spectral-theory/EulerReindexR.v : Rlsum_map_scale_l. -/
theorem Rlsum_map_scale_l {A : Type*} (c : ℝ) (f : A → ℝ) (l : List A) :
    Rlsum (l.map fun a => c * f a) = c * Rlsum (l.map f) := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/EulerReindexR.v : Rlsum_map_scale_r. -/
theorem Rlsum_map_scale_r {A : Type*} (c : ℝ) (f : A → ℝ) (l : List A) :
    Rlsum (l.map fun a => f a * c) = Rlsum (l.map f) * c := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/EulerReindexR.v : Rlsum_map_ext. -/
theorem Rlsum_map_ext {A : Type*} (f g : A → ℝ) (l : List A) (H : ∀ a, f a = g a) :
    Rlsum (l.map f) = Rlsum (l.map g) := by
  rw [funext H]

/-- ORACLE: spectral-theory/EulerReindexR.v : Rlsum_map_flat_map. -/
theorem Rlsum_map_flat_map {A B : Type*} (g : B → ℝ) (h : A → List B) (L : List A) :
    Rlsum ((L.flatMap h).map g) = Rlsum (L.map fun a => Rlsum ((h a).map g)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, Rlsum_app, List.map_cons, Rlsum_cons, ih]

/-- ORACLE: spectral-theory/EulerReindexR.v : Rinner_factor. -/
theorem Rinner_factor (x : ℝ) (xs' : List ℝ) (k : ℕ) (L : List (List ℕ)) :
    Rlsum ((L.map (List.cons k)).map (Rweight (x :: xs')))
      = x ^ k * Rlsum (L.map (Rweight xs')) := by
  rw [List.map_map, ← Rlsum_map_scale_l]
  rfl

/-- ORACLE: spectral-theory/EulerReindexR.v : R_euler_prod.
`Σ_{ks} ∏ xᵢ^{kᵢ} = ∏ᵢ Σ_{k<K} xᵢ^k` over the occupation states. -/
theorem R_euler_prod (xrs : List ℝ) (qs : List ℚ) (K : ℕ) (hlen : xrs.length = qs.length) :
    Rlsum ((gstates qs K).map (Rweight xrs))
      = (xrs.map fun x => Rlsum ((List.range K).map fun k => x ^ k)).prod := by
  induction xrs generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [gstates, Rweight, Rlsum]
    | cons q qs => simp at hlen
  | cons x xrs' ih =>
    cases qs with
    | nil => simp at hlen
    | cons q qs' =>
      simp only [gstates]
      rw [Rlsum_map_flat_map,
        Rlsum_map_ext _ _ _ (fun k => Rinner_factor x xrs' k (gstates qs' K)),
        Rlsum_map_scale_r, ih qs' (by simpa using hlen), List.map_cons, List.prod_cons]

/-- ORACLE: spectral-theory/EulerReindexR.v : Rweight_code.
With fugacities `p^{−s}`, the weight of `ks` is `(code ps ks)^{−s}`. -/
theorem Rweight_code (s : ℝ) (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hlen : ps.length = ks.length) :
    Rweight (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) ks = ((code ps ks : ℤ) : ℝ) ^ (-s) := by
  induction ps generalizing ks with
  | nil =>
    cases ks with
    | nil => simp [Rweight]
    | cons k ks => simp at hlen
  | cons p ps' ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast (hpr p (by simp)).2.le
      have hc0 : (0 : ℝ) ≤ (code ps' ks' : ℤ) := by
        have := code_pos ps' ks' fun q hq => hpr q (by simp [hq]); exact_mod_cast (by omega)
      simp only [List.map_cons, Rweight, code_cons]
      rw [ih ks' (fun q hq => hpr q (by simp [hq])) (by simpa using hlen), Int.cast_mul,
        Int.cast_pow, Real.mul_rpow (pow_nonneg hp0 k) hc0, ← Real.rpow_mul_natCast hp0,
        ← Real.rpow_natCast_mul hp0, mul_comm (-s)]

/-- ORACLE: spectral-theory/EulerReindexR.v : z_Z2Nat. -/
theorem z_Z2Nat (s : ℝ) (c : ℤ) (hc : 1 ≤ c) : z s c.toNat = (c : ℝ) ^ (-s) := by
  rw [z, if_neg (by omega)]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (by omega)

/-- ORACLE: spectral-theory/EulerReindexR.v : euler_partial_reindex_Rs.
The finite Euler partial product at exponent `s` is `Σ z s m` over the coded numbers. -/
theorem euler_partial_reindex_Rs (s : ℝ) (ps : List ℤ) (N : ℕ) (hpr : ∀ p ∈ ps, ZPrime p) :
    Zpartial (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) N
      = Rlsum ((gstates (ps.map fug) (N + 1)).map fun ks => z s (code ps ks).toNat) := by
  have HZ : Zpartial (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) N
      = ((ps.map fun p : ℤ => (p : ℝ) ^ (-s)).map
          fun x => Rlsum ((List.range (N + 1)).map fun k => x ^ k)).prod := by
    unfold Zpartial
    congr 1
  rw [HZ, ← R_euler_prod _ (ps.map fug) (N + 1) (by simp)]
  congr 1
  refine List.map_congr_left fun ks hks => ?_
  have hlen : ks.length = ps.length := by
    rw [← List.length_map (f := fug)]; exact gstates_length _ _ ks hks
  rw [Rweight_code s ps ks hpr hlen.symm, z_Z2Nat s _ (code_pos ps ks hpr)]

/-! ## Beyond Rocq: the general-`s` upper bound -/

/-- For distinct primes and `s > 1`, `∏_{p ∈ ps} (1 − p^{−s})⁻¹ ≤ Σ_n n^{−s}`. -/
theorem euler_factor_le_tsum_z (s : ℝ) (hs : 1 < s) (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) :
    Zfactor (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) ≤ ∑' n, z s n := by
  have hsum := (Ell2ZetaConverge.summable_z_iff s).2 hs
  refine le_of_tendsto' (euler_product_R _ fun y hy => ?_) fun N => ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hpr p hp).one_lt
    rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  · rw [euler_partial_reindex_Rs s ps N hpr]
    set L := (gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat
    have hL : L.Nodup := codes_nat_nodup ps hpr hnd N
    have e : Rlsum ((gstates (ps.map fug) (N + 1)).map fun ks => z s (code ps ks).toNat)
        = ∑ m ∈ L.toFinset, z s m := by
      rw [Rlsum_eq_sum, List.sum_toFinset _ hL, List.map_map]; rfl
    rw [e]
    exact hsum.sum_le_tsum _ fun i _ => Ell2ZetaConverge.z_nonneg s i

/-- The same bound against the repository's from-scratch `ζ(s)`: `≤ Re (zetaSeries s)`. -/
theorem euler_factor_le_zetaSeries (s : ℝ) (hs : 1 < s) (ps : List ℤ)
    (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    Zfactor (ps.map fun p : ℤ => (p : ℝ) ^ (-s)) ≤ (TDLean.Zeta.zetaSeries s).re := by
  have hsum := (Ell2ZetaConverge.summable_z_iff s).2 hs
  have h1 := Ell2ZetaConverge.zeta_partition_tendsto hs
  have h2 : Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 (∑' n, z s n)) :=
    (Ell2.tendsto_range_succ_of_summable hsum).congr fun N => by
      rw [zeta_partition, dzeta, sum_Icc_eq_sum_range _ (by simp [z])]
  rw [tendsto_nhds_unique h1 h2]
  exact euler_factor_le_tsum_z s hs ps hpr hnd

end TDLean.Spectral.EulerReindexR
