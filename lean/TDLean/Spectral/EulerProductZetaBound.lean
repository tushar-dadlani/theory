/-
  TDLean.Spectral.EulerProductZetaBound

  ORACLE: spectral-theory/EulerProductZetaBound.v

  WHAT THE ROCQ FILE PROVES. For a list `ps` of distinct (positive) primes, the finite Euler
  product at `s = 2` is at most `ζ(2)`:
  * `euler_partial_reindex_R`: `Zpartial (map (p ↦ 1/p²) ps) N`, the product over `ps` of the
    geometric partial sums `Σ_{k≤N} p^{−2k}`, equals `Σ 1/m²` over the coded numbers
    `m = code ps ks` (`ks` ranging over `gstates`, exponents `≤ N`), as reals; this is
    `EulerReindex.euler_reindex` transported along `ℚ → ℝ`;
  * `Zpartial_le_zeta`: hence every partial product is `≤ ζ(2)` (the coded numbers are
    distinct, `RecipSquareBound.recip_sq_nodup_bound`);
  * `euler_factor_le_zeta`: so `Zfactor (map (p ↦ 1/p²) ps) = ∏_{p ∈ ps} (1 − p^{−2})^{−1} ≤ ζ(2)`
    (limit `N → ∞`, `EulerProductR.euler_product_R`, and `lim_le`).
  Helpers: `Q2R` (the cast `ℚ → ℝ`) is a ring map commuting with `qpow`, `qprod`, `qsum`,
  `psum` (`Q2R_0'`, `Q2R_1'`, `Q2R_inject_Z`, `Q2R_qpow`, `Q2R_qprod`, `Q2R_qsum`,
  `Q2R_psum_sumf`, `Q2R_recip_qpow2`); `Rlsum_seq_sumf`; `inject_Z_nonzero`,
  `qpow2_nonzero`; list `Nodup` lemmas (`NoDup_map_inj`, `nodup_flatmap_cons`,
  `gstates_nodup`); `zpow_ge_1`, `code_pos` (`1 ≤ code ps ks`), `rr_Z2Nat`; `lim_le` (a
  limit of a sequence bounded by `c` is `≤ c`); `Lpart`, `Rpart`, `codes_nat_nodup`,
  `codes_nat_pos`. All 25 results ported.

  TRANSCRIPTION. Rocq's `prime` on `Z` is `PrimeFactorizationN.ZPrime`; `Forall prime ps` is
  `∀ p ∈ ps, ZPrime p`, `NoDup` is `List.Nodup`. `proj1_sig zeta2_converges` is any `l` with
  `Tendsto zpart atTop (𝓝 l)` (limits are unique; RecipSquareBound's convention). `seq 0 n`
  is `List.range n`, `sum_f_R0 f N` is `∑ k ∈ range (N+1), f k`, `Un_cv` is `Tendsto`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Q2R` is `Rat.cast` (`Rat.castHom ℝ`); the list
  lemmas are `List.Nodup.map_on`, `List.nodup_flatMap`; `lim_le` is `le_of_tendsto'`.
  `ζ(2)` is `Re (TDLean.Zeta.zetaSeries 2)` (`euler_factor_le_zetaSeries`) and `= π²/6`
  (`BaselZeta.basel_tendsto`), so `∏_{p ∈ ps} (1 − p^{−2})^{−1} ≤ π²/6`
  (`euler_factor_le_pi_sq_div_six`); the same over any `Finset` of natural primes
  (`prod_primes_le_pi_sq_div_six`).

  FINDINGS. All true as stated. `Lpart`, `Q2R_recip_qpow2` do not need `p ≠ 0` (`ℚ`'s and
  `ℝ`'s `0⁻¹ = 0` agree under the cast); `NoDup ps` is used only from `codes_nat_nodup` on.
  Only finite products: no infinite Euler product appears. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.PrimeFactorizationN
import TDLean.Spectral.EulerReindex
import TDLean.Spectral.RecipSquareBound
import TDLean.Spectral.EulerProductR
import TDLean.Spectral.ZetaConverge
import TDLean.Spectral.BaselZeta

namespace TDLean.Spectral.EulerProductZetaBound

open Filter Topology Finset TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.EulerReindex TDLean.Spectral.RecipSquareBound TDLean.Spectral.EulerProductR
  TDLean.Spectral.ZetaConverge

/-! ## `Q2R` homomorphism helpers -/

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_0'. -/
theorem Q2R_0' : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_1'. -/
theorem Q2R_1' : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_inject_Z. -/
theorem Q2R_inject_Z (z : ℤ) : (((z : ℚ)) : ℝ) = (z : ℝ) := Rat.cast_intCast z

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_qpow. -/
theorem Q2R_qpow (x : ℚ) (k : ℕ) : ((qpow x k : ℚ) : ℝ) = (x : ℝ) ^ k := by
  rw [qpow_eq_pow, Rat.cast_pow]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_qprod. -/
theorem Q2R_qprod (l : List ℚ) : ((qprod l : ℚ) : ℝ) = (l.map (fun q : ℚ => (q : ℝ))).prod := by
  rw [qprod_eq_prod, Rat.cast_list_prod]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_qsum. -/
theorem Q2R_qsum (l : List ℚ) : ((qsum l : ℚ) : ℝ) = Rlsum (l.map (fun q : ℚ => (q : ℝ))) := by
  rw [qsum_eq_sum, Rat.cast_list_sum, Rlsum_eq_sum]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Rlsum_seq_sumf. -/
theorem Rlsum_seq_sumf (f : ℕ → ℝ) (N : ℕ) :
    Rlsum ((List.range (N + 1)).map f) = ∑ k ∈ range (N + 1), f k := by
  rw [Rlsum_eq_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : inject_Z_nonzero. -/
theorem inject_Z_nonzero (z : ℤ) (hz : z ≠ 0) : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 hz

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : qpow2_nonzero. -/
theorem qpow2_nonzero (x : ℚ) (hx : x ≠ 0) : qpow x 2 ≠ 0 := by
  rw [qpow_eq_pow]; exact pow_ne_zero 2 hx

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_recip_qpow2.
    (The hypothesis `z ≠ 0` is unnecessary; see `Q2R_recip_qpow2_all`.) -/
theorem Q2R_recip_qpow2 (z : ℤ) (_hz : z ≠ 0) :
    (((qpow (z : ℚ) 2)⁻¹ : ℚ) : ℝ) = ((z : ℝ) ^ 2)⁻¹ := by
  rw [Rat.cast_inv, Q2R_qpow, Q2R_inject_Z]

/-- `Q2R_recip_qpow2` without the hypothesis. -/
theorem Q2R_recip_qpow2_all (z : ℤ) : (((qpow (z : ℚ) 2)⁻¹ : ℚ) : ℝ) = ((z : ℝ) ^ 2)⁻¹ := by
  rw [Rat.cast_inv, Q2R_qpow, Q2R_inject_Z]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Q2R_psum_sumf. -/
theorem Q2R_psum_sumf (x : ℚ) (N : ℕ) :
    ((psum x (N + 1) : ℚ) : ℝ) = ∑ k ∈ range (N + 1), (x : ℝ) ^ k := by
  rw [psum_eq_geom_sum]; push_cast; rfl

/-! ## `NoDup` of the occupation-state enumeration -/

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : NoDup_map_inj. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on fun x hx y hy h => hinj x y hx hy h

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : nodup_flatmap_cons. -/
theorem nodup_flatmap_cons (L : List (List ℕ)) (ks : List ℕ) (hks : ks.Nodup) (hL : L.Nodup) :
    (ks.flatMap fun k => L.map (List.cons k)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => hL.map List.cons_injective, ?_⟩
  refine hks.pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨l1, _, rfl⟩ ⟨l2, _, h⟩
  exact hab (List.cons.inj h).1.symm

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : gstates_nodup. -/
theorem gstates_nodup (xs : List ℚ) (K : ℕ) : (gstates xs K).Nodup := nodup_gstates xs K

/-! ## Positivity of the coded numbers -/

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : zpow_ge_1. -/
theorem zpow_ge_1 (p : ℤ) (k : ℕ) (hp : 1 ≤ p) : 1 ≤ p ^ k := one_le_pow₀ hp

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : code_pos. -/
theorem code_pos (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p) : 1 ≤ code ps ks := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih =>
    cases ks with
    | nil => simp
    | cons k ks =>
      rw [code_cons]
      have hp := (hpr p (by simp)).one_lt
      have h1 := zpow_ge_1 p k hp.le
      have h2 := ih ks fun q hq => hpr q (by simp [hq])
      nlinarith

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : rr_Z2Nat. -/
theorem rr_Z2Nat (c : ℤ) (hc : 0 ≤ c) : rr c.toNat = ((c : ℝ) ^ 2)⁻¹ := by
  rw [rr]; congr 2; exact_mod_cast Int.toNat_of_nonneg hc

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : lim_le.
    A limit of a sequence bounded above by `c` is `≤ c`. -/
theorem lim_le (Un : ℕ → ℝ) (l c : ℝ) (hcv : Tendsto Un atTop (𝓝 l)) (hb : ∀ n, Un n ≤ c) :
    l ≤ c :=
  le_of_tendsto' hcv hb

/-! ## The bridge, for a list `ps` of distinct primes -/

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Lpart.
    The real partial Euler product is the cast of the rational one (no hypothesis needed). -/
theorem Lpart (ps : List ℤ) (N : ℕ) :
    Zpartial (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) N
      = ((qprod (ps.map fun p => psum (fug p) (N + 1)) : ℚ) : ℝ) := by
  rw [Zpartial, Q2R_qprod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, Q2R_psum_sumf, fug, Q2R_recip_qpow2_all]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Rpart. -/
theorem Rpart (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (N : ℕ) :
    ((qsum ((gstates (ps.map fug) (N + 1)).map
        fun ks => (qpow ((code ps ks : ℤ) : ℚ) 2)⁻¹) : ℚ) : ℝ)
      = Rlsum (((gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat).map rr) := by
  rw [Q2R_qsum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun ks _ => ?_
  simp only [Function.comp_apply, Q2R_recip_qpow2_all]
  rw [rr_Z2Nat _ (by linarith [code_pos ps ks hpr])]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : euler_partial_reindex_R.
    The real partial Euler product at `s = 2` is `Σ 1/m²` over the coded numbers. -/
theorem euler_partial_reindex_R (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (N : ℕ) :
    Zpartial (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) N
      = Rlsum (((gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat).map rr) := by
  rw [Lpart, euler_reindex ps (N + 1), Rpart ps hpr]

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : codes_nat_nodup. -/
theorem codes_nat_nodup (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) (N : ℕ) :
    ((gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat).Nodup := by
  refine NoDup_map_inj _ _ (fun ks ks' hks hks' h => ?_) (gstates_nodup _ _)
  have h1 := code_pos ps ks hpr
  have h2 := code_pos ps ks' hpr
  have hc : code ps ks = code ps ks' := by omega
  exact codes_distinct ps (N + 1) hpr hnd ks ks' hks hks' hc

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : codes_nat_pos. -/
theorem codes_nat_pos (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (N m : ℕ)
    (hm : m ∈ (gstates (ps.map fug) (N + 1)).map fun ks => (code ps ks).toNat) : 1 ≤ m := by
  obtain ⟨ks, _, rfl⟩ := List.mem_map.1 hm
  have := code_pos ps ks hpr
  omega

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : Zpartial_le_zeta.
    Every partial Euler product is `≤ ζ(2)` (any limit `l` of `zpart`). -/
theorem Zpartial_le_zeta (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup)
    {l : ℝ} (hl : Tendsto zpart atTop (𝓝 l)) (N : ℕ) :
    Zpartial (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) N ≤ l := by
  rw [euler_partial_reindex_R ps hpr]
  exact recip_sq_nodup_bound hl _ (codes_nat_nodup ps hpr hnd N) (codes_nat_pos ps hpr N)

/-- ORACLE: spectral-theory/EulerProductZetaBound.v : euler_factor_le_zeta.
    For distinct primes `ps`: `∏_{p ∈ ps} (1 − p^{−2})^{−1} ≤ ζ(2)`. -/
theorem euler_factor_le_zeta (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup)
    {l : ℝ} (hl : Tendsto zpart atTop (𝓝 l)) :
    Zfactor (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) ≤ l := by
  refine lim_le _ _ _ (euler_product_R _ fun y hy => ?_) (Zpartial_le_zeta ps hpr hnd hl)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpr p hp).one_lt
  have hpos : 0 < ((p : ℝ) ^ 2)⁻¹ := by positivity
  rw [abs_of_pos hpos]
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-! ## `ζ(2)` named: the repository's `zetaSeries 2` and `π²/6` -/

/-- The bound against the repository's from-scratch `ζ(2) = Re (zetaSeries 2)`. -/
theorem euler_factor_le_zetaSeries (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    Zfactor (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) ≤ (TDLean.Zeta.zetaSeries 2).re :=
  euler_factor_le_zeta ps hpr hnd zpart_tendsto_zetaSeries_two

/-- `∏_{p ∈ ps} (1 − p^{−2})^{−1} ≤ π²/6` (Basel, `BaselZeta.basel_tendsto`). -/
theorem euler_factor_le_pi_sq_div_six (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) :
    Zfactor (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) ≤ Real.pi ^ 2 / 6 :=
  euler_factor_le_zeta ps hpr hnd BaselZeta.basel_tendsto

/-- Over any finite set `S` of natural primes: `∏_{p ∈ S} (1 − 1/p²)⁻¹ ≤ π²/6`. -/
theorem prod_primes_le_pi_sq_div_six (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ≤ Real.pi ^ 2 / 6 := by
  have hpr : ∀ q ∈ S.toList.map (fun n : ℕ => (n : ℤ)), ZPrime q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨Nat.prime_iff_prime_int.1 (hS p (Finset.mem_toList.1 hp)), by
      exact_mod_cast (hS p (Finset.mem_toList.1 hp)).pos⟩
  have hnd : (S.toList.map (fun n : ℕ => (n : ℤ))).Nodup :=
    S.nodup_toList.map Nat.cast_injective
  have h := euler_factor_le_pi_sq_div_six _ hpr hnd
  rw [Zfactor, List.map_map, List.map_map] at h
  rw [← Finset.prod_map_toList]
  convert h using 3

end TDLean.Spectral.EulerProductZetaBound
