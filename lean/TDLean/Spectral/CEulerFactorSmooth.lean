/-
  TDLean.Spectral.CEulerFactorSmooth

  ORACLE: spectral-theory/CEulerFactorSmooth.v

  WHAT IS PROVED. All three Rocq results: the occupation enumerations `statesC` (over `ℂ`) and
  `PrimonGas.gstates` (over `ℚ`) agree when the lists have equal length
  (`statesC_eq_gstates`); for positive primes `ps` the complex weight of the modes
  `p^{−s}` is `(code ps ks)^{−s}` (`Cweight_code`); hence the FINITE complex Euler reindex
  `∏_{p ∈ ps} Σ_{k<K} (p^{−s})^k = Σ_{ks ∈ gstates} (code ps ks)^{−s}` (`Ceuler_reindex_fin`),
  for every `s ∈ ℂ` and every `K`.

  TRANSCRIPTION. `Cpw c w` is `CexpFull.Cpw` (`= (c : ℂ) ^ w` for `c > 0`,
  `CexpFull.Cpw_eq_cpow`); `IZR p` is `((p : ℤ) : ℝ)`; `Csum f K` is `∑ k ∈ range K`;
  `Cwprod`/`Cwsum` are `List.prod`/`List.sum` (`DirichletLEuler.Cwprod_eq_prod`);
  `Forall prime ps` is `∀ p ∈ ps, ZPrime p`; `fug`, `code` as in `EulerReindex`,
  `PrimeFactorizationN`.

  MATHLIB FORM (beyond Rocq). With mathlib's `cpow` and, for DISTINCT primes, as a `Finset`
  sum over the set `S` of coded numbers (the `ps`-smooth numbers with exponents `< K`):
  `∏_{p ∈ ps} Σ_{k<K} (p^{−s})^k = Σ_{m ∈ S} m^{−s}` (`euler_reindex_cpow_finset`); the
  complex analogue of `EulerReindex.euler_reindex_finset` (`s = 2` over `ℚ`).

  FINDINGS. All true as stated; nothing vacuous. Distinctness of `ps` is not needed for the
  Rocq identity (only for the `Finset` form). Nothing here is an infinite product or concerns
  `ζ(s)`; the trailer's "smooth" means `ps`-smooth with bounded exponents.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletLEuler
import TDLean.Spectral.CPowMul
import TDLean.Spectral.EulerReindex
import TDLean.Spectral.EulerProductZetaBound

namespace TDLean.Spectral.CEulerFactorSmooth

open Complex Finset
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.CPowMul (Cpw_one Cpw_base_mul Cpw_base_pow)
open TDLean.Spectral.DirichletLEuler (Cwsum Cwprod Cweight statesC euler_product_C
  Cwsum_eq_sum Cwprod_eq_prod)
open TDLean.Spectral.PrimonGas (gstates)
open TDLean.Spectral.PrimeFactorizationN (ZPrime code)
open TDLean.Spectral.EulerReindex (fug gstates_length nodup_codes)

/-- ORACLE: spectral-theory/CEulerFactorSmooth.v : statesC_eq_gstates. -/
theorem statesC_eq_gstates (xs : List ℂ) (ys : List ℚ) (K : ℕ) (h : xs.length = ys.length) :
    statesC xs K = gstates ys K := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => rw [statesC, gstates, ih ys (by simpa using h)]

/-- ORACLE: spectral-theory/CEulerFactorSmooth.v : Cweight_code.
The complex weight of the modes `p^{−s}` is `(code ps ks)^{−s}`. -/
theorem Cweight_code (s : ℂ) (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hlen : ps.length = ks.length) :
    Cweight (ps.map fun p : ℤ => Cpw (p : ℝ) (-s)) ks = Cpw ((code ps ks : ℤ) : ℝ) (-s) := by
  induction ps generalizing ks with
  | nil =>
    cases ks with
    | nil => simp [Cweight, Cpw_one]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      have hp := (hpr p List.mem_cons_self).one_lt
      have hpr' : ∀ q ∈ ps, ZPrime q := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : (0 : ℤ) < p)
      have hc0 : (0 : ℝ) < (code ps ks : ℤ) := by
        exact_mod_cast (by have := EulerProductZetaBound.code_pos ps ks hpr'; omega)
      rw [List.map_cons, Cweight, ih ks hpr' (by simpa using hlen), PrimeFactorizationN.code_cons,
        Int.cast_mul, Int.cast_pow, Cpw_base_mul _ _ _ (pow_pos hp0 k) hc0, Cpw_base_pow _ _ _ hp0]

/-- ORACLE: spectral-theory/CEulerFactorSmooth.v : Ceuler_reindex_fin.
**The finite complex Euler reindex**: `∏_{p} Σ_{k<K} (p^{−s})^k = Σ_{ks} (code ps ks)^{−s}`. -/
theorem Ceuler_reindex_fin (s : ℂ) (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p) :
    Cwprod (ps.map fun p : ℤ => ∑ k ∈ range K, Cpw (p : ℝ) (-s) ^ k)
      = Cwsum ((gstates (ps.map fug) K).map fun ks => Cpw ((code ps ks : ℤ) : ℝ) (-s)) := by
  have h := euler_product_C (ps.map fun p : ℤ => Cpw (p : ℝ) (-s)) K
  rw [List.map_map] at h
  rw [show (fun p : ℤ => ∑ k ∈ range K, Cpw (p : ℝ) (-s) ^ k)
      = (fun x => ∑ k ∈ range K, x ^ k) ∘ fun p : ℤ => Cpw (p : ℝ) (-s) from rfl,
    ← h, statesC_eq_gstates _ (ps.map fug) K (by simp)]
  congr 1
  refine List.map_congr_left fun ks hks => ?_
  refine Cweight_code s ps ks hpr ?_
  have := gstates_length _ K ks hks
  rw [List.length_map] at this
  exact this.symm

/-- **Mathlib form**: for distinct positive primes, `∏_{p ∈ ps} Σ_{k<K} (p^{−s})^k` is the sum of
`m^{−s}` over the set of coded `ps`-smooth numbers `m` (exponents `< K`). -/
theorem euler_reindex_cpow_finset (s : ℂ) (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) :
    (ps.map fun p : ℤ => ∑ k ∈ range K, ((p : ℂ) ^ (-s)) ^ k).prod
      = ∑ m ∈ ((gstates (ps.map fug) K).map (code ps)).toFinset, (m : ℂ) ^ (-s) := by
  rw [List.sum_toFinset _ (nodup_codes ps K hpr hnd)]
  have h := Ceuler_reindex_fin s ps K hpr
  rw [Cwprod_eq_prod, Cwsum_eq_sum] at h
  have e1 : ∀ p ∈ ps, ∑ k ∈ range K, Cpw (p : ℝ) (-s) ^ k
      = ∑ k ∈ range K, ((p : ℂ) ^ (-s)) ^ k := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := (hpr p hp).one_lt; omega : (0 : ℤ) < p)
    rw [Cpw_eq_cpow hp0]; push_cast; rfl
  rw [List.map_congr_left e1] at h
  rw [h, List.map_map]
  congr 1
  refine List.map_congr_left fun ks _ => ?_
  have hc0 : (0 : ℝ) < (code ps ks : ℤ) := by
    exact_mod_cast (by have := EulerProductZetaBound.code_pos ps ks hpr; omega)
  simp only [Function.comp, Cpw_eq_cpow hc0]
  push_cast; rfl

end TDLean.Spectral.CEulerFactorSmooth
