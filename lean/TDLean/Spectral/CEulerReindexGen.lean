/-
  TDLean.Spectral.CEulerReindexGen

  ORACLE: spectral-theory/CEulerReindexGen.v

  WHAT IS PROVED. All three Rocq results. For any `F : ℤ → ℂ` with `F 1 = 1` and
  `F (u v) = F u · F v` for `u, v > 0` (Rocq's section hypotheses `F1`, `Fmul`, here explicit
  arguments):
  * `F_pow_gen`: `F (c^k) = (F c)^k` for `c > 0`;
  * `Cweight_gen`: the weight of the modes `F p` at `ks` is `F (code ps ks)`;
  * `Ceuler_reindex_gen`: the finite reindex
    `∏_{p ∈ ps} Σ_{k<K} (F p)^k = Σ_{ks ∈ gstates} F (code ps ks)` for positive primes `ps`.

  TRANSCRIPTION. As in `CEulerFactorSmooth`: `Cwprod`/`Cwsum` are `DirichletLEuler`'s
  (= `List.prod`/`List.sum`), `Csum f K = ∑ k ∈ range K`, `Cpow` is `^`, `Forall prime ps` is
  `∀ p ∈ ps, ZPrime p`, `code`, `fug`, `gstates` are the ported ones.

  BEYOND ROCQ.
  * `Ceuler_reindex_gen_finset`: for DISTINCT primes, the right side is the `Finset` sum of
    `F m` over the coded (`ps`-smooth, exponents `< K`) numbers.
  * `Ceuler_reindex_fin_of_gen`: `F p = p^{−s}` recovers `CEulerFactorSmooth.Ceuler_reindex_fin`.
  * `Ceuler_reindex_mulChar`: the twist the Rocq header announces, for a mathlib Dirichlet
    character `χ : MulChar (ZMod N) ℂ` and `F m = χ(m) · m^{−s}` (mathlib `cpow`):
    `∏_{p} Σ_{k<K} (χ(p) p^{−s})^k = Σ_{m ∈ S} χ(m) m^{−s}`.

  FINDINGS. All true as stated; nothing vacuous (`F m = m^{−s}` satisfies the hypotheses).
  Only positivity of the arguments of `Fmul` is used, so `F` need not be multiplicative on `ℤ`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEulerFactorSmooth

namespace TDLean.Spectral.CEulerReindexGen

open Complex Finset
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.CPowMul (Cpw_one Cpw_base_mul)
open TDLean.Spectral.DirichletLEuler (Cwsum Cwprod Cweight euler_product_C Cwsum_eq_sum
  Cwprod_eq_prod)
open TDLean.Spectral.PrimonGas (gstates)
open TDLean.Spectral.PrimeFactorizationN (ZPrime code)
open TDLean.Spectral.EulerReindex (fug gstates_length nodup_codes)
open TDLean.Spectral.CEulerFactorSmooth (statesC_eq_gstates)

section Gen

variable (F : ℤ → ℂ) (F1 : F 1 = 1) (Fmul : ∀ u v : ℤ, 0 < u → 0 < v → F (u * v) = F u * F v)

include F1 Fmul in
/-- ORACLE: spectral-theory/CEulerReindexGen.v : F_pow_gen.
Complete multiplicativity gives `F (c^k) = (F c)^k` for `c > 0`. -/
theorem F_pow_gen (c : ℤ) (k : ℕ) (hc : 0 < c) : F (c ^ k) = F c ^ k := by
  induction k with
  | zero => simpa using F1
  | succ k ih =>
    rw [pow_succ', Fmul c (c ^ k) hc (pow_pos hc k), ih, pow_succ']

include F1 Fmul in
/-- ORACLE: spectral-theory/CEulerReindexGen.v : Cweight_gen.
The weight of the `F`-fugacities is `F` of the coded number. -/
theorem Cweight_gen (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hlen : ps.length = ks.length) : Cweight (ps.map F) ks = F (code ps ks) := by
  induction ps generalizing ks with
  | nil =>
    cases ks with
    | nil => simp [Cweight, F1]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      have hp := (hpr p List.mem_cons_self).one_lt
      have hpr' : ∀ q ∈ ps, ZPrime q := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hc : 0 < code ps ks := by
        have := EulerProductZetaBound.code_pos ps ks hpr'; omega
      rw [List.map_cons, Cweight, ih ks hpr' (by simpa using hlen),
        PrimeFactorizationN.code_cons, Fmul _ _ (pow_pos (by omega) k) hc,
        F_pow_gen F F1 Fmul p k (by omega)]

include F1 Fmul in
/-- ORACLE: spectral-theory/CEulerReindexGen.v : Ceuler_reindex_gen.
**The finite reindex for a completely multiplicative `F`**:
`∏_{p ∈ ps} Σ_{k<K} (F p)^k = Σ_{ks ∈ gstates} F (code ps ks)`. -/
theorem Ceuler_reindex_gen (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p) :
    Cwprod (ps.map fun p => ∑ k ∈ range K, F p ^ k)
      = Cwsum ((gstates (ps.map fug) K).map fun ks => F (code ps ks)) := by
  have h := euler_product_C (ps.map F) K
  rw [List.map_map] at h
  rw [show (fun p : ℤ => ∑ k ∈ range K, F p ^ k) = (fun x => ∑ k ∈ range K, x ^ k) ∘ F
      from rfl, ← h, statesC_eq_gstates _ (ps.map fug) K (by simp)]
  congr 1
  refine List.map_congr_left fun ks hks => ?_
  refine Cweight_gen F F1 Fmul ps ks hpr ?_
  have := gstates_length _ K ks hks
  rw [List.length_map] at this
  exact this.symm

include F1 Fmul in
/-- **Finset form** (beyond Rocq): for distinct positive primes,
`∏_{p ∈ ps} Σ_{k<K} (F p)^k = Σ_{m ∈ S} F m` over the set `S` of coded numbers. -/
theorem Ceuler_reindex_gen_finset (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) :
    (ps.map fun p => ∑ k ∈ range K, F p ^ k).prod
      = ∑ m ∈ ((gstates (ps.map fug) K).map (code ps)).toFinset, F m := by
  rw [List.sum_toFinset _ (nodup_codes ps K hpr hnd), ← Cwprod_eq_prod,
    Ceuler_reindex_gen F F1 Fmul ps K hpr, Cwsum_eq_sum, List.map_map]
  rfl

end Gen

/-- `F m = m^{−s}` (Rocq `Cpw`) satisfies the hypotheses: `Cpw 1 w = 1`. -/
theorem Cpw_F1 (s : ℂ) : Cpw ((1 : ℤ) : ℝ) (-s) = 1 := by
  rw [Int.cast_one]; exact Cpw_one _

/-- `F m = m^{−s}` (Rocq `Cpw`) is multiplicative on positive integers. -/
theorem Cpw_Fmul (s : ℂ) (u v : ℤ) (hu : 0 < u) (hv : 0 < v) :
    Cpw ((u * v : ℤ) : ℝ) (-s) = Cpw (u : ℝ) (-s) * Cpw (v : ℝ) (-s) := by
  rw [Int.cast_mul]
  exact Cpw_base_mul _ _ _ (by exact_mod_cast hu) (by exact_mod_cast hv)

/-- The instance `F p = p^{−s}` is exactly `CEulerFactorSmooth.Ceuler_reindex_fin`. -/
theorem Ceuler_reindex_fin_of_gen (s : ℂ) (ps : List ℤ) (K : ℕ) (hpr : ∀ p ∈ ps, ZPrime p) :
    Cwprod (ps.map fun p : ℤ => ∑ k ∈ range K, Cpw (p : ℝ) (-s) ^ k)
      = Cwsum ((gstates (ps.map fug) K).map fun ks => Cpw ((code ps ks : ℤ) : ℝ) (-s)) :=
  Ceuler_reindex_gen (fun m : ℤ => Cpw (m : ℝ) (-s)) (Cpw_F1 s) (Cpw_Fmul s) ps K hpr

/-- The Dirichlet twist with a mathlib character: `F m = χ(m) · m^{−s}` (mathlib `cpow`). -/
noncomputable def twist {N : ℕ} (χ : MulChar (ZMod N) ℂ) (s : ℂ) (m : ℤ) : ℂ :=
  χ (m : ZMod N) * (m : ℂ) ^ (-s)

theorem twist_one {N : ℕ} (χ : MulChar (ZMod N) ℂ) (s : ℂ) : twist χ s 1 = 1 := by
  simp [twist]

theorem twist_mul {N : ℕ} (χ : MulChar (ZMod N) ℂ) (s : ℂ) (u v : ℤ) (hu : 0 < u)
    (hv : 0 < v) : twist χ s (u * v) = twist χ s u * twist χ s v := by
  have hu' : ((u : ℝ) : ℂ) = (u : ℂ) := by push_cast; rfl
  have hv' : ((v : ℝ) : ℂ) = (v : ℂ) := by push_cast; rfl
  have hcp : ((u * v : ℤ) : ℂ) ^ (-s) = (u : ℂ) ^ (-s) * (v : ℂ) ^ (-s) := by
    rw [Int.cast_mul, ← hu', ← hv']
    exact Complex.mul_cpow_ofReal_nonneg (by exact_mod_cast hu.le) (by exact_mod_cast hv.le) _
  simp only [twist, Int.cast_mul, map_mul] at hcp ⊢
  rw [hcp]; ring

/-- **The Dirichlet `L`-twist of the finite Euler reindex** (beyond Rocq): for a mathlib
character `χ` mod `N` and distinct positive primes `ps`,
`∏_{p ∈ ps} Σ_{k<K} (χ(p) p^{−s})^k = Σ_{m ∈ S} χ(m) m^{−s}`. -/
theorem Ceuler_reindex_mulChar {N : ℕ} (χ : MulChar (ZMod N) ℂ) (s : ℂ) (ps : List ℤ) (K : ℕ)
    (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    (ps.map fun p : ℤ => ∑ k ∈ range K, (χ (p : ZMod N) * (p : ℂ) ^ (-s)) ^ k).prod
      = ∑ m ∈ ((gstates (ps.map fug) K).map (code ps)).toFinset,
          χ (m : ZMod N) * (m : ℂ) ^ (-s) :=
  Ceuler_reindex_gen_finset (twist χ s) (twist_one χ s) (twist_mul χ s) ps K hpr hnd

end TDLean.Spectral.CEulerReindexGen
