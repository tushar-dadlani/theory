/-
  TDLean.Spectral.ZetaMaster

  ORACLE: spectral-theory/ZetaMaster.v

  WHAT IS PROVED. One theorem, `zeta_arc`: the conjunction of eight results already proved
  elsewhere, stated relative to the limit `Lz` of the partial sums `zpart N = Σ_{k≤N} 1/(k+1)²`
  (Rocq `proj1_sig zeta2_converges`; Lean `Classical.choose zeta2_converges`, which is
  `ZetaSquareAnalytic.Lz`). Exactly:
  (I)   `zpart → Lz`                                        (`ZetaConverge.zeta2_converges`);
  (II)  `Σ_{m∈L} 1/m² ≤ Lz` for duplicate-free lists of positive integers
                                                   (`RecipSquareBound.recip_sq_nodup_bound`);
  (III) `∏_{p≤N+1 prime} (1 − p^{−2})⁻¹ → Lz`        (`EulerProductZeta.euler_product_zeta2`),
        and `∏_{p∈ps} (1 − p^{−2})⁻¹ ≤ Lz` for distinct primes
                                               (`EulerProductZetaBound.euler_factor_le_zeta`);
  (IV)  CONDITIONAL: for any reals `P i ≥ i + 2`, if every `EP P n = ∏_{i<n} (1 − P_i^{−2})⁻¹`
        is `≤ Lz` and the `EP P n` eventually dominate every `zpart N`, then `EP P → Lz`
                                                        (`PrimorialZeta.tower_is_zeta2`);
  (V)   `Spart → Lz²`, `Spart N = Dpart N`, `Dpart N = Σ_{n≤N} τ(n)/n² → Lz²`
                                                                     (`ZetaSquareAnalytic`).
  The one Rocq result is ported, assembled from the Lean counterparts of those theorems.

  WHAT IS NOT THERE. Nothing about ζ off `s = 2`, nothing about zeros, no functional equation:
  the "analytic ζ" of the header is the value `ζ(2)` and the Dirichlet series of `τ` at `2`.
  Movement IV is a convergence principle with hypotheses, not a statement about primes; Rocq
  never instantiates it with the primes in this file.

  REPOSITORY / MATHLIB IDENTIFICATIONS (beyond Rocq; the Rocq header puts the value out of
  scope). `Lz = π²/6` (`BaselZeta.basel_choose`, the repository's from-scratch Basel) and
  `= Re (TDLean.Zeta.zetaSeries 2) = Re (TDLean.Zeta.zetaCont 2)`
  (`ZetaSquareAnalytic.Lz_eq_zetaSeries`, `Lz_eq_zetaCont`); it is the constructive `zeta2c`
  (`Lz_eq_zeta2c`, so `zeta_arc` and `ZetaMasterConstructive.zeta_arc_constructive` speak of the
  same number). `zeta_arc_pi` restates every movement over mathlib objects with the value named:
  `HasSum (1/(k+1)²) (π²/6)`; finite sums `< π²/6`; mathlib's Euler product over
  `Nat.primesBelow` `→ π²/6`; the Euler product over the `n` first primes (`Nat.nth Nat.Prime`)
  `→ π²/6` — movement IV with both hypotheses discharged (`PrimorialZeta.EP_nthPrime_tendsto`);
  `HasSum (σ₀(n)/n²) (π⁴/36)` with `ArithmeticFunction.sigma 0`.

  FINDINGS. True; a faithful index of the cited theorems (each conjunct is literally one of
  them). Rocq reports the classical-ℝ axioms (`sig_forall_dec`, `sig_not_dec`,
  `functional_extensionality_dep`); Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaConverge
import TDLean.Spectral.RecipSquareBound
import TDLean.Spectral.EulerProductR
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.EulerProductZetaBound
import TDLean.Spectral.PrimorialZeta
import TDLean.Spectral.PrimorialEuler
import TDLean.Spectral.ZetaSquareAnalytic
import TDLean.Spectral.ZetaMasterConstructive

namespace TDLean.Spectral.ZetaMaster

open Filter Topology TDLean.Spectral.ZetaConverge TDLean.Spectral.RecipSquareBound
  TDLean.Spectral.EulerProductR TDLean.Spectral.EulerProductZeta
  TDLean.Spectral.EulerProductZetaBound TDLean.Spectral.PrimorialEuler
  TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.ZetaSquareAnalytic

/-- ORACLE: spectral-theory/ZetaMaster.v : zeta_arc. The ζ(2) umbrella: movements I–V,
relative to the limit `Lz` of `Σ 1/(k+1)²` (`Lz = π²/6`: `zeta_arc_pi`). -/
theorem zeta_arc :
    -- I. ζ(2) = Σ 1/n² converges
    Tendsto zpart atTop (𝓝 (Classical.choose zeta2_converges)) ∧
    -- II. finite reciprocal-square sums ≤ ζ(2)
    (∀ L : List ℕ, L.Nodup → (∀ m ∈ L, 1 ≤ m) →
      Rlsum (L.map rr) ≤ Classical.choose zeta2_converges) ∧
    -- III. Euler product ∏ (1 − p⁻²)⁻¹ → ζ(2), and every finite one is ≤ ζ(2)
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹))
      atTop (𝓝 (Classical.choose zeta2_converges)) ∧
    (∀ ps : List ℤ, (∀ p ∈ ps, ZPrime p) → ps.Nodup →
      Zfactor (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) ≤ Classical.choose zeta2_converges) ∧
    -- IV. the tower principle (conditional)
    (∀ P : ℕ → ℝ, (∀ i : ℕ, (i : ℝ) + 2 ≤ P i) →
      (∀ n, EP P n ≤ Classical.choose zeta2_converges) →
      (∀ N, ∃ n, zpart N ≤ EP P n) →
      Tendsto (EP P) atTop (𝓝 (Classical.choose zeta2_converges))) ∧
    -- V. ζ(2)²: Σ τ(n)/n² → ζ(2)²
    Tendsto Spart atTop (𝓝 (Lz * Lz)) ∧
    (∀ N, Spart N = Dpart N) ∧
    Tendsto Dpart atTop (𝓝 (Lz * Lz)) :=
  ⟨Classical.choose_spec zeta2_converges,
   fun L hnd hpos => recip_sq_nodup_bound (Classical.choose_spec zeta2_converges) L hnd hpos,
   euler_product_zeta2,
   fun ps hpr hnd => euler_factor_le_zeta ps hpr hnd (Classical.choose_spec zeta2_converges),
   fun _ HP hup hlo => PrimorialZeta.tower_is_zeta2 HP hup hlo,
   zeta_two_sq_hyperbola, Spart_eq_Dpart, zeta_two_sq_tau⟩

/-! ## the limit named -/

/-- The Rocq limit is `ZetaSquareAnalytic.Lz`, `π²/6`, and the repository's `ζ(2)`. -/
theorem zeta_arc_limit :
    Classical.choose zeta2_converges = Lz ∧ Lz = Real.pi ^ 2 / 6 ∧
      Lz = (TDLean.Zeta.zetaSeries 2).re ∧ Lz = (TDLean.Zeta.zetaCont 2).re ∧
      Lz = ZetaConstructive.zeta2c :=
  ⟨rfl, Lz_eq_pi_sq_div_six, Lz_eq_zetaSeries, Lz_eq_zetaCont, Lz_eq_zeta2c⟩

/-- **The umbrella over mathlib objects, with the value named.** `Σ 1/(k+1)² = π²/6`; finite
`Σ_{m∈S} 1/m² < π²/6`; the Euler products over `Nat.primesBelow (N+2)` and over the first `n`
primes `→ π²/6`, every finite Euler product over primes `≤ π²/6`; `Σ σ₀(n)/n² = π⁴/36`. -/
theorem zeta_arc_pi :
    HasSum (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹) (Real.pi ^ 2 / 6) ∧
    (∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) → ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ < Real.pi ^ 2 / 6) ∧
    Tendsto (fun N => ∏ p ∈ Nat.primesBelow (N + 2), (1 - PrimorialZeta.invSq p)⁻¹) atTop
      (𝓝 (Real.pi ^ 2 / 6)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ≤ Real.pi ^ 2 / 6) ∧
    Tendsto (EP fun i => (PrimorialEuler.nthPrime i : ℝ)) atTop (𝓝 (Real.pi ^ 2 / 6)) ∧
    HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
      (Real.pi ^ 4 / 36) := by
  obtain ⟨h1, h2, h6⟩ := ZetaMasterConstructive.zeta_arc_pi
  refine ⟨h1, h2, ?_, prod_primes_le_pi_sq_div_six, PrimorialZeta.EP_nthPrime_tendsto, h6⟩
  refine euler_product_zeta2_pi.congr fun N => ?_
  rw [Zfactor_primes_upto_eq]

end TDLean.Spectral.ZetaMaster
