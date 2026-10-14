/-
  TDLean.Spectral.ZetaArcConstructive

  ORACLE: spectral-theory/ZetaArcConstructive.v

  WHAT IS PROVED. One theorem, `zeta_arc_free`, the conjunction of five results already proved
  in the files it `Require`s, all about ζ(2) = `zeta2c`, the limit of `Σ 1/(k+1)²`:
  (I) `zpartQ → zeta2c` (`ZetaConstructive.zeta2c_cv`); (II) `Σ_{m∈L} 1/m² ≤ zeta2c` for a
  duplicate-free list of positive integers (`ZetaMasterConstructive.recip_sq_le_zeta2c`);
  (III) the Euler products `∏_{p ≤ N+1} (1 − p⁻²)⁻¹ → zeta2c`
  (`EulerProductConstructive.euler_product_constructive`); (IV) the tower principle: a
  monotone rational sequence bounded by `zeta2c` and eventually above each partial sum
  converges to `zeta2c` (`PrimorialTowerConstructive.cvQ_tower`); (V) `Σ_{n≤N} τ(n)/n² →
  zeta2c²` (`ZetaSquareConstructive.zeta_two_sq_tau_constructive`). Nothing new is proved in
  the Rocq file; it is an index. The one Rocq result is ported, conjunct for conjunct.

  AXIOM ASYMMETRY (LEDGER.md §2, recorded honestly). In Rocq `zeta2c` is a constructive real
  (`CReal`), `cvQ` and `≤` are `CReal` notions, and `Print Assumptions zeta_arc_free` is
  "Closed under the global context". **The Rocq result is strictly stronger on axioms than
  anything here.** In Lean `CReal ↦ ℝ`, `cvQ` is wave 4's `CRealCv.cvQ` (`= Tendsto` of the
  casts, `CRealCv.cvQ_iff_tendsto`), and `zeta_arc_free` reports
  `[propext, Classical.choice, Quot.sound]`. In Lean the "constructive" arc and the classical
  `ZetaMaster.zeta_arc` are statements about the same real number
  (`zeta_arc_free_limit_eq_classical`: `Classical.choose zeta2_converges = zeta2c`); the
  distinction is visible only in Rocq. What the port adds is the naming of the limits.

  TRANSCRIPTION. `Q` ↦ `ℚ`, `inject_Q` ↦ the cast `ℚ → ℝ`, `CReal ↦ ℝ`, `NoDup`/`In` ↦
  `List.Nodup`/`∈`, `S N` ↦ `N + 1`; `zpartQ`, `zeta2c` (`ZetaConstructive`), `qw`, `DpartQ`
  (`ZetaSquareConstructive`), `qsum` (`PrimonGas`), `ZfactorQ` (`EulerProductConstructive`),
  `primes_upto` (`EulerProductZeta`) are reused.

  IDENTIFICATIONS (waves 12–14). `zeta2c = π²/6 = Re (TDLean.Zeta.zetaSeries 2)`
  (`ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six`, `ZetaConstructive.zeta2c_eq_zetaSeries`),
  so over mathlib's objects the arc reads (`zeta_arc_free_pi`): `Σ 1/(k+1)² = π²/6`; finite
  `Σ_{m∈S} 1/m² < π²/6`; `∏_{p ∈ Nat.primesBelow (N+2)} (1 − p⁻²)⁻¹ → π²/6`;
  `Σ σ₀(n)/n² = π⁴/36` (`ArithmeticFunction.sigma 0`). These are exactly the corresponding
  conjuncts of `ZetaMasterConstructive.zeta_arc_pi` and `ZetaMaster.zeta_arc_pi`.

  FINDINGS. True; a faithful index. The header's "ALL FIVE movements … reproved without
  [the classical axioms]" is correct of the Rocq file and is not reproduced here (see the
  asymmetry). Movement (IV) is the abstract principle, not the Euler-product instance (which
  is (III)). Nothing about ζ off `s = 2`, nothing about ζ's zeros.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.EulerReindex
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.CRealCv
import TDLean.Spectral.ZetaConstructive
import TDLean.Spectral.ZetaSquareConstructive
import TDLean.Spectral.ZetaMasterConstructive
import TDLean.Spectral.EulerProductConstructive
import TDLean.Spectral.PrimorialTowerConstructive
import TDLean.Spectral.ZetaMaster

namespace TDLean.Spectral.ZetaArcConstructive

open Filter Topology TDLean.Spectral.PrimonGas TDLean.Spectral.CRealCv
  TDLean.Spectral.ZetaConstructive TDLean.Spectral.ZetaSquareConstructive
  TDLean.Spectral.EulerProductZeta TDLean.Spectral.EulerProductConstructive

/-- ORACLE: spectral-theory/ZetaArcConstructive.v : zeta_arc_free.
The five movements of the ζ(2) arc, over ℝ (Rocq: over the constructive `CReal`, with no
axioms): (I) `Σ 1/n² → ζ(2)`; (II) finite reciprocal-square sums `≤ ζ(2)`; (III) the Euler
product `∏_{p≤N+1} (1 − p⁻²)⁻¹ → ζ(2)`; (IV) the tower principle; (V) `Σ τ(n)/n² → ζ(2)²`. -/
theorem zeta_arc_free :
    cvQ zpartQ zeta2c ∧
      (∀ L : List ℕ, L.Nodup → (∀ m ∈ L, 1 ≤ m) → ((qsum (L.map qw) : ℚ) : ℝ) ≤ zeta2c) ∧
      cvQ (fun N => ZfactorQ (primes_upto (N + 1))) zeta2c ∧
      (∀ E : ℕ → ℚ, (∀ m n, m ≤ n → E m ≤ E n) → (∀ n, ((E n : ℚ) : ℝ) ≤ zeta2c) →
        (∀ N, ∃ n, zpartQ N ≤ E n) → cvQ E zeta2c) ∧
      cvQ DpartQ (zeta2c * zeta2c) :=
  ⟨zeta2c_cv, ZetaMasterConstructive.recip_sq_le_zeta2c, euler_product_constructive,
    PrimorialTowerConstructive.cvQ_tower, zeta_two_sq_tau_constructive⟩

/-- Over ℝ the "constructive" and classical arcs have the same limit: the `Classical.choose`
of `ZetaMaster.zeta_arc` is `zeta2c`, and both are `π²/6`. -/
theorem zeta_arc_free_limit_eq_classical :
    Classical.choose ZetaConverge.zeta2_converges = zeta2c ∧ zeta2c = Real.pi ^ 2 / 6 ∧
      zeta2c = (TDLean.Zeta.zetaSeries 2).re :=
  ⟨ZetaMaster.zeta_arc_limit.2.2.2.2, ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six,
    zeta2c_eq_zetaSeries⟩

/-- **The arc over mathlib's objects, every limit named.** `Σ 1/(k+1)² = π²/6`; finite
`Σ_{m∈S} 1/m² < π²/6`; `∏_{p ∈ primesBelow (N+2)} (1 − p⁻²)⁻¹ → π²/6` (movements III/IV);
`Σ σ₀(n)/n² = π⁴/36` (movement V). -/
theorem zeta_arc_free_pi :
    HasSum (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹) (Real.pi ^ 2 / 6) ∧
      (∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) → ∑ m ∈ S, ((m : ℝ) ^ 2)⁻¹ < Real.pi ^ 2 / 6) ∧
      Tendsto (fun N => ∏ p ∈ Nat.primesBelow (N + 2), (1 - PrimorialZeta.invSq p)⁻¹) atTop
        (𝓝 (Real.pi ^ 2 / 6)) ∧
      HasSum (fun i : ℕ => (ArithmeticFunction.sigma 0 (i + 1) : ℝ) / ((i : ℝ) + 1) ^ 2)
        (Real.pi ^ 4 / 36) :=
  let h := ZetaMasterConstructive.zeta_arc_pi
  ⟨h.1, h.2.1, PrimorialTowerConstructive.primorial_tower_pi, h.2.2⟩

/-- Movement V, as a limit statement over ℝ: `DpartQ N → (π²/6)² = π⁴/36`. -/
theorem DpartQ_tendsto_pi :
    Tendsto (fun N => ((DpartQ N : ℚ) : ℝ)) atTop (𝓝 (Real.pi ^ 4 / 36)) := by
  have h := (cvQ_iff_tendsto _ _).1 zeta_arc_free.2.2.2.2
  rw [ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six] at h
  convert h using 2; ring

end TDLean.Spectral.ZetaArcConstructive
