/-
  TDLean.Audit.BridgeBSDCube5 -- **BSD for `x³ + y³ = 5` is exactly `Λ(1) ≠ 0`** for the
  repo's continuation `SXT.LamX (−169)` (classical).

  `E_5 : Y² = X³ − 10800` (`Ecs 5 = EQ (−432·25)`), minimal model `y² + y = x³ − 169`
  (`WX (−169)`, conductor `675`), `rank E_5(ℚ) = 0` (`BridgeBSDCubeRank.Ecs_rank`,
  Sylvester–Pépin–Lucas). With the entire `FX (−169)` of `BridgeBSDSexticGap`
  (`FX k s = Λ_k(s) e^{sκ_k} / (2Γ(s))`):

  * **`bsdRank_E5_iff`**: `BSDRankHyp (Ecs 5) ↔ LclX (−169) 1 ≠ 0`;
  * **`BSD_E5_of_Lam`**: `LclX (−169) 1 ≠ 0 → ∃ W, IsMinimalModel W (Ecs 5) ∧ BSDAt W (Ecs 5)`;
  * **`ledger_E5_of_Lam`**: the same hypothesis gives `ContinuationHyp (Ecs 5) ∧ BSDRankHyp (Ecs 5)`
    (the continuation half is unconditional: `ledger_cubesum_cont 5`).

  What is *not* here: a proof of `Λ_{−169}(1) ≠ 0`. `LamX` is the two-table form
  `I_c(1) + Σ_{k,l<N} κ_{kl} I^{(3M)}_{c'_{kl}}(1)` at modulus `N = 144·10800 = 1555200`
  (`M = 194400`). Its primal series decays like `e^{−n/350043}` (head ≈ 3.5–5·10⁶ coefficients),
  and its dual weights `κ_{kl}` are a DFT of the table over `(ℤ/N)²` (≈ 2.4·10¹² entries) with no
  closed form until the Gauss-sum identity (the functional equation, step A2) is available.
  Numbers: `scripts/explore/cubesum/cube5_split.py`.
-/
import TDLean.Audit.BridgeBSDSexticGap
import TDLean.Audit.BridgeBSDCubeRank

namespace TDLean.Audit.BridgeBSDCube5

open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank TDLean.Audit.BridgeBSDSexticGap
open WeierstrassCurve

theorem isPrime5 : TDLean.Factor.EuclidLoop.IsPrime 5 := Nat.prime_def.mp (by decide)

theorem k5 : (-(27 * ((5 : ℕ) : ℤ) ^ 2 + 1) / 4) = -169 := by norm_num

/-- `y² + y = x³ − 169` is a global minimal model of `x³ + y³ = 5`. -/
theorem E5_minimal : IsMinimalModel (BSDSMinimal.WX (-169)) (Ecs 5) := by
  have h := Ecs_minimal isPrime5 (by norm_num) (by norm_num)
  rwa [k5] at h

theorem E5_rank : Module.rank ℤ (Ecs 5).toAffine.Point = 0 :=
  Ecs_rank isPrime5 (Or.inr (by norm_num))

instance E5_isElliptic : (Ecs 5).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    simp only [Δ, b₂, b₄, b₆, b₈, Ecs, BSDSMinimal.EQ]
    norm_num)⟩

theorem FX_one (k : ℤ) :
    FX k 1 = LclX k 1 * Complex.exp (kappaX k) * (2 : ℂ)⁻¹ := by
  unfold FX
  rw [Complex.Gamma_one, inv_one, one_mul, mul_one]

theorem FX_one_ne_iff (k : ℤ) : FX k 1 ≠ 0 ↔ LclX k 1 ≠ 0 := by
  rw [FX_one]
  constructor
  · intro h h0; exact h (by rw [h0]; ring)
  · intro h
    exact mul_ne_zero (mul_ne_zero h (Complex.exp_ne_zero _)) (inv_ne_zero two_ne_zero)

/-- Every entire continuation of `L` at a minimal model of `E_5` is `FX (−169)`. -/
theorem cont_eq_FX {W : WeierstrassCurve ℤ} (hW : IsMinimalModel W (Ecs 5)) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hFL : ∀ s : ℂ, 3 / 2 < s.re → F s = L W s) : F = FX (-169) := by
  have hL : L W = L (BSDSMinimal.WX (-169)) := L_eq_of_minimal E5_minimal hW
  exact entire_eq_of_agree hF (differentiable_FX _) fun s hs => by
    rw [hFL s hs, hL]; exact (FX_eq_L (-169) hs).symm

/-- **The rank half of BSD for `x³ + y³ = 5` is exactly `Λ_{−169}(1) ≠ 0`.** -/
theorem bsdRank_E5_iff : BSDRankHyp (Ecs 5) ↔ LclX (-169) 1 ≠ 0 := by
  rw [bsdRank_Ecs_iff isPrime5 (Or.inr (by norm_num)), ← FX_one_ne_iff]
  constructor
  · intro h
    exact h _ E5_minimal (FX (-169)) (differentiable_FX _) fun s hs => FX_eq_L (-169) hs
  · intro h W hW F hF hFL
    rw [cont_eq_FX hW hF hFL]; exact h

/-- **The continuation half for `x³ + y³ = 5`** (unconditional). -/
theorem cont_E5 : ContinuationHyp (Ecs 5) := ledger_cubesum_cont 5 (by norm_num)

/-- **Ledger, conditional on `Λ(1) ≠ 0`**: `ContinuationHyp (Ecs 5) ∧ BSDRankHyp (Ecs 5)`. -/
theorem ledger_E5_of_Lam (h : LclX (-169) 1 ≠ 0) :
    ContinuationHyp (Ecs 5) ∧ BSDRankHyp (Ecs 5) :=
  ⟨cont_E5, bsdRank_E5_iff.2 h⟩

/-- **BSD for `x³ + y³ = 5`, conditional on `Λ_{−169}(1) ≠ 0`**, at the explicit minimal model
`y² + y = x³ − 169`. -/
theorem BSD_E5_of_Lam (h : LclX (-169) 1 ≠ 0) :
    IsMinimalModel (BSDSMinimal.WX (-169)) (Ecs 5) ∧ BSDAt (BSDSMinimal.WX (-169)) (Ecs 5) := by
  refine ⟨E5_minimal, FX (-169), differentiable_FX _, fun s hs => FX_eq_L (-169) hs, 0,
    by rw [E5_rank]; simp, ?_⟩
  have h1 : FX (-169) 1 ≠ 0 := (FX_one_ne_iff _).2 h
  have := analyticOrderAt_eq_zero.mpr (Or.inr h1)
  simpa using this

/-- **BSD for `x³ + y³ = 5` is exactly `Λ_{−169}(1) ≠ 0`.** -/
theorem BSD_E5_iff :
    (∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 5) ∧ BSDAt W (Ecs 5)) ↔
      LclX (-169) 1 ≠ 0 := by
  rw [bsdAt_iff_hyps, ← bsdRank_E5_iff]
  exact ⟨fun h => h.2, fun h => ⟨cont_E5, h⟩⟩

end TDLean.Audit.BridgeBSDCube5

/-- info: 'TDLean.Audit.BridgeBSDCube5.bsdRank_E5_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube5.bsdRank_E5_iff

/-- info: 'TDLean.Audit.BridgeBSDCube5.ledger_E5_of_Lam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube5.ledger_E5_of_Lam

/-- info: 'TDLean.Audit.BridgeBSDCube5.BSD_E5_of_Lam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube5.BSD_E5_of_Lam

/-- info: 'TDLean.Audit.BridgeBSDCube5.BSD_E5_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube5.BSD_E5_iff
