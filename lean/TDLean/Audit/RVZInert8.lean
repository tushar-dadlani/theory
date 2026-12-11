/-
  TDLean.Audit.RVZInert8 -- **BSD (rank part) for `x³ + y³ = p`, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`,
  unconditional** (Classical, Audit only).

  * `FE_cube2_ne`, `BSD_Ecs2u`: at the minimal model `y² + y = x³ + k`, `k = −(27p² + 1)/4` (the model of
    `BridgeBSDCube2E.BSD_Ecs2_of_apart`), the continuation package `BridgeBSDCube2E.cont_kK2` (scale `scK p`,
    conductor `9p²`) and `toC Λ_p(1) ≠ 0` give `IsMinimalModel ∧ BSDAt` (analytic order `0` at `1`,
    `rank E(ℚ) = 0` by `BridgeBSDCubeRank.Ecs_rank`);
  * **`BSD_cube2_all`**: `∀ p, IsPrime p → p % 9 = 2 → 11 ≤ p → ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`
    (`p = 2` has rank `1` and is excluded);
  * **`ledger_cube2_all`**: `ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p)` for every such `p`;
  * **`L_cube2_ne`**: `L(E_p, 1) ≠ 0` at every minimal model, for every entire continuation (`bsdRank_Ecs_iff`);
  * **`BSD_cube25_all`**: both classes together, `p % 9 ∈ {2, 5}`, `p ≠ 2`.

  `Λ_p(1) ≠ 0` is `RVZInert7.lam_cube2_ne'` (route T at conductor `9p²`: `T_p ≠ 0` by the `3`-adic argument).
-/
import TDLean.Audit.RVZInert7
import TDLean.Audit.BridgeBSDCube2E

noncomputable section

set_option linter.style.longLine false

namespace RVZInert

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec p)
include hp hp9 hp2 hk

/-- `FE(1) ≠ 0` for the continuation of `Λ_p` (`p ≡ 2 mod 9`). -/
theorem FE_cube2_ne :
    BridgeBSDeL.FE (SX.CS.scK p (SX.CS.p_ge5K hp hp9 hp2)) (AD.a_kX_bd k) 1 ≠ 0 := by
  rw [BridgeBSDeL.FE, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, BridgeBSDeL.LclE_toC]
  exact lam_cube2_ne' hp hp9 hp2 hk

/-- **BSD (rank part) at the minimal model** `y² + y = x³ + k`, `k = −(27p² + 1)/4`, `p ≡ 2 (mod 9)`. -/
theorem BSD_Ecs2u (hkp : k = -(27 * (p : ℤ) ^ 2 + 1) / 4) :
    IsMinimalModel (BSDSMinimal.WX k) (Ecs p) ∧ BSDAt (BSDSMinimal.WX k) (Ecs p) := by
  have hb := AD.a_kX_bd k
  have hC := BridgeBSDCube2E.cont_kK2 hp hp9 hp2 hk hb
  refine ⟨by subst hkp; exact Ecs_minimal hp hp2 (by omega), ?_⟩
  refine ⟨BridgeBSDeL.FE _ hb, BridgeBSDeL.differentiable_FE _ hb hC, fun _ hs => BridgeBSDeL.FE_eq_L _ hb hC hs,
    0, by rw [Ecs_rank hp (Or.inl hp9)]; rfl, ?_⟩
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (FE_cube2_ne hp hp9 hp2 hk))]
  rfl

end

theorem k_cube2 {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) :
    4 * (-(27 * (p : ℤ) ^ 2 + 1) / 4) + 1 = SX.CS.Ec p := by
  have hodd : (p : ℤ) % 2 = 1 := by
    have : ¬ 2 ∣ p := fun h => by rcases hp.2 2 h with e | e <;> omega
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (p : ℤ) = 2 * j + 1 := ⟨(p : ℤ) / 2, by omega⟩
  unfold SX.CS.Ec
  rw [hj]
  have e : -(27 * (2 * j + 1) ^ 2 + 1) = 4 * (-27 * j ^ 2 - 27 * j - 7) := by ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- **BSD (rank part) for `x³ + y³ = p`, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`**, unconditional. -/
theorem BSD_cube2_all : ∀ p : ℕ, IsPrime p → p % 9 = 2 → 11 ≤ p →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) := fun _ hp hp9 h11 =>
  ⟨_, BSD_Ecs2u hp hp9 (by omega) (k_cube2 hp hp9 (by omega)) rfl⟩

/-- **The ledger entries** `ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p)`, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`. -/
theorem ledger_cube2_all {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (h11 : 11 ≤ p) :
    ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p) := by
  haveI := BridgeBSDCubeE.Ecs_isElliptic (p := p) (by omega)
  exact (bsdAt_iff_hyps _).1 (BSD_cube2_all p hp hp9 h11)

/-- **`L(E_p, 1) ≠ 0`** for every prime `p ≡ 2 (mod 9)`, `p ≥ 11`: at every global minimal model `W` of
`x³ + y³ = p`, every entire continuation of `L(W, ·)` is nonzero at `1`. -/
theorem L_cube2_ne {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (h11 : 11 ≤ p) :
    ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 :=
  (bsdRank_Ecs_iff hp (Or.inl hp9)).1 (ledger_cube2_all hp hp9 h11).2

/-- **BSD (rank part) for `x³ + y³ = p`, every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`**, unconditional. -/
theorem BSD_cube25_all : ∀ p : ℕ, IsPrime p → (p % 9 = 2 ∨ p % 9 = 5) → p ≠ 2 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) := fun p hp h hp2 => by
  rcases h with h | h
  · exact BSD_cube2_all p hp h (p_ge11 hp h hp2)
  · exact BSD_cube5_all p hp h

end RVZInert

/-- info: 'RVZInert.BSD_cube2_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.BSD_cube2_all

/-- info: 'RVZInert.ledger_cube2_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.ledger_cube2_all

/-- info: 'RVZInert.L_cube2_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.L_cube2_ne

/-- info: 'RVZInert.BSD_cube25_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.BSD_cube25_all
