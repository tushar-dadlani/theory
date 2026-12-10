/-
  TDLean.Audit.RVZInert5 -- **BSD (rank part) for `x³ + y³ = p`, every prime `p ≡ 5 (mod 9)`, unconditional**
  (Classical, Audit only).

  * `FE_cube5_ne`, `BSD_Ecs5`: at the minimal model `y² + y = x³ + k`, `k = −(27p² + 1)/4`, the continuation package
    `BridgeBSDCubeE.cont_kC` and `toC Λ_p(1) ≠ 0` give `IsMinimalModel ∧ BSDAt` (analytic order `0` at `1`,
    `rank E(ℚ) = 0` by `BridgeBSDCubeRank.Ecs_rank`);
  * **`BSD_cube5_all`**: `∀ p, IsPrime p → p % 9 = 5 → ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p)`;
  * **`ledger_cube5_all`**: `ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p)` for every such `p`;
  * **`L_cube5_ne`**: `L(E_p, 1) ≠ 0` -- at every minimal model, every entire continuation is nonzero at `1`
    (via `bsdRank_Ecs_iff`).

  `Λ_p(1) ≠ 0` is `RVZInert4.lam_cube5_ne'` (route T: `T_p ≠ 0` by the `3`-adic argument).
-/
import TDLean.Audit.RVZInert4
import TDLean.Audit.BridgeBSDCubeE

noncomputable section

namespace RVZInert

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec p)
include hp hp9 hk

/-- `FE(1) ≠ 0` for the continuation of `Λ_p`. -/
theorem FE_cube5_ne :
    BridgeBSDeL.FE (SX.CS.scC p (SX.CS.p_ge5C hp hp9)) (AD.a_kX_bd k) 1 ≠ 0 := by
  rw [BridgeBSDeL.FE, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, BridgeBSDeL.LclE_toC]
  exact lam_cube5_ne' hp (SX.CS.p_ge5C hp hp9) hk hp9

/-- **BSD (rank part) at the minimal model** `y² + y = x³ + k`, `k = −(27p² + 1)/4`. -/
theorem BSD_Ecs5 (hkp : k = -(27 * (p : ℤ) ^ 2 + 1) / 4) :
    IsMinimalModel (BSDSMinimal.WX k) (Ecs p) ∧ BSDAt (BSDSMinimal.WX k) (Ecs p) := by
  have hb := AD.a_kX_bd k
  have hC := BridgeBSDCubeE.cont_kC hp hp9 hk hb
  refine ⟨by subst hkp; exact Ecs_minimal hp (by omega) (by omega), ?_⟩
  refine ⟨BridgeBSDeL.FE _ hb, BridgeBSDeL.differentiable_FE _ hb hC, fun _ hs => BridgeBSDeL.FE_eq_L _ hb hC hs,
    0, by rw [Ecs_rank hp (Or.inr hp9)]; rfl, ?_⟩
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (FE_cube5_ne hp hp9 hk))]
  rfl

end

theorem k_cube5 {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) :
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

/-- **BSD (rank part) for `x³ + y³ = p`, every prime `p ≡ 5 (mod 9)`**, unconditional. -/
theorem BSD_cube5_all : ∀ p : ℕ, IsPrime p → p % 9 = 5 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) := fun _ hp hp9 =>
  ⟨_, BSD_Ecs5 hp hp9 (k_cube5 hp hp9) rfl⟩

/-- **The ledger entries** `ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p)`, every prime `p ≡ 5 (mod 9)`. -/
theorem ledger_cube5_all {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) :
    ContinuationHyp (Ecs p) ∧ BSDRankHyp (Ecs p) := by
  haveI := BridgeBSDCubeE.Ecs_isElliptic (p := p) (by omega)
  exact (bsdAt_iff_hyps _).1 (BSD_cube5_all p hp hp9)

/-- **`L(E_p, 1) ≠ 0`** for every prime `p ≡ 5 (mod 9)`: at every global minimal model `W` of `x³ + y³ = p`,
every entire continuation of `L(W, ·)` is nonzero at `1`. -/
theorem L_cube5_ne {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) :
    ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 :=
  (bsdRank_Ecs_iff hp (Or.inr hp9)).1 (ledger_cube5_all hp hp9).2

end RVZInert

/-- info: 'RVZInert.BSD_cube5_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.BSD_cube5_all

/-- info: 'RVZInert.ledger_cube5_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.ledger_cube5_all

/-- info: 'RVZInert.L_cube5_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.L_cube5_ne
