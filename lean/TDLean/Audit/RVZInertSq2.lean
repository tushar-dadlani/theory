/-
  TDLean.Audit.RVZInertSq2 -- **BSD (rank part) for `x³ + y³ = p²`, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`,
  unconditional** (Classical, Audit only).

  * `cont_sq2`, `FE_sq2_ne`, `BSD_EcsSq2`: at the minimal model `y² + y = x³ + k`, `k = −(27p⁴ + 1)/4`
    (`BridgeBSDCubeRank.Ecs_sq_minimal`), the continuation package from `AD.thetaFE_sq2` (scale `scC p`,
    conductor `27p²`) and `toC Λ(1) ≠ 0` (`RVZInertSq1.lam_sq2_ne`) give `IsMinimalModel ∧ BSDAt` (analytic order `0`
    at `1`, `rank E(ℚ) = 0` by `Ecs_sq_rank`);
  * **`BSD_cube_sq2_all`**: `∀ p, IsPrime p → p % 9 = 2 → 11 ≤ p → ∃ W, IsMinimalModel W (Ecs (p²)) ∧ BSDAt W (Ecs (p²))`;
  * **`ledger_cube_sq2_all`**: `ContinuationHyp (Ecs (p²)) ∧ BSDRankHyp (Ecs (p²))`;
  * **`L_cube_sq2_ne`**: `L(E, 1) ≠ 0` at every minimal model, for every entire continuation.
-/
import TDLean.Audit.RVZInertSq1
import TDLean.Audit.BridgeBSDCubeSqRank

noncomputable section

set_option linter.style.longLine false

namespace RVZInert

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `4k + 1 = Ec n` for `k = −(27n² + 1)/4`, `n` odd. -/
theorem k_odd (n : ℕ) (hn : n % 2 = 1) : 4 * (-(27 * (n : ℤ) ^ 2 + 1) / 4) + 1 = SX.CS.Ec n := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (n : ℤ) = 2 * j + 1 := ⟨(n : ℤ) / 2, by omega⟩
  unfold SX.CS.Ec
  rw [hj]
  have e : -(27 * (2 * j + 1) ^ 2 + 1) = 4 * (-27 * j ^ 2 - 27 * j - 7) := by ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

theorem k_sq {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) :
    4 * (-(27 * ((p ^ 2 : ℕ) : ℤ) ^ 2 + 1) / 4) + 1 = SX.CS.Ec (p ^ 2) := by
  refine k_odd _ ?_
  have : p % 2 = 1 := by
    have : ¬ 2 ∣ p := fun h => by rcases hp.2 2 h with e | e <;> omega
    omega
  rw [Nat.pow_mod, this]

theorem Ecs_sq_isElliptic {p : ℕ} (hp0 : p ≠ 0) : (Ecs (p ^ 2)).IsElliptic :=
  BridgeBSDCubeE.Ecs_isElliptic (pow_ne_zero 2 hp0)

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec (p ^ 2))
include hp hp9 hp2 hk

/-- The continuation package of `Λ` (`thetaFE_sq2`, `thetaFE_two`, `LamP_continuationE`). -/
theorem cont_sq2 {B : ℕ} (hb : MCx.CBd (CF.aN (SX.WXc k)) B) :
    BridgeBSDeL.ContE (SX.CS.scC p (p_ge5_2 hp hp9 hp2)) (CF.aN (SX.WXc k)) hb (SX.WXc k) := by
  have h5 := p_ge5_2 hp hp9 hp2
  have h := MCx.LamP_continuationE (SX.CS.scC p h5) 1 _ hb rfl
    (SX.CS.thetaFE_two (fun m => (SXT.L_WX_cont k).1 m) (SXT.tX_bd k) hb (AD.thetaFE_sq2 hp h5 hk hp9))
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

/-- `FE(1) ≠ 0` for the continuation of `Λ` (`p ≡ 2 mod 9`). -/
theorem FE_sq2_ne :
    BridgeBSDeL.FE (SX.CS.scC p (p_ge5_2 hp hp9 hp2)) (AD.a_kX_bd k) 1 ≠ 0 := by
  rw [BridgeBSDeL.FE, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, BridgeBSDeL.LclE_toC]
  exact lam_sq2_ne hp hp9 hp2 hk

/-- **BSD (rank part) at the minimal model** `y² + y = x³ + k`, `k = −(27p⁴ + 1)/4`, `p ≡ 2 (mod 9)`. -/
theorem BSD_EcsSq2 (hkp : k = -(27 * ((p ^ 2 : ℕ) : ℤ) ^ 2 + 1) / 4) :
    IsMinimalModel (BSDSMinimal.WX k) (Ecs (p ^ 2)) ∧ BSDAt (BSDSMinimal.WX k) (Ecs (p ^ 2)) := by
  have hb := AD.a_kX_bd k
  have hC := cont_sq2 hp hp9 hp2 hk hb
  refine ⟨by subst hkp; exact Ecs_sq_minimal hp hp2 (by omega), ?_⟩
  refine ⟨BridgeBSDeL.FE _ hb, BridgeBSDeL.differentiable_FE _ hb hC, fun _ hs => BridgeBSDeL.FE_eq_L _ hb hC hs,
    0, by rw [Ecs_sq_rank hp (Or.inl hp9) hp2]; rfl, ?_⟩
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (FE_sq2_ne hp hp9 hp2 hk))]
  rfl

end

/-- **BSD (rank part) for `x³ + y³ = p²`, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`**, unconditional. -/
theorem BSD_cube_sq2_all : ∀ p : ℕ, IsPrime p → p % 9 = 2 → 11 ≤ p →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) ∧ BSDAt W (Ecs (p ^ 2)) := fun _ hp hp9 h11 =>
  ⟨_, BSD_EcsSq2 hp hp9 (by omega) (k_sq hp (by omega)) rfl⟩

/-- **The ledger entries** `ContinuationHyp ∧ BSDRankHyp` for `x³ + y³ = p²`, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`. -/
theorem ledger_cube_sq2_all {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (h11 : 11 ≤ p) :
    ContinuationHyp (Ecs (p ^ 2)) ∧ BSDRankHyp (Ecs (p ^ 2)) := by
  haveI := Ecs_sq_isElliptic (p := p) (by omega)
  exact (bsdAt_iff_hyps _).1 (BSD_cube_sq2_all p hp hp9 h11)

/-- **`L(E, 1) ≠ 0` for `x³ + y³ = p²`**, every prime `p ≡ 2 (mod 9)`, `p ≥ 11`: at every global minimal model `W`,
every entire continuation of `L(W, ·)` is nonzero at `1`. -/
theorem L_cube_sq2_ne {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (h11 : 11 ≤ p) :
    ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 :=
  (bsdRank_Ecs_sq_iff hp (Or.inl hp9) (by omega)).1 (ledger_cube_sq2_all hp hp9 h11).2

end RVZInert

/-- info: 'RVZInert.BSD_cube_sq2_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.BSD_cube_sq2_all

/-- info: 'RVZInert.ledger_cube_sq2_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.ledger_cube_sq2_all

/-- info: 'RVZInert.L_cube_sq2_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.L_cube_sq2_ne
