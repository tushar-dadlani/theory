/-
  TDLean.Audit.RVZInertSq3 -- **BSD (rank part) for `x³ + y³ = p²`, every prime `p ≡ 5 (mod 9)`, and every prime
  `p ≡ 2, 5 (mod 9)`, `p ≠ 2`, unconditional** (Classical, Audit only).

  * `cont_sq5`, `FE_sq5_ne`, `BSD_EcsSq5`: at the minimal model `y² + y = x³ + k`, `k = −(27p⁴ + 1)/4`, the
    continuation package from `AD.thetaFE_sq5` (scale `scK p`, conductor `9p²`) and `toC Λ(1) ≠ 0`
    (`RVZInertSq1.lam_sq5_ne`) give `IsMinimalModel ∧ BSDAt`;
  * **`BSD_cube_sq5_all`**: `∀ p, IsPrime p → p % 9 = 5 → ∃ W, IsMinimalModel W (Ecs (p²)) ∧ BSDAt W (Ecs (p²))`;
  * **`ledger_cube_sq5_all`**, **`L_cube_sq5_ne`**;
  * **`BSD_cube_sq25_all`**: both classes, `p % 9 ∈ {2, 5}`, `p ≠ 2`.
-/
import TDLean.Audit.RVZInertSq2

noncomputable section

set_option linter.style.longLine false

namespace RVZInert

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec (p ^ 2))
include hp hp9 hk

/-- The continuation package of `Λ` (`thetaFE_sq5`, `thetaFE_two`, `LamP_continuationE`), conductor `9p²`. -/
theorem cont_sq5 {B : ℕ} (hb : MCx.CBd (CF.aN (SX.WXc k)) B) :
    BridgeBSDeL.ContE (SX.CS.scK p (SX.CS.p_ge5C hp hp9)) (CF.aN (SX.WXc k)) hb (SX.WXc k) := by
  have h5 := SX.CS.p_ge5C hp hp9
  have h := MCx.LamP_continuationE (SX.CS.scK p h5) 1 _ hb rfl
    (SX.CS.thetaFE_two (fun m => (SXT.L_WX_cont k).1 m) (SXT.tX_bd k) hb (AD.thetaFE_sq5 hp h5 hk hp9))
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

/-- `FE(1) ≠ 0` for the continuation of `Λ` (`p ≡ 5 mod 9`). -/
theorem FE_sq5_ne :
    BridgeBSDeL.FE (SX.CS.scK p (SX.CS.p_ge5C hp hp9)) (AD.a_kX_bd k) 1 ≠ 0 := by
  rw [BridgeBSDeL.FE, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, BridgeBSDeL.LclE_toC]
  exact lam_sq5_ne hp hp9 hk

/-- **BSD (rank part) at the minimal model** `y² + y = x³ + k`, `k = −(27p⁴ + 1)/4`, `p ≡ 5 (mod 9)`. -/
theorem BSD_EcsSq5 (hkp : k = -(27 * ((p ^ 2 : ℕ) : ℤ) ^ 2 + 1) / 4) :
    IsMinimalModel (BSDSMinimal.WX k) (Ecs (p ^ 2)) ∧ BSDAt (BSDSMinimal.WX k) (Ecs (p ^ 2)) := by
  have h5 := SX.CS.p_ge5C hp hp9
  have hb := AD.a_kX_bd k
  have hC := cont_sq5 hp hp9 hk hb
  refine ⟨by subst hkp; exact Ecs_sq_minimal hp (by omega) (by omega), ?_⟩
  refine ⟨BridgeBSDeL.FE _ hb, BridgeBSDeL.differentiable_FE _ hb hC, fun _ hs => BridgeBSDeL.FE_eq_L _ hb hC hs,
    0, by rw [Ecs_sq_rank hp (Or.inr hp9) (by omega)]; rfl, ?_⟩
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (FE_sq5_ne hp hp9 hk))]
  rfl

end

/-- **BSD (rank part) for `x³ + y³ = p²`, every prime `p ≡ 5 (mod 9)`**, unconditional. -/
theorem BSD_cube_sq5_all : ∀ p : ℕ, IsPrime p → p % 9 = 5 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) ∧ BSDAt W (Ecs (p ^ 2)) := fun _ hp hp9 =>
  ⟨_, BSD_EcsSq5 hp hp9 (k_sq hp (by omega)) rfl⟩

/-- **The ledger entries** `ContinuationHyp ∧ BSDRankHyp` for `x³ + y³ = p²`, every prime `p ≡ 5 (mod 9)`. -/
theorem ledger_cube_sq5_all {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) :
    ContinuationHyp (Ecs (p ^ 2)) ∧ BSDRankHyp (Ecs (p ^ 2)) := by
  haveI := Ecs_sq_isElliptic (p := p) (by omega)
  exact (bsdAt_iff_hyps _).1 (BSD_cube_sq5_all p hp hp9)

/-- **`L(E, 1) ≠ 0` for `x³ + y³ = p²`**, every prime `p ≡ 5 (mod 9)`: at every global minimal model `W`, every
entire continuation of `L(W, ·)` is nonzero at `1`. -/
theorem L_cube_sq5_ne {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) :
    ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 :=
  (bsdRank_Ecs_sq_iff hp (Or.inr hp9) (by omega)).1 (ledger_cube_sq5_all hp hp9).2

/-- **BSD (rank part) for `x³ + y³ = p²`, every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`**, unconditional. -/
theorem BSD_cube_sq25_all : ∀ p : ℕ, IsPrime p → (p % 9 = 2 ∨ p % 9 = 5) → p ≠ 2 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) ∧ BSDAt W (Ecs (p ^ 2)) := fun p hp h hp2 => by
  rcases h with h | h
  · exact BSD_cube_sq2_all p hp h (p_ge11 hp h hp2)
  · exact BSD_cube_sq5_all p hp h

/-- **`L(E, 1) ≠ 0` for `x³ + y³ = p²`**, every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`. -/
theorem L_cube_sq25_ne {p : ℕ} (hp : IsPrime p) (h : p % 9 = 2 ∨ p % 9 = 5) (hp2 : p ≠ 2) :
    ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 := by
  rcases h with h | h
  · exact L_cube_sq2_ne hp h (p_ge11 hp h hp2)
  · exact L_cube_sq5_ne hp h

end RVZInert

/-- info: 'RVZInert.BSD_cube_sq5_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.BSD_cube_sq5_all

/-- info: 'RVZInert.ledger_cube_sq5_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.ledger_cube_sq5_all

/-- info: 'RVZInert.L_cube_sq5_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.L_cube_sq5_ne

/-- info: 'RVZInert.BSD_cube_sq25_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.BSD_cube_sq25_all

/-- info: 'RVZInert.L_cube_sq25_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.L_cube_sq25_ne
