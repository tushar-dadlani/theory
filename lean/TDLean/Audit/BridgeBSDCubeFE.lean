/-
  TDLean.Audit.BridgeBSDCubeFE -- **the functional equation of `x³ + y³ = p`, `p ≡ 5 (mod 9)` prime, on `ℂ`;
  `Λ₅(1) ≠ 0` and BSD for `x³ + y³ = 5`** (classical).

  With `k_p = −(27p² + 1)/4` and `W_p = y² + y = x³ + k_p` (the minimal model of `x³ + y³ = p`):

  * `aC`, `thetaFE_aC`: `c_θ = 2aₙ(W_p)` (`thetaG_cube`, `L_WX_cont`), so the self-dual theta
    transformation `thetaFE_C` of `BSDCubeFE4` holds for `aₙ(W_p)` (`thetaFE_two`); the continuation
    package `ContE` of `BridgeBSDeL` follows from `LamP_continuationE`;
  * **`cube_FE`**: an entire `Λ` with `Λ(2 − s) = Λ(s)` (root number `+1`) and
    `Λ(s) = (√(27p²)/2π)^s Γ(s) L(W_p, s)` on `Re s > 3/2` (conductor `27p²`, from `32 e^{2ℓ} = 27p²`);
  * **`Lcl169_one_ne`**: `LclX (−169) 1 ≠ 0`, from the choice-free certificate `Re Λ₅(1) ≥ 3`
    (`BSDCube5Cert.LamA5_one_apart`) and the uniqueness of the entire continuation (`cont_eq_FX`);
  * **`BSD_E5`**, **`ledger_E5`**: BSD (rank part) for `x³ + y³ = 5` at a minimal model, and the
    continuation and rank hypotheses of the ledger.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDeL
import TDLean.Audit.BridgeBSDCube5
import TDLean.Millennium.BSDCube5Cert

namespace TDLean.Audit.BridgeBSDCubeFE

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `k_p = −(27p² + 1)/4`. -/
def kC (p : ℕ) : ℤ := -(27 * (p : ℤ) ^ 2 + 1) / 4

/-- `aₙ` of `y² + y = x³ + k_p`. -/
abbrev aC (p : ℕ) : ℕ → ℤ := CF.aN (SX.WXc (kC p))

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5)

include hp hp9 in
theorem p_odd : p % 2 = 1 := by
  by_contra h
  rcases hp.2 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega

include hp hp9 in
theorem kC_eq : 4 * kC p + 1 = SX.CS.Ec p := by
  obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by have := p_odd hp hp9; omega⟩
  unfold kC SX.CS.Ec
  have e : -(27 * ((2 * j + 1 : ℕ) : ℤ) ^ 2 + 1) = 4 * (-(27 * (j : ℤ) ^ 2 + 27 * j + 7)) := by
    push_cast; ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast; ring

include hp hp9 in
theorem th_aC (m : ℕ) : SX.thetaG (SX.chiI p) (m + 1) = 2 * aC p (m + 1) := by
  have h := (SXT.L_WX_cont (kC p)).1 m
  rw [kC_eq hp hp9, SX.CS.thetaG_cube hp (by omega) (by omega)] at h
  exact h

include hp hp9 in
theorem aC_bd : MCx.CBd (aC p) 4 := fun m => by
  have h := SX.CS.tI_bd hp hp9 m
  rw [th_aC hp hp9, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

/-- The scale `ℓ`, `32 e^{2ℓ} = 27p²`. -/
abbrev scP : MCx.ScaleE := SX.CS.scC p (SX.CS.p_ge5C hp hp9)

theorem thetaFE_aC : MCx.ThetaFEPE (scP hp hp9) 1 (aC p) (aC_bd hp hp9) :=
  SX.CS.thetaFE_two (th_aC hp hp9) (SX.CS.tI_bd hp hp9) (aC_bd hp hp9) (SX.CS.thetaFE_C hp hp9)

theorem cont_aC : BridgeBSDeL.ContE (scP hp hp9) (aC p) (aC_bd hp hp9) (SX.WXc (kC p)) := by
  have h := MCx.LamP_continuationE (scP hp hp9) 1 (aC p) (aC_bd hp hp9) rfl (thetaFE_aC hp hp9)
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

/-- `Λ_p` on `ℂ`. -/
noncomputable abbrev LamC : ℂ → ℂ := BridgeBSDeL.LclE (scP hp hp9) (aC_bd hp hp9)

/-- **`Λ_p(2 − s) = Λ_p(s)`**. -/
theorem LamC_feq (s : ℂ) : LamC hp hp9 (2 - s) = LamC hp hp9 s := by
  have h := toC_respects ((MCx.LamP_continuationE (scP hp hp9) 1 (aC p) (aC_bd hp hp9) rfl
    (thetaFE_aC hp hp9)).2.1 (ofC s))
  rw [toC_mul, BridgeBSD800.toC_ofZ] at h
  unfold LamC BridgeBSDeL.LclE
  rw [Int.cast_one, one_mul] at h
  rw [← h]
  refine toC_respects (BridgeBSDeL.LamE_respects _ _ _ _ (cx_eqv_iff.2 ?_))
  rw [toC_ofC, toC_add, toC_neg, BridgeBSD800.toC_two, toC_ofC]
  ring

/-- The scale `√(27p²)/2π`. -/
noncomputable def xC (p : ℕ) : ℝ := Real.sqrt (27 * (p : ℝ) ^ 2) / (2 * Real.pi)

theorem scale_eqC : (32 : ℝ) * Real.exp (2 * toReal (scP hp hp9).ℓ) = 27 * (p : ℝ) ^ 2 := by
  have h := eqv_iff.1 (SX.CS.scC_N (p := p) (SX.CS.p_ge5C hp hp9))
  rw [toReal_mul, toReal_ofQ, toReal_ofQ, qR_mq', qR_mq', toReal_exp, toReal_add] at h
  rw [two_mul]
  push_cast at h ⊢
  linarith

include hp hp9 in
theorem xC_pos : 0 < xC p := by
  have h5 := SX.CS.p_ge5C hp hp9
  unfold xC
  have : (0 : ℝ) < 27 * (p : ℝ) ^ 2 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    nlinarith
  have := Real.sqrt_pos.2 this
  positivity

theorem log_xC : Real.log (xC p) = toReal (scP hp hp9).ℓ - toReal MCx.lB := by
  have hN := scale_eqC hp hp9
  have hN0 : (0 : ℝ) < 27 * (p : ℝ) ^ 2 := by rw [← hN]; positivity
  unfold xC
  rw [BridgeBSDCx.toReal_lB, Real.log_div (Real.sqrt_pos.2 hN0).ne' (by positivity),
    Real.log_sqrt hN0.le, ← hN,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; ring
  rw [h32]
  ring

theorem LamC_eq_L {s : ℂ} (hs : 3 / 2 < s.re) :
    LamC hp hp9 s = ((xC p : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.WXc (kC p)) s := by
  have h := BridgeBSDeL.FE_eq_L _ _ (cont_aC hp hp9) hs
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold BridgeBSDeL.FE at h
  have hx : ((xC p : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE (scP hp hp9)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (xC_pos hp hp9).ne'),
      ← Complex.ofReal_log (xC_pos hp hp9).le, log_xC hp hp9, BridgeBSDeL.kappaE, toReal_add, toReal_neg,
      ← Complex.exp_add]
    rw [← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [← h]
  unfold LamC
  calc BridgeBSDeL.LclE (scP hp hp9) (aC_bd hp hp9) s
      = BridgeBSDeL.LclE (scP hp hp9) (aC_bd hp hp9) s *
          (((xC p : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE (scP hp hp9))) *
          (Complex.Gamma s * (Complex.Gamma s)⁻¹) := by rw [hx, mul_inv_cancel₀ hG]; ring
    _ = _ := by ring

end

/-- **The functional equation of `x³ + y³ = p`**, `p ≡ 5 (mod 9)` prime: the completed `L`-function
`Λ(s) = (√(27p²)/2π)^s Γ(s) L(W, s)` of the minimal model `W = y² + y = x³ − (27p² + 1)/4` (mathlib's
`L`-series, on `Re s > 3/2`) continues to an entire function with `Λ(2 − s) = Λ(s)`: conductor `27p²`,
root number `+1`. -/
theorem cube_FE (p : ℕ) (hp : IsPrime p) (hp9 : p % 9 = 5) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (27 * (p : ℝ) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) s :=
  ⟨LamC hp hp9, BridgeBSDeL.differentiable_LclE _ _ (cont_aC hp hp9), LamC_feq hp hp9,
    fun _ hs => LamC_eq_L hp hp9 hs⟩

/-! ## `x³ + y³ = 5` -/

theorem kC5 : kC 5 = -169 := by unfold kC; norm_num

/-- `Λ₅` of `BSDCube5Cert` is the `Λ` of `cont_aC` at `p = 5`. -/
theorem cont_A5 : BridgeBSDeL.ContE SX.CS.sc5 SX.CS.a5 SX.CS.a5_bd (SX.WXc (-169)) := by
  have h := SX.CS.LamA5_feq
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

/-- **`Λ_{−169}(1) ≠ 0`**: from `Re Λ₅(1) ≥ 3` (choice-free) and the uniqueness of the continuation. -/
theorem Lcl169_one_ne : BridgeBSDSexticGap.LclX (-169) 1 ≠ 0 := by
  have hF := BridgeBSDeL.differentiable_FE _ _ cont_A5
  have hFL : ∀ s : ℂ, 3 / 2 < s.re →
      BridgeBSDeL.FE SX.CS.sc5 SX.CS.a5_bd s = L (BSDSMinimal.WX (-169)) s :=
    fun _ hs => BridgeBSDeL.FE_eq_L _ _ cont_A5 hs
  have he := BridgeBSDCube5.cont_eq_FX BridgeBSDCube5.E5_minimal hF hFL
  have h1 : BridgeBSDSexticGap.FX (-169) 1 ≠ 0 := by
    rw [← he]
    exact BridgeBSDeL.FE_one_ne_zero _ _ SX.CS.LamA5_one_apart
  exact (BridgeBSDCube5.FX_one_ne_iff _).1 h1

/-- **BSD (rank part) for `x³ + y³ = 5`**, at a minimal model. -/
theorem BSD_E5 : ∃ W : WeierstrassCurve ℤ,
    IsMinimalModel W (BridgeBSDCubeRank.Ecs 5) ∧ BSDAt W (BridgeBSDCubeRank.Ecs 5) :=
  ⟨_, BridgeBSDCube5.BSD_E5_of_Lam Lcl169_one_ne⟩

/-- **The ledger entries for `x³ + y³ = 5`**: continuation and rank hypotheses hold. -/
theorem ledger_E5 :
    ContinuationHyp (BridgeBSDCubeRank.Ecs 5) ∧ BSDRankHyp (BridgeBSDCubeRank.Ecs 5) :=
  BridgeBSDCube5.ledger_E5_of_Lam Lcl169_one_ne

end TDLean.Audit.BridgeBSDCubeFE

/-- info: 'TDLean.Audit.BridgeBSDCubeFE.cube_FE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeFE.cube_FE

/-- info: 'TDLean.Audit.BridgeBSDCubeFE.Lcl169_one_ne' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeFE.Lcl169_one_ne

/-- info: 'TDLean.Audit.BridgeBSDCubeFE.BSD_E5' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeFE.BSD_E5

/-- info: 'TDLean.Audit.BridgeBSDCubeFE.ledger_E5' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeFE.ledger_E5
