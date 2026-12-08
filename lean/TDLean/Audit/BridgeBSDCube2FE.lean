/-
  TDLean.Audit.BridgeBSDCube2FE -- **the functional equation of `x³ + y³ = p`, `p ≡ 2 (mod 9)` prime,
  `p ≠ 2`, on `ℂ`** (classical).

  With `k_p = −(27p² + 1)/4` and `W_p = y² + y = x³ + k_p` (the minimal model of `x³ + y³ = p`,
  `BridgeBSDCubeRank.Ecs_minimal`):

  * `thetaFE_aCK`: `c_θ = 2aₙ(W_p)` (`thetaG_cube`, `L_WX_cont`), so the self-dual theta transformation
    `thetaFE_CK` of `BSDCube2FE4` holds for `aₙ(W_p)` (`thetaFE_two`); the continuation package `ContE` of
    `BridgeBSDeL` follows from `LamP_continuationE`;
  * **`cube_FE2`**: an entire `Λ` with `Λ(2 − s) = Λ(s)` (root number `+1`) and
    `Λ(s) = (√(9p²)/2π)^s Γ(s) L(W_p, s)` on `Re s > 3/2` (conductor `9p²`, from `32 e^{2ℓ} = 9p²`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDCubeFE
import TDLean.Millennium.BSDCube2FE4

namespace TDLean.Audit.BridgeBSDCube2FE

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Audit.BridgeBSDCubeFE (kC aC)

section

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)

include hp hp2 in
theorem p_oddK : p % 2 = 1 := by
  by_contra h
  rcases hp.2 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega

include hp hp2 in
theorem kC_eqK : 4 * kC p + 1 = SX.CS.Ec p := by
  obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by have := p_oddK hp hp2; omega⟩
  unfold kC SX.CS.Ec
  have e : -(27 * ((2 * j + 1 : ℕ) : ℤ) ^ 2 + 1) = 4 * (-(27 * (j : ℤ) ^ 2 + 27 * j + 7)) := by
    push_cast; ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast; ring

include hp hp9 hp2 in
theorem th_aCK (m : ℕ) : SX.thetaG (SX.chiI p) (m + 1) = 2 * aC p (m + 1) := by
  have h := (SXT.L_WX_cont (kC p)).1 m
  rw [kC_eqK hp hp2, SX.CS.thetaG_cube hp (by omega) hp2] at h
  exact h

include hp hp9 hp2 in
theorem aC_bdK : MCx.CBd (aC p) 4 := fun m => by
  have h := SX.CS.tI_bdK hp hp9 hp2 m
  rw [th_aCK hp hp9 hp2, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

/-- The scale `ℓ`, `32 e^{2ℓ} = 9p²`. -/
abbrev scPK : MCx.ScaleE := SX.CS.scK p (SX.CS.p_ge5K hp hp9 hp2)

theorem thetaFE_aCK : MCx.ThetaFEPE (scPK hp hp9 hp2) 1 (aC p) (aC_bdK hp hp9 hp2) :=
  SX.CS.thetaFE_two (th_aCK hp hp9 hp2) (SX.CS.tI_bdK hp hp9 hp2) (aC_bdK hp hp9 hp2) (SX.CS.thetaFE_CK hp hp9 hp2)

theorem cont_aCK : BridgeBSDeL.ContE (scPK hp hp9 hp2) (aC p) (aC_bdK hp hp9 hp2) (SX.WXc (kC p)) := by
  have h := MCx.LamP_continuationE (scPK hp hp9 hp2) 1 (aC p) (aC_bdK hp hp9 hp2) rfl (thetaFE_aCK hp hp9 hp2)
  exact ⟨fun _ => rfl, h.1, fun hσ hS => h.2.2 hσ hS⟩

/-- `Λ_p` on `ℂ`. -/
noncomputable abbrev LamCK : ℂ → ℂ := BridgeBSDeL.LclE (scPK hp hp9 hp2) (aC_bdK hp hp9 hp2)

/-- **`Λ_p(2 − s) = Λ_p(s)`**. -/
theorem LamCK_feq (s : ℂ) : LamCK hp hp9 hp2 (2 - s) = LamCK hp hp9 hp2 s := by
  have h := toC_respects ((MCx.LamP_continuationE (scPK hp hp9 hp2) 1 (aC p) (aC_bdK hp hp9 hp2) rfl
    (thetaFE_aCK hp hp9 hp2)).2.1 (ofC s))
  rw [toC_mul, BridgeBSD800.toC_ofZ] at h
  unfold LamCK BridgeBSDeL.LclE
  rw [Int.cast_one, one_mul] at h
  rw [← h]
  refine toC_respects (BridgeBSDeL.LamE_respects _ _ _ _ (cx_eqv_iff.2 ?_))
  rw [toC_ofC, toC_add, toC_neg, BridgeBSD800.toC_two, toC_ofC]
  ring

/-- The scale `√(9p²)/2π`. -/
noncomputable def xCK (p : ℕ) : ℝ := Real.sqrt (9 * (p : ℝ) ^ 2) / (2 * Real.pi)

theorem scale_eqCK : (32 : ℝ) * Real.exp (2 * toReal (scPK hp hp9 hp2).ℓ) = 9 * (p : ℝ) ^ 2 := by
  have h := eqv_iff.1 (SX.CS.scK_N (p := p) (SX.CS.p_ge5K hp hp9 hp2))
  rw [toReal_mul, toReal_ofQ, toReal_ofQ, qR_mq', qR_mq', toReal_exp, toReal_add] at h
  rw [two_mul]
  push_cast at h ⊢
  linarith

include hp hp9 hp2 in
theorem xCK_pos : 0 < xCK p := by
  have h5 := SX.CS.p_ge5K hp hp9 hp2
  unfold xCK
  have : (0 : ℝ) < 9 * (p : ℝ) ^ 2 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    nlinarith
  have := Real.sqrt_pos.2 this
  positivity

theorem log_xCK : Real.log (xCK p) = toReal (scPK hp hp9 hp2).ℓ - toReal MCx.lB := by
  have hN := scale_eqCK hp hp9 hp2
  have hN0 : (0 : ℝ) < 9 * (p : ℝ) ^ 2 := by rw [← hN]; positivity
  unfold xCK
  rw [BridgeBSDCx.toReal_lB, Real.log_div (Real.sqrt_pos.2 hN0).ne' (by positivity),
    Real.log_sqrt hN0.le, ← hN,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; ring
  rw [h32]
  ring

theorem LamCK_eq_L {s : ℂ} (hs : 3 / 2 < s.re) :
    LamCK hp hp9 hp2 s = ((xCK p : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.WXc (kC p)) s := by
  have h := BridgeBSDeL.FE_eq_L _ _ (cont_aCK hp hp9 hp2) hs
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold BridgeBSDeL.FE at h
  have hx : ((xCK p : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE (scPK hp hp9 hp2)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (xCK_pos hp hp9 hp2).ne'),
      ← Complex.ofReal_log (xCK_pos hp hp9 hp2).le, log_xCK hp hp9 hp2, BridgeBSDeL.kappaE, toReal_add, toReal_neg,
      ← Complex.exp_add]
    rw [← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [← h]
  unfold LamCK
  calc BridgeBSDeL.LclE (scPK hp hp9 hp2) (aC_bdK hp hp9 hp2) s
      = BridgeBSDeL.LclE (scPK hp hp9 hp2) (aC_bdK hp hp9 hp2) s *
          (((xCK p : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE (scPK hp hp9 hp2))) *
          (Complex.Gamma s * (Complex.Gamma s)⁻¹) := by rw [hx, mul_inv_cancel₀ hG]; ring
    _ = _ := by ring

end

/-- **The functional equation of `x³ + y³ = p`**, `p ≡ 2 (mod 9)` prime, `p ≠ 2`: the completed
`L`-function `Λ(s) = (√(9p²)/2π)^s Γ(s) L(W, s)` of the minimal model `W = y² + y = x³ − (27p² + 1)/4`
(mathlib's `L`-series, on `Re s > 3/2`) continues to an entire function with `Λ(2 − s) = Λ(s)`:
conductor `9p²`, root number `+1`. -/
theorem cube_FE2 (p : ℕ) (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (9 * (p : ℝ) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) s :=
  ⟨LamCK hp hp9 hp2, BridgeBSDeL.differentiable_LclE _ _ (cont_aCK hp hp9 hp2), LamCK_feq hp hp9 hp2,
    fun _ hs => LamCK_eq_L hp hp9 hp2 hs⟩

end TDLean.Audit.BridgeBSDCube2FE

/-- info: 'TDLean.Audit.BridgeBSDCube2FE.cube_FE2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCube2FE.cube_FE2
