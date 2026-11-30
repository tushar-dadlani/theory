/-
  TDLean.Audit.BridgeBSDCx -- **the choice-free completed `L(y² = x³ − x, s)` is `Theta.Lambda`**.

  The Constructive tower builds `Λ_E = MCx.LamE` (`Millennium/BSDMellinCx3`) with no
  `Classical.choice`: holomorphic on every disk, `Λ_E(2 − w) = Λ_E(w)`, and
  `Λ_E(w) = e^{−w lB} Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)` (`MCx.L_W32_continuation`), with the
  certificate `Re Λ_E(1) ≥ 1/4` (`MCx.LamE_one_ge`, `Millennium/BSDLOneCx2`). Here, through
  `toC : Cx → ℂ`:

  * `toReal_cos`, `toReal_pi`, `toReal_lB`: `R.cos`, `R.pi` and `lB = log π − (3/2) log 2` are
    mathlib's;
  * `toC_LamE_of_re`: on `Re z > 4`, `toC (LamE (ofC z)) = Theta.Lambda z` (from `toC_Gam`,
    `toC_Lsharp`, `Theta.Lambda_eq`, `Theta.L_W32_eq`);
  * `tower_eq_Lambda`: `z ↦ toC (LamE (ofC z))` is entire (`differentiable_of_holo`), so by the
    identity theorem it is `Theta.Lambda` everywhere;
  * **`toC_LamE`**: `toC (LamE w) = Theta.Lambda (toC w)` for every tower `w`;
  * **`Lambda_one_eq`**, **`Lambda_one_re_ge`**, **`Lambda_one_norm_ge`**: `Λ(1) = toC (LamE 1)`,
    `Re Λ(1) ≥ 1/4`, `‖Λ(1)‖ ≥ 1/4`;
  * **`Lcont_one_ne_zero_of_tower`**, **`analyticOrderAt_Lcont_one_of_tower`**: `L(E, 1) ≠ 0` and
    the analytic rank `0`, for mathlib's continuation `Theta.Lcont`, derived from the tower's
    certificate (independent of the classical certificate in `Millennium/BSDLOneGlue`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxGamma
import TDLean.Audit.BridgeCxHolo
import TDLean.Audit.BridgeBSDL
import TDLean.Millennium.BSDThetaGlue
import TDLean.Millennium.BSDLOneCx2
import TDLean.Millennium.BSDTheta
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Audit.BridgeBSDCx

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD

/-! ## `cos`, `π` and `lB` -/

theorem toC_I : toC Cx.I = Complex.I := by
  show (⟨toReal (R.ofQ 0), toReal (R.ofQ 1)⟩ : ℂ) = Complex.I
  rw [toReal_ofQ, toReal_ofQ, qR_zero', qR_one']
  rfl

theorem toReal_cos (x : R) : toReal (R.cos x) = Real.cos (toReal x) := by
  have h := toC_respects (Cx.exp_I_ofR x)
  rw [toC_exp, toC_mul, toC_I, toC_ofR] at h
  have := congrArg Complex.re h
  rw [mul_comm, Complex.exp_ofReal_mul_I_re] at this
  exact this.symm

theorem qR_two' : qR (2 : Q) = 2 := by show ((2 : Int) : ℝ) / ((1 : Nat) : ℝ) = 2; simp

theorem toReal_piHalf : toReal R.piHalf = Real.pi / 2 := by
  have hc := eqv_iff.1 R.cos_piHalf
  rw [toReal_cos, toReal_ofQ, qR_zero'] at hc
  have h1 := le_iff.1 R.one_le_piHalf
  rw [toReal_ofQ, qR_one'] at h1
  have h2 := le_iff.1 R.piHalf_le_two
  rw [toReal_ofQ, qR_two'] at h2
  exact Real.injOn_cos ⟨by linarith, by linarith [Real.two_le_pi]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hc.trans Real.cos_pi_div_two.symm)

/-- **The tower's `π` is `Real.pi`.** -/
theorem toReal_pi : toReal R.pi = Real.pi := by
  show toReal (R.piHalf + R.piHalf) = _
  rw [toReal_add, toReal_piHalf]; ring

theorem toReal_lpi : toReal R.lpi = Real.log Real.pi := by
  show toReal (R.log R.pi R.piPB) = _
  rw [toReal_log, toReal_pi]

theorem toReal_lB : toReal MCx.lB = Real.log Real.pi - 3 / 2 * Real.log 2 := by
  show toReal (R.lpi + -(R.ofQ (mq 3 * Q.invSucc 1) * R.lnat 1)) = _
  rw [toReal_add, toReal_neg, toReal_mul, toReal_ofQ, qR_mul, qR_mq', qR_invSucc, toReal_lnat,
    toReal_lpi]
  norm_num; ring

theorem log_cq : Real.log Theta.cq = -(3 / 2 * Real.log 2) := by
  have h32 : Real.log (Real.sqrt 32) = 5 / 2 * Real.log 2 := by
    rw [Real.log_sqrt (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast; ring
  rw [Theta.cq, Real.log_div (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne', h32]
  ring

/-- `e^{−z lB} = π^{−z} (2/√32)^{−z}`. -/
theorem exp_lB (z : ℂ) :
    Complex.exp (-(z * (toReal MCx.lB : ℂ))) =
      (Real.pi : ℂ) ^ (-z) / ((Theta.cq : ℝ) : ℂ) ^ z := by
  rw [cpow_pos Real.pi_pos, cpow_pos Theta.cq_pos, ← Complex.exp_sub, toReal_lB, log_cq]
  congr 1; push_cast; ring

/-! ## Agreement on `Re z > 4` -/

theorem LamE_respects (z w : Cx) (e : Cx.Eqv z w) : Cx.Eqv (MCx.LamE z) (MCx.LamE w) :=
  Cx.add_respects (MCx.IvC_respects _ _ e)
    (MCx.IvC_respects _ _ (Cx.add_respects (Cx.eqv_refl _) (Cx.neg_respects e)))

theorem toC_LamE_of_re {z : ℂ} (hz : 4 < z.re) : toC (MCx.LamE (ofC z)) = Theta.Lambda z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    show R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  rw [toC_respects (MCx.L_W32_continuation.2.2 hσ hS'), toC_mul, toC_mul, toC_exp, toC_neg,
    toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC, toC_Lsharp, toC_ofC,
    Theta.Lambda_eq (by linarith), Theta.L_W32_eq, exp_lB]
  ring

/-- The tower's `Λ_E`, read as a function on `ℂ`, is `Theta.Lambda` (identity theorem). -/
theorem tower_eq_Lambda : (fun z => toC (MCx.LamE (ofC z))) = Theta.Lambda := by
  have hf : Differentiable ℂ (fun z => toC (MCx.LamE (ofC z))) :=
    differentiable_of_holo LamE_respects MCx.L_W32_continuation.1
  have hU : (fun z => toC (MCx.LamE (ofC z))) =ᶠ[𝓝 (5 : ℂ)] Theta.Lambda := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact toC_LamE_of_re hz
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => Theta.differentiable_Lambda.analyticAt z) hU

/-- **The choice-free completed `L(y² = x³ − x, s)` is mathlib-classical `Theta.Lambda`.** -/
theorem toC_LamE (w : Cx) : toC (MCx.LamE w) = Theta.Lambda (toC w) := by
  rw [← congrFun tower_eq_Lambda (toC w)]
  exact toC_respects (LamE_respects _ _ (cx_eqv_iff.2 (toC_ofC _).symm))

/-! ## The value at `s = 1` -/

theorem toC_oneB : toC MCx.oneB = 1 := by
  show toC (Cx.ofR (R.ofQ (mq 1))) = 1
  rw [toC_ofR, toReal_ofQ, qR_mq']; push_cast; rfl

/-- **`Λ(1)` is the tower's `Λ_E(1)`.** -/
theorem Lambda_one_eq : Theta.Lambda 1 = toC (MCx.LamE MCx.oneB) := by
  rw [toC_LamE, toC_oneB]

/-- **`Re Λ(1) ≥ 1/4`**, from the tower's certificate `MCx.LamE_one_ge`. -/
theorem Lambda_one_re_ge : 1 / 4 ≤ (Theta.Lambda 1).re := by
  rw [Lambda_one_eq]
  have h := le_iff.1 MCx.LamE_one_ge
  rw [toReal_ofQ, qR_invSucc] at h
  norm_num at h
  exact h

/-- **`‖Λ(1)‖ ≥ 1/4`.** -/
theorem Lambda_one_norm_ge : 1 / 4 ≤ ‖Theta.Lambda 1‖ :=
  Lambda_one_re_ge.trans (Complex.re_le_norm _)

theorem Lambda_one_ne_zero : Theta.Lambda 1 ≠ 0 := fun h => by
  have := Lambda_one_norm_ge
  rw [h, norm_zero] at this
  norm_num at this

/-- **`L(E, 1) ≠ 0`** for mathlib's continuation, from the tower's certificate. -/
theorem Lcont_one_ne_zero_of_tower : Theta.Lcont 1 ≠ 0 := by
  rw [Theta.Lcont, Complex.cpow_one, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  exact mul_ne_zero (mul_ne_zero Lambda_one_ne_zero
    (Complex.ofReal_ne_zero.2 Theta.cq_pos.ne')) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)

/-- **The analytic rank of `y² = x³ − x` is `0`**, for mathlib's `Theta.Lcont`, from the tower. -/
theorem analyticOrderAt_Lcont_one_of_tower : analyticOrderAt Theta.Lcont 1 = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr Lcont_one_ne_zero_of_tower)

end TDLean.Audit.BridgeBSDCx

/-- info: 'TDLean.Audit.BridgeBSDCx.toC_LamE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCx.toC_LamE

/-- info: 'TDLean.Audit.BridgeBSDCx.tower_eq_Lambda' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCx.tower_eq_Lambda

/-- info: 'TDLean.Audit.BridgeBSDCx.Lambda_one_norm_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCx.Lambda_one_norm_ge

/-- info: 'TDLean.Audit.BridgeBSDCx.Lcont_one_ne_zero_of_tower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCx.Lcont_one_ne_zero_of_tower

/-- info: 'TDLean.Audit.BridgeBSDCx.analyticOrderAt_Lcont_one_of_tower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCx.analyticOrderAt_Lcont_one_of_tower
