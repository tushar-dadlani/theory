/-
  TDLean.Audit.BridgeBSDQuarticFE -- **the functional equation of `L(y² = x³ − Dx, s)` on `ℂ`**, for every
  `D ≠ 0` fourth-power-free (classical).

  The choice-free `QG.LamD_feq` (`BSDQFE4`) gives an entire `Λ_D` with `Λ_D(2 − w) = ε_D Λ_D(w)` and
  `Λ_D(w) = e^{−w(lB − ℓ)} Γ(w) Σ aₙ n^{−w}` on `Re w > 3`, where `32 e^{2ℓ} = N_D` (`QG.scD_ND`).
  Read on `ℂ`:

  * `LclDE_feq`: `Λ_D(2 − s) = ε_D Λ_D(s)` for every `s ∈ ℂ`;
  * `LclDE_eq_L`: `Λ_D(s) = (√N_D / 2π)^s Γ(s) L(W_D, s)` on `Re s > 3/2` (on `Re s > 4` from the
    Mellin identity and `BridgeBSDQuartic.toC_LBD`, then by the identity theorem; `L(W_D, ·)` is
    mathlib's `L`-series of the minimal model `QT.WD D`, continued by `BridgeBSDQuartic.FD_eq_L`);
  * **`quartic_FE`**: there is an entire `Λ` with `Λ(2 − s) = ε_D Λ(s)`, `ε_D = ±1`, and
    `Λ(s) = (√N_D/2π)^s Γ(s) L(W_D, s)` on `Re s > 3/2`, with `N_D = 2^{a₂} r²` and `ε_D` the explicit
    conductor and root number of `BSDQEps`; `F_D = Λ / ((√N_D/2π)^s Γ(s))` is the entire continuation
    `BridgeBSDQuartic.FD` of `L(W_D, s)`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDQuartic
import TDLean.Millennium.BSDQFE4

namespace TDLean.Audit.BridgeBSDQuarticFE

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp

section

variable {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs)

include hD0 in
theorem LamDE_respects {z w : Cx} (e : Cx.Eqv z w) : Cx.Eqv (QG.LamDE D hD0 z) (QG.LamDE D hD0 w) := by
  unfold QG.LamDE MCx.LamPE
  exact Cx.add_respects (MCx.IvCP_respectsE _ _ _ e)
    (Cx.mul_respects (Cx.eqv_refl _) (MCx.IvCP_respectsE _ _ _ (Cx.add_respects (Cx.eqv_refl _) (Cx.neg_respects e))))

/-- `Λ_D` read on `ℂ`. -/
noncomputable def LclDE (z : ℂ) : ℂ := toC (QG.LamDE D hD0 (ofC z))

include hD0 hfree in
theorem differentiable_LclDE : Differentiable ℂ (LclDE hD0) :=
  differentiable_of_holo (fun _ _ e => LamDE_respects hD0 e) (QG.LamD_feq hD0 hfree).1

include hD0 hfree in
/-- **`Λ_D(2 − s) = ε_D Λ_D(s)`** on `ℂ`. -/
theorem LclDE_feq (s : ℂ) : LclDE hD0 (2 - s) = (QG.epsD D : ℂ) * LclDE hD0 s := by
  have h := toC_respects ((QG.LamD_feq hD0 hfree).2.1 (ofC s))
  rw [toC_mul, BridgeBSD800.toC_ofZ] at h
  unfold LclDE
  rw [← h]
  refine toC_respects (LamDE_respects hD0 (cx_eqv_iff.2 ?_))
  rw [toC_ofC, toC_add, toC_neg, BridgeBSD800.toC_two, toC_ofC]
  ring

/-- The scale `√N_D / 2π`. -/
noncomputable def xD (D : ℤ) : ℝ := Real.sqrt (QG.ND D) / (2 * Real.pi)

include hD0 hfree in
theorem scale_eq : (32 : ℝ) * Real.exp (2 * toReal (QG.scD D).ℓ) = (QG.ND D : ℝ) := by
  have h := eqv_iff.1 (QG.scD_ND hD0 hfree)
  rw [toReal_mul, toReal_ofQ, toReal_ofQ, qR_mq', qR_mq', toReal_exp, toReal_add] at h
  rw [two_mul]
  push_cast at h ⊢
  exact h

include hD0 hfree in
theorem xD_pos : 0 < xD D := by
  have hN : (0 : ℝ) < QG.ND D := by rw [← scale_eq hD0 hfree]; positivity
  unfold xD
  have := Real.sqrt_pos.2 hN
  positivity

include hD0 hfree in
theorem log_xD : Real.log (xD D) = toReal (QG.scD D).ℓ - toReal MCx.lB := by
  have hN := scale_eq hD0 hfree
  have hN0 : (0 : ℝ) < QG.ND D := by rw [← hN]; positivity
  unfold xD
  rw [BridgeBSDCx.toReal_lB, Real.log_div (Real.sqrt_pos.2 hN0).ne' (by positivity), Real.log_sqrt hN0.le, ← hN,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; ring
  rw [h32]
  ring

include hD0 hfree in
theorem exp_kappa (z : ℂ) :
    Complex.exp (-(z * (toReal (MCx.lB + -(QG.scD D).ℓ) : ℂ))) = ((xD D : ℝ) : ℂ) ^ z := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (xD_pos hD0 hfree).ne'),
    ← Complex.ofReal_log (xD_pos hD0 hfree).le, log_xD hD0 hfree, toReal_add, toReal_neg]
  congr 1
  push_cast
  ring

include hD0 hfree in
theorem LclDE_eq_of_re {z : ℂ} (hz : 4 < z.re) :
    LclDE hD0 z = ((xD D : ℝ) : ℂ) ^ z * Complex.Gamma z * L (QT.WD D) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((QG.LamD_feq hD0 hfree).2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    BridgeBSDQuartic.toC_LBD hD0, toC_ofC] at h
  unfold LclDE
  rw [h, exp_kappa hD0 hfree]

include hD0 hfree in
/-- **`Λ_D(s) = (√N_D/2π)^s Γ(s) L(W_D, s)` on `Re s > 3/2`.** -/
theorem LclDE_eq_L {s : ℂ} (hs : 3 / 2 < s.re) :
    LclDE hD0 s = ((xD D : ℝ) : ℂ) ^ s * Complex.Gamma s * L (QT.WD D) s := by
  have hO : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : AnalyticOnNhd ℂ (fun s => ((xD D : ℝ) : ℂ) ^ s * Complex.Gamma s * L (QT.WD D) s)
      {s : ℂ | 3 / 2 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_) hO
    have hs' : 3 / 2 < s.re := hs
    refine ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (xD_pos hD0 hfree).ne'))).mul
      (Complex.differentiableAt_Gamma s fun m h => ?_)).mul
      ((BridgeBSD800.L_analyticOnNhd (QT.WD D) s hs).differentiableAt)
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hU : LclDE hD0 =ᶠ[𝓝 (5 : ℂ)] (fun s => ((xD D : ℝ) : ℂ) ^ s * Complex.Gamma s * L (QT.WD D) s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact LclDE_eq_of_re hD0 hfree hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_LclDE hD0 hfree).analyticAt z) hg
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

end

/-- **The functional equation of the quartic twists `y² = x³ − Dx`**, every `D ≠ 0` fourth-power-free:
the completed `L`-function `Λ(s) = (√N_D/2π)^s Γ(s) L(W_D, s)` (mathlib's `L`-series of the minimal model
`QT.WD D`, on `Re s > 3/2`) continues to an entire function with `Λ(2 − s) = ε_D Λ(s)`, where
`N_D = 2^{a₂} r²` and `ε_D = ±1` are the explicit conductor and root number of `BSDQEps`. -/
theorem quartic_FE (D : ℤ) (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (QG.epsD D : ℂ) * Λ s) ∧
      (QG.epsD D = 1 ∨ QG.epsD D = -1) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (QG.ND D) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L (QT.WD D) s :=
  ⟨LclDE hD0, differentiable_LclDE hD0 hfree, LclDE_feq hD0 hfree, QG.epsD_pm hD0 hfree,
    fun _ hs => LclDE_eq_L hD0 hfree hs⟩

end TDLean.Audit.BridgeBSDQuarticFE

/-- info: 'TDLean.Audit.BridgeBSDQuarticFE.LclDE_feq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDQuarticFE.LclDE_feq

/-- info: 'TDLean.Audit.BridgeBSDQuarticFE.LclDE_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDQuarticFE.LclDE_eq_L

/-- info: 'TDLean.Audit.BridgeBSDQuarticFE.quartic_FE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDQuarticFE.quartic_FE
