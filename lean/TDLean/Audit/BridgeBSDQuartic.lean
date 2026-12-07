/-
  TDLean.Audit.BridgeBSDQuartic -- **`ContinuationHyp` for every quartic twist `y² = x³ − Dx`**,
  `D ≠ 0` fourth-power-free, unconditionally (classical).

  The choice-free `QTh.L_WD_cont` (`BSDQCont`) gives an entire `Λ_D` with
  `Λ_D(w) = e^{−w(lB − log p)} Γ(w) Σ aₙ(W_D) n^{−w}` on `Re w > 3` (`p = 2|D|`). Read on `ℂ`:

  * `FD D s = Λ_D(s) · e^{s(lB − log p)} / Γ(s)` is entire (`differentiable_FD`);
  * `FD_eq_L`: `FD D = BSD.L (QT.WD D)` on `Re s > 3/2` (on `Re s > 4` from the Mellin identity and
    `aN_eq`, then by the identity theorem, `L` being analytic on `Re s > 3/2`);
  * `contAt_WD`: `ContAt (QT.WD D)` for every `D ≠ 0`;
  * **`ledger_quartic_cont`**: `ContinuationHyp (ED D)` for every fourth-power-free `D ≠ 0`, at the
    minimal model `QT.WD D` (`BSDQMinimal.WD_minimal`).

  No Gauss-sum or theta hypothesis is used: the dual side of the theta transformation is carried
  as a finite combination of dual thetas (`BSDQTheta1.PhiU_feq`). The functional equation
  `Λ_D(2 − w) = ε_D Λ_D(w)` is not part of this bridge.
-/
import TDLean.Audit.BridgeBSDnL
import TDLean.Audit.BSDQMinimal
import TDLean.Millennium.BSDQCont

namespace TDLean.Audit.BridgeBSDQuartic

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp

section

variable {D : ℤ} (hD0 : D ≠ 0)
include hD0

/-- `Λ_D` read on `ℂ`. -/
noncomputable def LclD (z : ℂ) : ℂ := toC (QTh.LamD D hD0 (ofC z))

theorem differentiable_LclD : Differentiable ℂ (LclD hD0) :=
  differentiable_of_holo (fun _ _ e => QTh.LamD_respects D hD0 e) (QTh.L_WD_cont D hD0).2.1

/-- `lB − log 2|D|`. -/
noncomputable def kappaD (D : ℤ) : ℝ := toReal MCx.lB - Real.log (QT.pQ D : ℕ)

/-- **The classical continuation**: `F_D(s) = Λ_D(s) · e^{s(lB − log 2|D|)} / Γ(s)`. -/
noncomputable def FD (s : ℂ) : ℂ :=
  LclD hD0 s * Complex.exp (s * kappaD D) * (Complex.Gamma s)⁻¹

theorem differentiable_FD : Differentiable ℂ (FD hD0) :=
  ((differentiable_LclD hD0).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

theorem tcQ_eq_an (m : ℕ) : QT.thetaCoeffQ D (m + 1) = an (QT.WD D) (m + 1) := by
  rw [(QTh.L_WD_cont D hD0).1 m, aN_eq _ (Nat.succ_pos m)]

theorem toC_termD (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (QT.thetaCoeffQ D (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an (QT.WD D) n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    tcQ_eq_an hD0, div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

theorem toC_LBD {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (QT.thetaCoeffQ D) (QTh.tcQ_bd hD0) hσ) = L (QT.WD D) (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an (QT.WD D) n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound (QTh.tcQ_bd hD0) hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound (QTh.tcQ_bd hD0) hσ)
    simpa only [toC_termD hD0] using this
  have hL : L (QT.WD D) (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_termD hD0] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

theorem FD_eq_of_re {z : ℂ} (hz : 4 < z.re) : FD hD0 z = L (QT.WD D) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((QTh.L_WD_cont D hD0).2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBD hD0, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FD LclD
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (QT.pQ D - 1)) : ℂ))) * Complex.Gamma z *
      L (QT.WD D) z * Complex.exp (z * kappaD D) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (QT.pQ D - 1)) : ℂ))) *
        Complex.exp (z * kappaD D)) * L (QT.WD D) z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by
    ring
  have hN : 1 ≤ QT.pQ D := QTh.pQ_pos hD0
  rw [e, kappaD, BridgeBSDnL.exp_kappaN hN, mul_inv_cancel₀ hG, one_mul, mul_one]

/-- **`F_D = BSD.L (QT.WD D)` on `Re s > 3/2`**, for every `D ≠ 0`. -/
theorem FD_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : FD hD0 s = L (QT.WD D) s := by
  have hU : FD hD0 =ᶠ[𝓝 (5 : ℂ)] L (QT.WD D) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FD_eq_of_re hD0 hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FD hD0).analyticAt z)
    (BridgeBSD800.L_analyticOnNhd (QT.WD D))
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-- **`L(y² = x³ − Dx, s)` continues to an entire function**, every `D ≠ 0`. -/
theorem contAt_WD : ContAt (QT.WD D) :=
  ⟨FD hD0, differentiable_FD hD0, fun _ hs => FD_eq_L hD0 hs⟩

end

/-- **`ContinuationHyp` for every quartic twist**: `E_D : y² = x³ − Dx`, `D ≠ 0` fourth-power-free,
at the global minimal model `QT.WD D`. -/
theorem ledger_quartic_cont : ∀ D : ℤ, D ≠ 0 → BSDQMinimal.FourthPowerFree D →
    ContinuationHyp (BSDQMinimal.ED D) := fun D hD0 hD4 =>
  ⟨QT.WD D, BSDQMinimal.WD_minimal D hD0 hD4, contAt_WD hD0⟩

end TDLean.Audit.BridgeBSDQuartic

/-- info: 'TDLean.Audit.BridgeBSDQuartic.FD_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDQuartic.FD_eq_L

/-- info: 'TDLean.Audit.BridgeBSDQuartic.contAt_WD' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDQuartic.contAt_WD

/-- info: 'TDLean.Audit.BridgeBSDQuartic.ledger_quartic_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDQuartic.ledger_quartic_cont
