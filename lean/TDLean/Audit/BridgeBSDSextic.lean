/-
  TDLean.Audit.BridgeBSDSextic -- **`ContinuationHyp` for the sextic twists `y² = x³ + D`**,
  `D ≠ 0` sixth-power-free, `D ≢ 16 (mod 64)`, unconditionally (classical).

  The choice-free `SXT.L_ED_cont` (`BSDSCont`) gives an entire `Λ_D` with
  `Λ_D(w) = e^{−w(lB − log 2M)} Γ(w) Σ 2aₙ(E_D) n^{−w}` on `Re w > 3` (`M = 18|D|`). Read on `ℂ`:

  * `FE D s = Λ_D(s) · e^{s(lB − log 2M)} / (2Γ(s))` is entire (`differentiable_FE`);
  * `FE_eq_L`: `FE D = BSD.L (SX.ED D)` on `Re s > 3/2`;
  * `contAt_ED`: `ContAt (SX.ED D)` for every `D ≠ 0`;
  * **`ledger_sextic_cont`**: `ContinuationHyp (EQ D)` for every sixth-power-free `D ≠ 0` with
    `D ≢ 16 (mod 64)`, at the minimal model `WS D = SX.ED D` (`BSDSMinimal.ED_minimal`).

  Not covered: `D ≡ 16 (mod 64)`. There the minimal model is `WS D = WX ((D − 16)/64)`
  (`y² + y = x³ + k`), which has good reduction at `2` (`a₂ = 0`, `a₄ = −2`), while `y² = x³ + D` is
  bad at `2` (`a_{2^k} = 0`). So `L(WX k, s) = L(E_D, s) / (1 + 2^{1−2s})`, and the entire
  continuation of `L(WX k)` does not follow from that of `L(E_D)`: it needs the Hecke character
  unramified at `2` (or the vanishing of `L(E_D)` on the poles `Re s = 1/2` of the Euler factor).
-/
import TDLean.Audit.BridgeBSDnL
import TDLean.Audit.BSDSMinimal
import TDLean.Millennium.BSDSCont

namespace TDLean.Audit.BridgeBSDSextic

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp

section

variable {D : ℤ} (hD0 : D ≠ 0)
include hD0

/-- `Λ_D` read on `ℂ`. -/
noncomputable def LclE (z : ℂ) : ℂ := toC (SXT.LamE D hD0 (ofC z))

theorem differentiable_LclE : Differentiable ℂ (LclE hD0) :=
  differentiable_of_holo (fun _ _ e => SXT.LamE_respects D hD0 e) (SXT.L_ED_cont D hD0).2.1

/-- `lB − log 2M`, `M = 18|D|`. -/
noncomputable def kappaE (D : ℤ) : ℝ := toReal MCx.lB - Real.log (2 * SX.MS D : ℕ)

/-- **The classical continuation**: `F_D(s) = Λ_D(s) · e^{s(lB − log 2M)} / (2Γ(s))`. -/
noncomputable def FE (s : ℂ) : ℂ :=
  LclE hD0 s * Complex.exp (s * kappaE D) * (Complex.Gamma s)⁻¹ * (2 : ℂ)⁻¹

theorem differentiable_FE : Differentiable ℂ (FE hD0) :=
  (((differentiable_LclE hD0).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul
      Complex.differentiable_one_div_Gamma).mul (differentiable_const _)

theorem tS_eq_an (m : ℕ) : SX.thetaS D (m + 1) = 2 * an (SX.ED D) (m + 1) := by
  rw [(SXT.L_ED_cont D hD0).1 m, aN_eq _ (Nat.succ_pos m)]

theorem toC_termE (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (SX.thetaS D (m + 1)) * Cx.npow s m) =
      2 * LSeries.term (fun n => (an (SX.ED D) n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    tS_eq_an hD0, div_eq_mul_inv, Complex.cpow_neg]
  push_cast; ring

theorem toC_LBE {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (SX.thetaS D) (SXT.tS_bd hD0) hσ) = 2 * L (SX.ED D) (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an (SX.ED D) n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound (SXT.tS_bd hD0) hσ)
  have hsum2 : Summable (fun n => 2 * f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound (SXT.tS_bd hD0) hσ)
    simpa only [toC_termE hD0] using this
  have hsum : Summable (fun n => f (n + 1)) := (summable_mul_left_iff two_ne_zero).mp hsum2
  have hL : L (SX.ED D) (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), 2 * f (n + 1)) atTop
      (𝓝 (2 * ∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hsum.hasSum.mul_left 2).tendsto_sum_nat
  simp only [toC_termE hD0] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

theorem FE_eq_of_re {z : ℂ} (hz : 4 < z.re) : FE hD0 z = L (SX.ED D) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((SXT.L_ED_cont D hD0).2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBE hD0, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FE LclE
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (2 * SX.MS D - 1)) : ℂ))) *
      Complex.Gamma z * (2 * L (SX.ED D) z) * Complex.exp (z * kappaE D) *
        (Complex.Gamma z)⁻¹ * (2 : ℂ)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (2 * SX.MS D - 1)) : ℂ))) *
        Complex.exp (z * kappaE D)) * L (SX.ED D) z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) *
          (2 * (2 : ℂ)⁻¹) := by
    ring
  have hN : 1 ≤ 2 * SX.MS D := by have := SXT.MS_pos hD0; omega
  rw [e, kappaE, BridgeBSDnL.exp_kappaN hN, mul_inv_cancel₀ hG,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_mul, mul_one, mul_one]

/-- **`F_D = BSD.L (SX.ED D)` on `Re s > 3/2`**, for every `D ≠ 0`. -/
theorem FE_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : FE hD0 s = L (SX.ED D) s := by
  have hU : FE hD0 =ᶠ[𝓝 (5 : ℂ)] L (SX.ED D) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FE_eq_of_re hD0 hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FE hD0).analyticAt z)
    (BridgeBSD800.L_analyticOnNhd (SX.ED D))
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-- **`L(y² = x³ + D, s)` continues to an entire function**, every `D ≠ 0`. -/
theorem contAt_ED : ContAt (SX.ED D) :=
  ⟨FE hD0, differentiable_FE hD0, fun _ hs => FE_eq_L hD0 hs⟩

end

theorem WS_eq_ED {D : ℤ} (hex : ¬ D % 64 = 16) : BSDSMinimal.WS D = SX.ED D := by
  unfold BSDSMinimal.WS; rw [if_neg hex]

/-- **`ContinuationHyp` for the sextic twists** `y² = x³ + D`, `D ≠ 0` sixth-power-free,
`D ≢ 16 (mod 64)`, at the global minimal model `WS D = SX.ED D`. -/
theorem ledger_sextic_cont : ∀ D : ℤ, D ≠ 0 → BSDSMinimal.SixthPowerFree D → ¬ D % 64 = 16 →
    ContinuationHyp (BSDSMinimal.EQ D) := fun D hD0 hD6 hex =>
  ⟨BSDSMinimal.WS D, by rw [WS_eq_ED hex]; exact BSDSMinimal.ED_minimal D hD0 hD6 hex,
    by rw [WS_eq_ED hex]; exact contAt_ED hD0⟩

end TDLean.Audit.BridgeBSDSextic

/-- info: 'TDLean.Audit.BridgeBSDSextic.FE_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSextic.FE_eq_L

/-- info: 'TDLean.Audit.BridgeBSDSextic.contAt_ED' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSextic.contAt_ED

/-- info: 'TDLean.Audit.BridgeBSDSextic.ledger_sextic_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSextic.ledger_sextic_cont
