/-
  TDLean.Audit.BridgeBSDSexticGap -- **`ContinuationHyp` for every sextic twist `y² = x³ + D`,
  `D ≠ 0`**, and for every cube-sum curve `x³ + y³ = N`, unconditionally (classical).

  This closes the gap left by `BridgeBSDSextic` (`D ≡ 16 mod 64`). There the minimal model is
  `WS D = WX k` (`y² + y = x³ + k`, `D = 64k + 16`), good at `2`. The choice-free
  `SXT.L_WX_cont` (`BSDSXCont`) gives an entire `Λ_k` built from the Hecke character `ψ̃` of
  `ℤ[ω]` unramified at `2` (`BSDSXChar`: `ψ̃ = ψ_D` away from `2`, `ψ̃(−2) = −2`), with
  `Λ_k(w) = e^{−w(lB − log 2M)} Γ(w) Σ 2aₙ(WX k) n^{−w}` on `Re w > 3` (`M = 18|D|`). Read on `ℂ`:

  * `FX k s = Λ_k(s) · e^{s(lB − log 2M)} / (2Γ(s))` is entire, `= BSD.L (WX k)` on `Re s > 3/2`;
  * **`contAt_WX`**: `ContAt (WX k)` for every `k`;
  * **`ledger_sextic_cont_all`**: `ContinuationHyp (EQ D)` for every sixth-power-free `D ≠ 0`
    (at the minimal model `WS D`, `BSDSMinimal.WS_minimal`);
  * **`ledger_sextic_cont_every`**: `ContinuationHyp (EQ D)` for **every** `D ≠ 0`
    (`EQ (u⁶D') = C • EQ D'`, and `ContinuationHyp` is invariant under `C •`);
  * **`ledger_cubesum_cont`**: `ContinuationHyp (EQ (−432N²))` for every `N ≠ 0`; `EQ (−432N²)`
    is the Weierstrass model of `x³ + y³ = N` (`cubesum_map`: `X = 12N/(x + y)`,
    `Y = 36N(x − y)/(x + y)`). E.g. `N = 1729`.
-/
import TDLean.Audit.BridgeBSDSextic
import TDLean.Millennium.BSDSXCont

namespace TDLean.Audit.BridgeBSDSexticGap

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open WeierstrassCurve

section

variable (k : ℤ)

/-- `Λ_k` read on `ℂ`. -/
noncomputable def LclX (z : ℂ) : ℂ := toC (SXT.LamX k (ofC z))

theorem differentiable_LclX : Differentiable ℂ (LclX k) :=
  differentiable_of_holo (fun _ _ e => SXT.LamX_respects k e) (SXT.L_WX_cont k).2.1

/-- `lB − log 2M`, `M = 18|D|`, `D = 16(4k + 1)`. -/
noncomputable def kappaX (k : ℤ) : ℝ := toReal MCx.lB - Real.log (2 * SX.MS (SXT.DX k) : ℕ)

/-- **The classical continuation**: `F_k(s) = Λ_k(s) · e^{s(lB − log 2M)} / (2Γ(s))`. -/
noncomputable def FX (s : ℂ) : ℂ :=
  LclX k s * Complex.exp (s * kappaX k) * (Complex.Gamma s)⁻¹ * (2 : ℂ)⁻¹

theorem differentiable_FX : Differentiable ℂ (FX k) :=
  (((differentiable_LclX k).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul
      Complex.differentiable_one_div_Gamma).mul (differentiable_const _)

theorem tX_eq_an (m : ℕ) :
    SX.thetaG (SX.chiX (4 * k + 1)) (m + 1) = 2 * an (SX.WXc k) (m + 1) := by
  rw [(SXT.L_WX_cont k).1 m, aN_eq _ (Nat.succ_pos m)]

theorem toC_termX (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (SX.thetaG (SX.chiX (4 * k + 1)) (m + 1)) * Cx.npow s m) =
      2 * LSeries.term (fun n => (an (SX.WXc k) n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    tX_eq_an k, div_eq_mul_inv, Complex.cpow_neg]
  push_cast; ring

theorem toC_LBX {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (SX.thetaG (SX.chiX (4 * k + 1))) (SXT.tX_bd k) hσ) = 2 * L (SX.WXc k) (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an (SX.WXc k) n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound (SXT.tX_bd k) hσ)
  have hsum2 : Summable (fun n => 2 * f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound (SXT.tX_bd k) hσ)
    simpa only [toC_termX k] using this
  have hsum : Summable (fun n => f (n + 1)) := (summable_mul_left_iff two_ne_zero).mp hsum2
  have hL : L (SX.WXc k) (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), 2 * f (n + 1)) atTop
      (𝓝 (2 * ∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hsum.hasSum.mul_left 2).tendsto_sum_nat
  simp only [toC_termX k] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

theorem FX_eq_of_re {z : ℂ} (hz : 4 < z.re) : FX k z = L (SX.WXc k) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((SXT.L_WX_cont k).2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBX k, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FX LclX
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (2 * SX.MS (SXT.DX k) - 1)) : ℂ))) *
      Complex.Gamma z * (2 * L (SX.WXc k) z) * Complex.exp (z * kappaX k) *
        (Complex.Gamma z)⁻¹ * (2 : ℂ)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (2 * SX.MS (SXT.DX k) - 1)) : ℂ))) *
        Complex.exp (z * kappaX k)) * L (SX.WXc k) z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) *
          (2 * (2 : ℂ)⁻¹) := by
    ring
  have hN : 1 ≤ 2 * SX.MS (SXT.DX k) := by have := SXT.MS_pos (SXT.DX_ne k); omega
  rw [e, kappaX, BridgeBSDnL.exp_kappaN hN, mul_inv_cancel₀ hG,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_mul, mul_one, mul_one]

/-- **`F_k = BSD.L (WX k)` on `Re s > 3/2`**, for every `k`. -/
theorem FX_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : FX k s = L (SX.WXc k) s := by
  have hU : FX k =ᶠ[𝓝 (5 : ℂ)] L (SX.WXc k) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FX_eq_of_re k hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FX k).analyticAt z)
    (BridgeBSD800.L_analyticOnNhd (SX.WXc k))
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-- **`L(y² + y = x³ + k, s)` continues to an entire function**, every `k`. -/
theorem contAt_WX : ContAt (BSDSMinimal.WX k) :=
  ⟨FX k, differentiable_FX k, fun _ hs => FX_eq_L k hs⟩

end

/-- **`ContinuationHyp` for every sixth-power-free sextic twist** `y² = x³ + D`, `D ≠ 0`, at the
global minimal model `WS D`. -/
theorem ledger_sextic_cont_all : ∀ D : ℤ, D ≠ 0 → BSDSMinimal.SixthPowerFree D →
    ContinuationHyp (BSDSMinimal.EQ D) := fun D hD0 hD6 => by
  by_cases hex : D % 64 = 16
  · refine ⟨BSDSMinimal.WS D, BSDSMinimal.WS_minimal D hD0 hD6, ?_⟩
    unfold BSDSMinimal.WS; rw [if_pos hex]
    exact contAt_WX _
  · exact BridgeBSDSextic.ledger_sextic_cont D hD0 hD6 hex

/-! ## Every `D ≠ 0`: invariance under changes of variables -/

theorem isModelOf_smul {W : WeierstrassCurve ℤ} {E : WeierstrassCurve ℚ} (C0 : VariableChange ℚ) :
    IsModelOf W (C0 • E) ↔ IsModelOf W E :=
  ⟨fun ⟨C, h⟩ => ⟨C * C0, by rw [mul_smul, h]⟩,
    fun ⟨C, h⟩ => ⟨C * C0⁻¹, by rw [mul_smul, inv_smul_smul, h]⟩⟩

theorem isMinimalModel_smul {W : WeierstrassCurve ℤ} {E : WeierstrassCurve ℚ}
    (C0 : VariableChange ℚ) : IsMinimalModel W (C0 • E) ↔ IsMinimalModel W E := by
  unfold IsMinimalModel
  simp only [isModelOf_smul]

theorem continuationHyp_smul {E : WeierstrassCurve ℚ} (C0 : VariableChange ℚ) :
    ContinuationHyp (C0 • E) ↔ ContinuationHyp E := by
  unfold ContinuationHyp
  simp only [isMinimalModel_smul]

/-- `y² = x³ + u⁶D` is `y² = x³ + D` after `(x, y) ↦ (u²x, u³y)`. -/
theorem EQ_change (u : ℤ) (hu : u ≠ 0) (D : ℤ) :
    (⟨Units.mk0 ((u : ℚ)⁻¹) (inv_ne_zero (Int.cast_ne_zero.mpr hu)), 0, 0, 0⟩ :
      VariableChange ℚ) • BSDSMinimal.EQ D = BSDSMinimal.EQ (u ^ 6 * D) := by
  ext
  · rw [variableChange_a₁]; simp [BSDSMinimal.EQ]
  · rw [variableChange_a₂]; simp [BSDSMinimal.EQ]
  · rw [variableChange_a₃]; simp [BSDSMinimal.EQ]
  · rw [variableChange_a₄]; simp [BSDSMinimal.EQ]
  · rw [variableChange_a₆]; simp [BSDSMinimal.EQ]

/-- Every `D ≠ 0` is `u⁶D'` with `D'` sixth-power-free. -/
theorem exists_sixth_free : ∀ (n : ℕ) (D : ℤ), D.natAbs = n → D ≠ 0 →
    ∃ u D' : ℤ, u ≠ 0 ∧ D' ≠ 0 ∧ BSDSMinimal.SixthPowerFree D' ∧ D = u ^ 6 * D' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hD
    by_cases hs : BSDSMinimal.SixthPowerFree D
    · exact ⟨1, D, one_ne_zero, hD, hs, by ring⟩
    · unfold BSDSMinimal.SixthPowerFree at hs
      push_neg at hs
      obtain ⟨p, hp, q, hq⟩ := hs
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hD hq
      have hlt : q.natAbs < n := by
        rw [← hn, hq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have h1 : 1 < p ^ 6 := Nat.one_lt_pow (by norm_num) hp.one_lt
        have h2 : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
        nlinarith
      obtain ⟨u, D', hu, hD', hs', e⟩ := ih _ hlt q rfl hq0
      refine ⟨p * u, D', mul_ne_zero (by exact_mod_cast hp.ne_zero) hu, hD', hs', ?_⟩
      rw [hq, e]; ring

/-- **`ContinuationHyp` for every sextic twist** `y² = x³ + D`, `D ≠ 0`. -/
theorem ledger_sextic_cont_every (D : ℤ) (hD : D ≠ 0) : ContinuationHyp (BSDSMinimal.EQ D) := by
  obtain ⟨u, D', hu, hD', hs, rfl⟩ := exists_sixth_free _ D rfl hD
  rw [← EQ_change u hu D', continuationHyp_smul]
  exact ledger_sextic_cont_all D' hD' hs

/-! ## Cube sums -/

/-- **The Weierstrass model of `x³ + y³ = N`**: for `x + y ≠ 0`, `X = 12N/(x + y)`,
`Y = 36N(x − y)/(x + y)` lies on `Y² = X³ − 432N²`. -/
theorem cubesum_map {x y N : ℚ} (h : x ^ 3 + y ^ 3 = N) (hs : x + y ≠ 0) :
    (36 * N * (x - y) / (x + y)) ^ 2 = (12 * N / (x + y)) ^ 3 - 432 * N ^ 2 := by
  subst h
  field_simp
  ring

/-- **`ContinuationHyp` for every cube-sum curve** `x³ + y³ = N`, `N ≠ 0`, in its Weierstrass
form `y² = x³ − 432N²` (e.g. `N = 1729`). -/
theorem ledger_cubesum_cont (N : ℤ) (hN : N ≠ 0) :
    ContinuationHyp (BSDSMinimal.EQ (-432 * N ^ 2)) :=
  ledger_sextic_cont_every _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hN))

/-- The taxicab curve `x³ + y³ = 1729`. -/
example : ContinuationHyp (BSDSMinimal.EQ (-432 * 1729 ^ 2)) :=
  ledger_cubesum_cont 1729 (by norm_num)

end TDLean.Audit.BridgeBSDSexticGap

/-- info: 'TDLean.Audit.BridgeBSDSexticGap.FX_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticGap.FX_eq_L

/-- info: 'TDLean.Audit.BridgeBSDSexticGap.contAt_WX' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticGap.contAt_WX

/-- info: 'TDLean.Audit.BridgeBSDSexticGap.ledger_sextic_cont_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticGap.ledger_sextic_cont_all

/-- info: 'TDLean.Audit.BridgeBSDSexticGap.ledger_sextic_cont_every' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticGap.ledger_sextic_cont_every

/-- info: 'TDLean.Audit.BridgeBSDSexticGap.ledger_cubesum_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticGap.ledger_cubesum_cont
