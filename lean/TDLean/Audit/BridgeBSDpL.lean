/-
  TDLean.Audit.BridgeBSDpL -- **the tower's `Λ_p` continues mathlib's `L(y² = x³ − p²x, s)`,
  uniformly in the odd prime `p`; order `0` at `s = 1` when `Λ_p(1)` is apart from `0`** (classical).

  The choice-free tower (`Millennium/BSDpCx`, `L_Wp_cf`) builds, for every odd prime `p`,
  `Λ_p = MCx.LamP p (rootNP p) (cP p) _`, holomorphic on every disk, with
  `Λ_p(w) = e^{−w(lB − log p)} Γ(w) Σ cP p (n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)` and
  `cP p (m+1) = aₘ₊₁(CF.Wp p)`. Through `toC : Cx → ℂ` (the per-curve bridge
  `BridgeBSD800`, with `log 5` replaced by `log p`):

  * `LclP p z = toC (Λ_p (ofC z))` is entire (`differentiable_LclP`);
  * `FP p s = LclP p s · e^{s(lB − log p)} / Γ(s)`, entire (`differentiable_FP`);
  * `toC_LBP`: the tower's Dirichlet series is `BSD.L (CF.Wp p)`;
  * **`FP_eq_L`**: `FP p = BSD.L (CF.Wp p)` on `Re s > 3/2`;
  * **`analyticOrderAt_FP_of_apart`**: `Apart0 (Λ_p(1))` gives `analyticOrderAt (FP p) 1 = 0`;
  * **`BSDAt_Wp_of_apart`**: `BSDAt (CF.Wp p) E` for any `E` with `rank E(ℚ) = 0`, given
    `Apart0 (Λ_p(1))`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSD800
import TDLean.Audit.BridgeBSDpRank
import TDLean.Millennium.BSDpBirch
import TDLean.Millennium.BSDpRoot

namespace TDLean.Audit.BridgeBSDpL

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime)

/-- The tower's `Λ_p` for `y² = x³ − p²x`. -/
abbrev LamPp {p : ℕ} (h3 : 3 ≤ p) : Cx → Cx :=
  MCx.LamP p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega))

theorem LamPp_respects {p : ℕ} (h3 : 3 ≤ p) (z w : Cx) (e : Cx.Eqv z w) :
    Cx.Eqv (LamPp h3 z) (LamPp h3 w) :=
  MCx.LamP_respects p _ _ _ e

/-- `Λ_p` read on `ℂ`. -/
noncomputable def LclP {p : ℕ} (h3 : 3 ≤ p) (z : ℂ) : ℂ := toC (LamPp h3 (ofC z))

theorem differentiable_LclP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) :
    Differentiable ℂ (LclP h3) :=
  differentiable_of_holo (LamPp_respects h3) (MCx.L_Wp_cf hp h3).2.1

theorem LclP_toC {p : ℕ} (h3 : 3 ≤ p) (w : Cx) : LclP h3 (toC w) = toC (LamPp h3 w) :=
  toC_respects (LamPp_respects h3 _ _ (cx_eqv_iff.2 (toC_ofC _)))

/-- `lB − log p`, so that `e^{−s κ_p} = (√(32p²)/2π)^s`. -/
noncomputable def kappaP (p : ℕ) : ℝ := toReal MCx.lB - Real.log p

/-- **The classical continuation**: `F_p(s) = Λ_p(s) · (2π/√(32p²))^s / Γ(s)`. -/
noncomputable def FP {p : ℕ} (h3 : 3 ≤ p) (s : ℂ) : ℂ :=
  LclP h3 s * Complex.exp (s * kappaP p) * (Complex.Gamma s)⁻¹

theorem differentiable_FP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : Differentiable ℂ (FP h3) :=
  ((differentiable_LclP hp h3).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

/-! ## The Dirichlet series -/

theorem cP_eq_an {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (m : ℕ) :
    MCx.cP p (m + 1) = an (CF.Wp p) (m + 1) := by
  rw [(MCx.L_Wp_cf hp h3).1 m, aN_eq _ (Nat.succ_pos m)]

theorem toC_termP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (MCx.cP p (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an (CF.Wp p) n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    cP_eq_an hp h3, div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

/-- **The tower's `Σ cP p (n) n^{−w}` is `BSD.L (CF.Wp p)`.** -/
theorem toC_LBP {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (MCx.cP p) (MCx.cP_bd (by omega)) hσ) = L (CF.Wp p) (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an (CF.Wp p) n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound (MCx.cP_bd (p := p) (by omega)) hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound (MCx.cP_bd (p := p) (by omega)) hσ)
    simpa only [toC_termP hp h3] using this
  have hL : L (CF.Wp p) (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_termP hp h3] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

/-! ## `F_p = L` on `Re s > 3/2` -/

theorem exp_kappaP {p : ℕ} (h3 : 3 ≤ p) (z : ℂ) :
    Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (p - 1)) : ℂ))) * Complex.exp (z * kappaP p) =
      1 := by
  rw [← Complex.exp_add, toReal_add, toReal_neg, toReal_lnat, kappaP, ← Complex.exp_zero]
  have hp : ((p - 1 : ℕ) : ℝ) + 1 = p := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hp]; congr 1; push_cast; ring

theorem FP_eq_of_re {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {z : ℂ} (hz : 4 < z.re) :
    FP h3 z = L (CF.Wp p) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((MCx.L_Wp_cf hp h3).2.2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBP hp h3, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FP LclP
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (p - 1)) : ℂ))) * Complex.Gamma z *
      L (CF.Wp p) z * Complex.exp (z * kappaP p) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (p - 1)) : ℂ))) * Complex.exp (z * kappaP p)) *
        L (CF.Wp p) z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by ring
  rw [e, exp_kappaP h3, mul_inv_cancel₀ hG, one_mul, mul_one]

/-- **`F_p = BSD.L (CF.Wp p)` on `Re s > 3/2`**, uniformly in the odd prime `p`. -/
theorem FP_eq_L {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {s : ℂ} (hs : 3 / 2 < s.re) :
    FP h3 s = L (CF.Wp p) s := by
  have hU : FP h3 =ᶠ[𝓝 (5 : ℂ)] L (CF.Wp p) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FP_eq_of_re hp h3 hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FP hp h3).analyticAt z) (BridgeBSD800.L_analyticOnNhd (CF.Wp p))
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-! ## The order of vanishing at `s = 1` -/

/-- A tower number apart from `0` is a nonzero complex number. -/
theorem toC_ne_zero_of_apart {z : Cx} (a : Cx.Apart0 z) : toC z ≠ 0 := fun h0 => by
  have h := le_iff.1 a.bound
  rw [toReal_ofQ, qR_invSucc, toReal_norm, h0, Complex.zero_re, Complex.zero_im, abs_zero,
    add_zero] at h
  have : (0 : ℝ) < 1 / ((a.k : ℝ) + 1) := by positivity
  linarith

/-- **`Λ_p(1) ≠ 0` on `ℂ`** from apartness in the tower. -/
theorem LclP_one_ne_zero {p : ℕ} (h3 : 3 ≤ p) (a : Cx.Apart0 (LamPp h3 MCx.oneB)) :
    LclP h3 1 ≠ 0 := by
  rw [← BridgeBSDCx.toC_oneB, LclP_toC]
  exact toC_ne_zero_of_apart a

theorem FP_one_ne_zero {p : ℕ} (h3 : 3 ≤ p) (a : Cx.Apart0 (LamPp h3 MCx.oneB)) :
    FP h3 1 ≠ 0 := by
  rw [FP, Complex.Gamma_one, inv_one, mul_one]
  exact mul_ne_zero (LclP_one_ne_zero h3 a) (Complex.exp_ne_zero _)

/-- **Order `0` at `s = 1`** when `Λ_p(1)` is apart from `0`. -/
theorem analyticOrderAt_FP_of_apart {p : ℕ} (h3 : 3 ≤ p) (a : Cx.Apart0 (LamPp h3 MCx.oneB)) :
    analyticOrderAt (FP h3) 1 = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr (FP_one_ne_zero h3 a))

/-- **Rank-0 BSD at the model `CF.Wp p`**, uniformly in the odd prime `p`: for any curve `E` of
rank `0`, `Apart0 (Λ_p(1))` gives `BSDAt (CF.Wp p) E`. -/
theorem BSDAt_Wp_of_apart {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {E : WeierstrassCurve ℚ}
    (hE : Module.rank ℤ E.toAffine.Point = 0) (a : Cx.Apart0 (LamPp h3 MCx.oneB)) :
    BSDAt (CF.Wp p) E :=
  ⟨FP h3, differentiable_FP hp h3, fun _ hs => FP_eq_L hp h3 hs, 0, by rw [hE]; rfl,
    by rw [analyticOrderAt_FP_of_apart h3 a]; rfl⟩

end TDLean.Audit.BridgeBSDpL

/-- info: 'TDLean.Audit.BridgeBSDpL.FP_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpL.FP_eq_L

/-- info: 'TDLean.Audit.BridgeBSDpL.analyticOrderAt_FP_of_apart' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpL.analyticOrderAt_FP_of_apart

/-- info: 'TDLean.Audit.BridgeBSDpL.BSDAt_Wp_of_apart' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpL.BSDAt_Wp_of_apart
