/-
  TDLean.Audit.BridgeBSDnL -- **the tower's `Λ_{pq}` continues mathlib's `L(y² = x³ − (pq)²x, s)`;
  order `0` at `s = 1` when `Λ_{pq}(1)` is apart from `0`; BSD (rank part) for `E_{pq}`**, all
  conditional on the theta transformation `ThetaFEPQ` (classical).

  The pq-copy of `BridgeBSDpL` (scale `log pq`, coefficients `cPQ p q = aₙ(W_{pq})`), with the
  continuation `MCx.L_Wpq_cf_of_theta` (`BSDnCont`) in place of `L_Wp_cf`:

  * `FPQ_eq_L`: `F_{pq} = BSD.L (CF.Wp (p * q))` on `Re s > 3/2`;
  * `BSDAt_Wpq_of_apart`: `BSDAt (CF.Wp (p * q)) E` for any `E` of rank `0`, given `Apart0 (Λ_{pq}(1))`;
  * **`BSD_Epq_of_theta`**: for distinct primes `p, q ≡ 3 (mod 8)`,
    `ThetaFEPQ p q → Apart0 (Λ_{pq}(1)) → ∃ W, IsMinimalModel W (Ep (p*q)) ∧ BSDAt W (Ep (p*q))`
    (with `rank_Epq`, `BridgeBSDnRank`).

  What remains for an unconditional statement: `ThetaFEPQ` (the lattice Poisson identity mod `4pq`)
  and Birch's formula `Λ_{pq}(1) ≈ 0 ↔ KN.SN p q = 0` (giving `Apart0` from `SN_ne_lt1000`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDpL
import TDLean.Audit.BridgeBSDnRank
import TDLean.Millennium.BSDnCont

namespace TDLean.Audit.BridgeBSDnL

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime)

theorem exp_kappaN {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (N - 1)) : ℂ))) *
      Complex.exp (z * (toReal MCx.lB - Real.log N : ℝ)) = 1 := by
  rw [← Complex.exp_add, toReal_add, toReal_neg, toReal_lnat, ← Complex.exp_zero]
  have hp : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub hN]; push_cast; ring
  rw [hp]; congr 1; push_cast; ring

section

variable {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q)
  (hΘ : MCx.ThetaFEPQ p q h3)

theorem LamPQ_respects (z w : Cx) (e : Cx.Eqv z w) :
    Cx.Eqv (MCx.LamPQ p q h3 z) (MCx.LamPQ p q h3 w) :=
  MCx.LamP_respects (p * q) _ _ _ e

/-- `Λ_{pq}` read on `ℂ`. -/
noncomputable def LclPQ (z : ℂ) : ℂ := toC (MCx.LamPQ p q h3 (ofC z))

include hp hq hq3 hΘ in
theorem differentiable_LclPQ : Differentiable ℂ (LclPQ (q := q) h3) :=
  differentiable_of_holo (LamPQ_respects h3) (MCx.L_Wpq_cf_of_theta hp hq h3 hq3 hΘ).2.1

theorem LclPQ_toC (w : Cx) : LclPQ (q := q) h3 (toC w) = toC (MCx.LamPQ p q h3 w) :=
  toC_respects (LamPQ_respects h3 _ _ (cx_eqv_iff.2 (toC_ofC _)))

/-- `lB − log pq`. -/
noncomputable def kappaPQ (p q : ℕ) : ℝ := toReal MCx.lB - Real.log (p * q : ℕ)

/-- **The classical continuation**: `F_{pq}(s) = Λ_{pq}(s) · (2π/√(32p²q²))^s / Γ(s)`. -/
noncomputable def FPQ (s : ℂ) : ℂ :=
  LclPQ (q := q) h3 s * Complex.exp (s * kappaPQ p q) * (Complex.Gamma s)⁻¹

include hp hq hq3 hΘ in
theorem differentiable_FPQ : Differentiable ℂ (FPQ (q := q) h3) :=
  ((differentiable_LclPQ hp hq h3 hq3 hΘ).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

include hp hq hq3 hΘ in
theorem cPQ_eq_an (m : ℕ) : CF.cPQ p q (m + 1) = an (CF.Wp (p * q)) (m + 1) := by
  rw [(MCx.L_Wpq_cf_of_theta hp hq h3 hq3 hΘ).1 m, aN_eq _ (Nat.succ_pos m)]

include hp hq hq3 hΘ in
theorem toC_termPQ (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (CF.cPQ p q (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an (CF.Wp (p * q)) n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    cPQ_eq_an hp hq h3 hq3 hΘ, div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

include hp hq hq3 hΘ in
theorem toC_LBPQ {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (CF.cPQ p q) (MCx.cPQ_bd (by omega)) hσ) = L (CF.Wp (p * q)) (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an (CF.Wp (p * q)) n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound (MCx.cPQ_bd (p := p) (q := q) (by omega)) hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound (MCx.cPQ_bd (p := p) (q := q) (by omega)) hσ)
    simpa only [toC_termPQ hp hq h3 hq3 hΘ] using this
  have hL : L (CF.Wp (p * q)) (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_termPQ hp hq h3 hq3 hΘ] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

include hp hq hq3 hΘ in
theorem FPQ_eq_of_re {z : ℂ} (hz : 4 < z.re) : FPQ (q := q) h3 z = L (CF.Wp (p * q)) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((MCx.L_Wpq_cf_of_theta hp hq h3 hq3 hΘ).2.2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBPQ hp hq h3 hq3 hΘ, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FPQ LclPQ
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (p * q - 1)) : ℂ))) * Complex.Gamma z *
      L (CF.Wp (p * q)) z * Complex.exp (z * kappaPQ p q) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (p * q - 1)) : ℂ))) *
        Complex.exp (z * kappaPQ p q)) * L (CF.Wp (p * q)) z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by
    ring
  have hN : 1 ≤ p * q := Nat.le_trans (show 1 ≤ q by omega) (Nat.le_mul_of_pos_left q (by omega))
  rw [e, kappaPQ, exp_kappaN hN, mul_inv_cancel₀ hG, one_mul, mul_one]

include hp hq hq3 hΘ in
/-- **`F_{pq} = BSD.L (CF.Wp (p * q))` on `Re s > 3/2`**, given the theta transformation. -/
theorem FPQ_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : FPQ (q := q) h3 s = L (CF.Wp (p * q)) s := by
  have hU : FPQ (q := q) h3 =ᶠ[𝓝 (5 : ℂ)] L (CF.Wp (p * q)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FPQ_eq_of_re hp hq h3 hq3 hΘ hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FPQ hp hq h3 hq3 hΘ).analyticAt z)
    (BridgeBSD800.L_analyticOnNhd (CF.Wp (p * q)))
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

theorem FPQ_one_ne_zero (a : Cx.Apart0 (MCx.LamPQ p q h3 MCx.oneB)) : FPQ (q := q) h3 1 ≠ 0 := by
  rw [FPQ, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, LclPQ_toC]
  exact BridgeBSDpL.toC_ne_zero_of_apart a

include hp hq hq3 hΘ in
/-- **Rank-0 BSD at the model `CF.Wp (p * q)`**, given the theta transformation and
`Apart0 (Λ_{pq}(1))`. -/
theorem BSDAt_Wpq_of_apart {E : WeierstrassCurve ℚ} (hE : Module.rank ℤ E.toAffine.Point = 0)
    (a : Cx.Apart0 (MCx.LamPQ p q h3 MCx.oneB)) : BSDAt (CF.Wp (p * q)) E :=
  ⟨FPQ (q := q) h3, differentiable_FPQ hp hq h3 hq3 hΘ, fun _ hs => FPQ_eq_L hp hq h3 hq3 hΘ hs, 0,
    by rw [hE]; rfl,
    by rw [analyticOrderAt_eq_zero.mpr (Or.inr (FPQ_one_ne_zero h3 a))]; rfl⟩

end

/-- **BSD (rank part) for `y² = x³ − (pq)²x`**, `p ≠ q` primes `≡ 3 (mod 8)`, conditional on the
theta transformation `ThetaFEPQ` and on `Λ_{pq}(1)` apart from `0`. -/
theorem BSD_Epq_of_theta (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3)
    (hq8 : q % 8 = 3) (hpq : p ≠ q) (hΘ : MCx.ThetaFEPQ p q (by omega))
    (a : Cx.Apart0 (MCx.LamPQ p q (by omega) MCx.oneB)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q)) :=
  ⟨CF.Wp (p * q), BridgeBSDnRank.Wpq_minimal hp hq (by omega) (by omega) hpq,
    BSDAt_Wpq_of_apart hp hq (by omega) (by omega) hΘ (BridgeBSDnRank.Epq_rank hp hq hp8 hq8 hpq) a⟩

end TDLean.Audit.BridgeBSDnL

/-- info: 'TDLean.Audit.BridgeBSDnL.FPQ_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnL.FPQ_eq_L

/-- info: 'TDLean.Audit.BridgeBSDnL.BSD_Epq_of_theta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnL.BSD_Epq_of_theta
