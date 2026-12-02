/-
  TDLean.Audit.BridgeBSDkL -- **the tower's `Λ_n` continues mathlib's `L(y² = x³ − n²x, s)`; order `0` at
  `s = 1` when `Λ_n(1)` is apart from `0`; BSD (rank part) for Iskra's `E_n`** (classical).

  `n = ∏ ps`, distinct primes `≡ 3 (mod 8)`. The copy of `BridgeBSDnL` with the unconditional continuation
  `MCx.L_Wk_cf` (`BSDkTheta`):
  * `FK_eq_L`: `F_n = BSD.L (CF.Wp n)` on `Re s > 3/2`;
  * `BSDAt_Wk_of_apart`: `BSDAt (CF.Wp n) E` for any `E` of rank `0`, given `Apart0 (Λ_n(1))`;
  * **`BSD_Ek_of_apart`**: for `Iskra ps`, `Apart0 (Λ_n(1)) → ∃ W, IsMinimalModel W (Ep n) ∧ BSDAt W (Ep n)`
    (with `BridgeBSDkRank.rank_Ek`).
-/
import TDLean.Audit.BridgeBSDnL
import TDLean.Audit.BridgeBSDkRank
import TDLean.Millennium.BSDkBirch

namespace TDLean.Audit.BridgeBSDkL

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Audit.BridgeBSDnL (exp_kappaN)

section

variable {ps : List ℕ} (h8 : MCx.Mod8Primes ps) (hnd : ps.Pairwise (fun a b => a ≠ b)) (hne : ps ≠ [])

theorem LamK_respects (z w : Cx) (e : Cx.Eqv z w) :
    Cx.Eqv (MCx.LamK ps (MCx.oddPrimes_of8 h8) z) (MCx.LamK ps (MCx.oddPrimes_of8 h8) w) :=
  MCx.LamP_respects ps.prod _ _ _ e

/-- `Λ_{pq}` read on `ℂ`. -/
noncomputable def LclK (z : ℂ) : ℂ := toC (MCx.LamK ps (MCx.oddPrimes_of8 h8) (ofC z))

include h8 hnd hne in
theorem differentiable_LclK : Differentiable ℂ (LclK h8) :=
  differentiable_of_holo (LamK_respects h8) (MCx.L_Wk_cf h8 hnd hne).2.1

theorem LclK_toC (w : Cx) : LclK h8 (toC w) = toC (MCx.LamK ps (MCx.oddPrimes_of8 h8) w) :=
  toC_respects (LamK_respects h8 _ _ (cx_eqv_iff.2 (toC_ofC _)))

/-- `lB − log pq`. -/
noncomputable def kappaK (ps : List ℕ) : ℝ := toReal MCx.lB - Real.log (ps.prod : ℕ)

/-- **The classical continuation**: `F_{pq}(s) = Λ_{pq}(s) · (2π/√(32p²q²))^s / Γ(s)`. -/
noncomputable def FK (s : ℂ) : ℂ :=
  LclK h8 s * Complex.exp (s * kappaK ps) * (Complex.Gamma s)⁻¹

include h8 hnd hne in
theorem differentiable_FK : Differentiable ℂ (FK h8) :=
  ((differentiable_LclK h8 hnd hne).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

include h8 hnd hne in
theorem cK_eq_an (m : ℕ) : CF.cK ps (m + 1) = an (CF.Wp ps.prod) (m + 1) := by
  rw [(MCx.L_Wk_cf h8 hnd hne).1 m, aN_eq _ (Nat.succ_pos m)]

include h8 hnd hne in
theorem toC_termK (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (CF.cK ps (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an (CF.Wp ps.prod) n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    cK_eq_an h8 hnd hne, div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

include h8 hnd hne in
theorem toC_LBK {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB (CF.cK ps) (MCx.cK_bd (MCx.oddPrimes_of8 h8)) hσ) = L (CF.Wp ps.prod) (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an (CF.Wp ps.prod) n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound (MCx.cK_bd (MCx.oddPrimes_of8 h8)) hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound (MCx.cK_bd (MCx.oddPrimes_of8 h8)) hσ)
    simpa only [toC_termK h8 hnd hne] using this
  have hL : L (CF.Wp ps.prod) (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_termK h8 hnd hne] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

include h8 hnd hne in
theorem FK_eq_of_re {z : ℂ} (hz : 4 < z.re) : FK h8 z = L (CF.Wp ps.prod) z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects ((MCx.L_Wk_cf h8 hnd hne).2.2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBK h8 hnd hne, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FK LclK
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (ps.prod - 1)) : ℂ))) * Complex.Gamma z *
      L (CF.Wp ps.prod) z * Complex.exp (z * kappaK ps) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat (ps.prod - 1)) : ℂ))) *
        Complex.exp (z * kappaK ps)) * L (CF.Wp ps.prod) z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by
    ring
  have hN : 1 ≤ ps.prod := CF.prod_posK ps fun x hx => (h8 x hx).1.1
  rw [e, kappaK, exp_kappaN hN, mul_inv_cancel₀ hG, one_mul, mul_one]

include h8 hnd hne in
/-- **`F_{pq} = BSD.L (CF.Wp ps.prod)` on `Re s > 3/2`**, given the theta transformation. -/
theorem FK_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : FK h8 s = L (CF.Wp ps.prod) s := by
  have hU : FK h8 =ᶠ[𝓝 (5 : ℂ)] L (CF.Wp ps.prod) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FK_eq_of_re h8 hnd hne hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FK h8 hnd hne).analyticAt z)
    (BridgeBSD800.L_analyticOnNhd (CF.Wp ps.prod))
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

theorem FK_one_ne_zero (a : Cx.Apart0 (MCx.LamK ps (MCx.oddPrimes_of8 h8) MCx.oneB)) : FK h8 1 ≠ 0 := by
  rw [FK, Complex.Gamma_one, inv_one, mul_one]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [← BridgeBSDCx.toC_oneB, LclK_toC]
  exact BridgeBSDpL.toC_ne_zero_of_apart a

include h8 hnd hne in
/-- **Rank-0 BSD at the model `CF.Wp ps.prod`**, given the theta transformation and
`Apart0 (Λ_{pq}(1))`. -/
theorem BSDAt_Wk_of_apart {E : WeierstrassCurve ℚ} (hE : Module.rank ℤ E.toAffine.Point = 0)
    (a : Cx.Apart0 (MCx.LamK ps (MCx.oddPrimes_of8 h8) MCx.oneB)) : BSDAt (CF.Wp ps.prod) E :=
  ⟨FK h8, differentiable_FK h8 hnd hne, fun _ hs => FK_eq_L h8 hnd hne hs, 0,
    by rw [hE]; rfl,
    by rw [analyticOrderAt_eq_zero.mpr (Or.inr (FK_one_ne_zero h8 a))]; rfl⟩

end


theorem iskra_mod8 {ps : List ℕ} (hI : CF.Iskra ps) : MCx.Mod8Primes ps := hI.1

/-- **BSD (rank part) for Iskra's `y² = x³ − n²x`**, given `Λ_n(1)` apart from `0`. -/
theorem BSD_Ek_of_apart {ps : List ℕ} (hI : CF.Iskra ps) (hne : ps ≠ [])
    (a : Cx.Apart0 (MCx.LamK ps (MCx.oddPrimes_of8 (iskra_mod8 hI)) MCx.oneB)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep ps.prod) ∧
      BSDAt W (BridgeBSDpRank.Ep ps.prod) :=
  ⟨CF.Wp ps.prod, BridgeBSDkRank.Wk_minimal hI,
    BSDAt_Wk_of_apart (iskra_mod8 hI) (CF.nodup_of_iskra hI) hne (BridgeBSDkRank.Ek_rank hI) a⟩

end TDLean.Audit.BridgeBSDkL

/-- info: 'TDLean.Audit.BridgeBSDkL.FK_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkL.FK_eq_L

/-- info: 'TDLean.Audit.BridgeBSDkL.BSD_Ek_of_apart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkL.BSD_Ek_of_apart
