/-
  TDLean.Audit.BridgeBSDp5L -- **order exactly `1` at `s = 1` for `y² = x³ − p²x`, `p ≡ 5 (mod 8)`,
  from a derivative certificate; rank-1 BSD at the model `CF.Wp p`** (classical).

  * `LclP_one_mod8`: `Λ_p(1) = 0` on `ℂ` (root number `−1`, `MCx.LamP_one_zero_odd`);
  * `analyticOrderAt_FP_of_deriv`: a nonzero mathlib derivative of `LclP` at `1` gives
    `analyticOrderAt (FP p) 1 = 1`;
  * **`BSDAt_Wp_of_rank_one`**: for any `E` with `rank E(ℚ) = 1` and a certificate
    `Re Λ_p′(1) ≥ 1/(k+1)` (tower derivative `MCx.LamPD`, `Millennium/BSDp5LOne1`),
    `BSDAt (CF.Wp p) E`. Uniform in the prime `p ≡ 5 (mod 8)`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDpL
import TDLean.Millennium.BSDp5LOne1
import TDLean.Millennium.BSD800Cx

namespace TDLean.Audit.BridgeBSDp5L

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpL
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **`Λ_p(1) = 0`** on `ℂ` for `p ≡ 5 (mod 8)`. -/
theorem LclP_one_mod8 {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (h8 : p % 8 = 5) :
    LclP h3 1 = 0 := by
  have h := toC_respects (MCx.LamP_one_zero_odd hp h3 (Or.inl h8))
  rw [← TDLean.Audit.BridgeBSDCx.toC_oneB, LclP_toC]
  refine h.trans ?_
  rw [toC_ofR, toReal_ofQ]
  norm_num [qR]
  exact Or.inl rfl

theorem FP_one_mod8 {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (h8 : p % 8 = 5) : FP h3 1 = 0 := by
  rw [FP, LclP_one_mod8 hp h3 h8, zero_mul, zero_mul]

/-- **Order exactly `1`** from a nonzero derivative of `Λ_p` at `1`. -/
theorem analyticOrderAt_FP_of_deriv {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (h8 : p % 8 = 5)
    {D : ℂ} (hd : HasDerivAt (LclP h3) D 1) (hD : D ≠ 0) :
    analyticOrderAt (FP h3) 1 = 1 := by
  set g : ℂ → ℂ := fun s => Complex.exp (s * kappaP p) * (Complex.Gamma s)⁻¹
  have hg : Differentiable ℂ g := (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _))).mul Complex.differentiable_one_div_Gamma
  have hF : FP h3 = fun s => LclP h3 s * g s := by funext s; simp only [FP, g, mul_assoc]
  have hg1 : g 1 ≠ 0 := by
    simp only [g, Complex.Gamma_one, inv_one, mul_one, one_mul]; exact Complex.exp_ne_zero _
  have hdF : HasDerivAt (FP h3) (D * g 1) 1 := by
    rw [hF]
    have := hd.mul (hg 1).hasDerivAt
    rwa [LclP_one_mod8 hp h3 h8, zero_mul, add_zero] at this
  have hA : AnalyticAt ℂ (FP h3) 1 := (differentiable_FP hp h3).analyticAt 1
  refine (hA.analyticOrderAt_eq_natCast (n := 1)).2 ⟨dslope (FP h3) 1, ?_, ?_, ?_⟩
  · exact ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2
      (differentiable_FP hp h3).differentiableOn).analyticOnNhd isOpen_univ 1 (Set.mem_univ _)
  · rw [dslope_same, hdF.deriv]; exact mul_ne_zero hD hg1
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [pow_one, sub_smul_dslope, FP_one_mod8 hp h3 h8, sub_zero]

/-- **Rank-1 BSD at the model `CF.Wp p`** for `p ≡ 5 (mod 8)`: any curve `E` of rank `1`, and a
certificate `Re Λ_p′(1) ≥ 1/(k+1)` for the tower derivative. -/
theorem BSDAt_Wp_of_rank_one {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (h8 : p % 8 = 5)
    {E : WeierstrassCurve ℚ} (hE : Module.rank ℤ E.toAffine.Point = 1) {k : ℕ}
    (hre : R.Le (R.ofQ (Q.invSucc k))
      (MCx.LamPD p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega)) MCx.oneB).re) :
    BSDAt (CF.Wp p) E := by
  obtain ⟨ω, hd⟩ := MCx.LamP_hasDerivD p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega)) 2
  have hz : |(toC MCx.oneB).re| + |(toC MCx.oneB).im| < (2 : ℕ) := by
    rw [TDLean.Audit.BridgeBSDCx.toC_oneB]; norm_num
  have hder := TDLean.Audit.BridgeBSD800.hasDerivAt_of_hasDerivOnD_at (LamPp_respects h3) hd
    MCx.oneB_ball2 hz
  rw [TDLean.Audit.BridgeBSDCx.toC_oneB] at hder
  have hD : toC (MCx.LamPD p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega)) MCx.oneB) ≠ 0 := by
    intro h0
    have h := le_iff.1 hre
    rw [toReal_ofQ, qR_invSucc] at h
    have h' : toReal (MCx.LamPD p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega)) MCx.oneB).re =
        (toC (MCx.LamPD p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega)) MCx.oneB)).re := rfl
    rw [h', h0, Complex.zero_re] at h
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  exact ⟨FP h3, differentiable_FP hp h3, fun _ hs => FP_eq_L hp h3 hs, 1, by rw [hE]; rfl,
    by rw [analyticOrderAt_FP_of_deriv hp h3 h8 hder hD]; rfl⟩

end TDLean.Audit.BridgeBSDp5L

/-- info: 'TDLean.Audit.BridgeBSDp5L.BSDAt_Wp_of_rank_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5L.BSDAt_Wp_of_rank_one
