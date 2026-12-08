/-
  TDLean.Audit.BridgeBSDSexticFE -- **the functional equation of every sextic twist from the adelic-lite
  local data, on `ℂ`** (classical; item F2).

  * `ContEe`, `Lcl`, `FEe`, `FEe_eq_L`: the continuation package of `BridgeBSDeL` for a general root
    number `ε = ±1` (`LamPE sc ε c hc`);
  * **`FE_of_theta`**: a theta transformation `ThetaFEPE sc ε a` with `a = aₙ(W)` and `32 e^{2ℓ} = N` gives
    an entire `Λ` with `Λ(2 − s) = ε Λ(s)` and `Λ(s) = (√N/2π)^s Γ(s) L(W, s)` on `Re s > 3/2`;
  * `N_of_C`, `N_of_K`: at the self-dual scales of `BSDAdelFE4`, `N = 3Q²` (`κ₃ = 1`) and `N = Q²`
    (`κ₃ = √−3`), i.e. `N = 3 N(f)` in both cases;
  * **`sextic_FE_X`** (unconditional in the local data): for `E = 4k + 1` sixth-power free at the tame
    primes, `L(y² + y = x³ + k, s)` (the minimal model of `y² = x³ + 16E`, good at `2`) has an entire
    completion with `Λ(2 − s) = ε Λ(s)`, `ε = s₃(E) λ̃₃(tcond|E|) λ_T(f₃(E)) = ±1`,
    `N = 3Q²` or `Q²`, `Q = 3^{e₃(E)} tcond|E|`;
  * **`sextic_FE_of`** (given the place-2 half `Loc2 D`): the same for `L(y² = x³ + D, s)`,
    `Q = 2^{e₂} 3^{e₃(D)} tcond|D|`;
  * **acceptance `cube_FE_of_sextic`**: for `p ≡ 5 (mod 9)` prime, `sextic_FE_X` at `E = −27p²`
    recovers `BridgeBSDCubeFE.cube_FE` *including the root number* (`ε = (−1) · λ₃(2) · 1 = +1`,
    computed from the place-3 class `(1, 0)`); **`cube_FE2_of_sextic`**: for `p ≡ 2 (mod 9)` the
    conductor `9p²` of `cube_FE2` with `ε = ±1` (its value needs `χ_p(√−3)` for the inert `p`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDCubeFE
import TDLean.Audit.BridgeBSDCube2FE
import TDLean.Millennium.BSDAdelSextic5

namespace TDLean.Audit.BridgeBSDSexticFE

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX.CS.AD (SF6 tcond tW lam3X lamTm s3X f3X k3X e3X k3 e3 s3 f3 lam2 lam3 Loc2
  thetaFE_X thetaFE_D thetaFE_Dfull e2)
open TDLean.Millennium.BSD.SX.CS (delC delK)

/-! ## 1. The continuation package with a root number `ε` -/

/-- The continuation package of `LamPE sc ε c hc` with coefficients `aₙ(W)`. -/
structure ContEe (sc : MCx.ScaleE) (ε : ℤ) (c : ℕ → ℤ) {B : ℕ} (hc : MCx.CBd c B)
    (W : WeierstrassCurve ℤ) : Prop where
  cf : ∀ m, c (m + 1) = CF.aN W (m + 1)
  holo : ∀ S : Nat, Cx.HoloOn (Cx.Ball S) (fun w _ => MCx.LamPE sc ε c hc w)
  dir : ∀ {j S : Nat} {w : Cx} (hσ : MCx.SigB j w) (hS : R.Le (Cx.norm w) (R.ofQ (mq S))),
      Cx.Eqv (MCx.LamPE sc ε c hc w)
        ((Cx.exp (-(w * Cx.ofR (MCx.lB + -sc.ℓ))) * Cx.Gam 1 S w (MCx.zstripB hσ) hS) * MCx.LB c hc hσ)

section Gen

variable (sc : MCx.ScaleE) (ε : ℤ) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) {W : WeierstrassCurve ℤ}

theorem LamEe_respects (z w : Cx) (e : Cx.Eqv z w) :
    Cx.Eqv (MCx.LamPE sc ε c hc z) (MCx.LamPE sc ε c hc w) :=
  Cx.add_respects (MCx.IvCP_respectsE sc c hc e)
    (Cx.mul_respects (Cx.eqv_refl _) (MCx.IvCP_respectsE sc c hc (Cx.add_respects (Cx.eqv_refl _) (Cx.neg_respects e))))

/-- `Λ` read on `ℂ`. -/
noncomputable def Lcl (z : ℂ) : ℂ := toC (MCx.LamPE sc ε c hc (ofC z))

theorem differentiable_Lcl (hC : ContEe sc ε c hc W) : Differentiable ℂ (Lcl sc ε hc) :=
  differentiable_of_holo (LamEe_respects sc ε hc) hC.holo

/-- `F(s) = Λ(s) e^{sκ} / Γ(s)`. -/
noncomputable def FEe (s : ℂ) : ℂ :=
  Lcl sc ε hc s * Complex.exp (s * BridgeBSDeL.kappaE sc) * (Complex.Gamma s)⁻¹

theorem differentiable_FEe (hC : ContEe sc ε c hc W) : Differentiable ℂ (FEe sc ε hc) :=
  ((differentiable_Lcl sc ε hc hC).mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

theorem toC_termEe (hcf : ∀ m, c (m + 1) = CF.aN W (m + 1)) (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (c (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an W n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, BridgeBSD800.toC_ofZ, toC_npow,
    hcf m, aN_eq _ (Nat.succ_pos m), div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

theorem toC_LBEe (hcf : ∀ m, c (m + 1) = CF.aN W (m + 1)) {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB c hc hσ) = L W (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an W n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound hc hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound hc hσ)
    simpa only [toC_termEe hcf] using this
  have hL : L W (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_termEe hcf] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

theorem FEe_eq_of_re (hC : ContEe sc ε c hc W) {z : ℂ} (hz : 4 < z.re) : FEe sc ε hc z = L W z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    change R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects (hC.dir hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC,
    toC_LBEe hc hC.cf, toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold FEe Lcl
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -sc.ℓ) : ℂ))) * Complex.Gamma z * L W z *
      Complex.exp (z * BridgeBSDeL.kappaE sc) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -sc.ℓ) : ℂ))) * Complex.exp (z * BridgeBSDeL.kappaE sc)) * L W z *
        (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by ring
  rw [e, mul_inv_cancel₀ hG, mul_one, BridgeBSDeL.kappaE, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul]

/-- **`F = L W` on `Re s > 3/2`.** -/
theorem FEe_eq_L (hC : ContEe sc ε c hc W) {s : ℂ} (hs : 3 / 2 < s.re) : FEe sc ε hc s = L W s := by
  have hU : FEe sc ε hc =ᶠ[𝓝 (5 : ℂ)] L W := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact FEe_eq_of_re sc ε hc hC hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => (differentiable_FEe sc ε hc hC).analyticAt z) (BridgeBSD800.L_analyticOnNhd W)
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-- **The analytic functional equation from a theta transformation.** -/
theorem FE_of_theta (hε : ε = 1 ∨ ε = -1) (hcf : ∀ m, c (m + 1) = CF.aN W (m + 1))
    (F : MCx.ThetaFEPE sc ε c hc) {N : ℝ} (hN : 32 * Real.exp (2 * toReal sc.ℓ) = N) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L W s := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hcont := MCx.LamP_continuationE sc ε c hc hεε F
  have hC : ContEe sc ε c hc W := ⟨hcf, hcont.1, fun hσ hS => hcont.2.2 hσ hS⟩
  have hN0 : 0 < N := by rw [← hN]; positivity
  set x : ℝ := Real.sqrt N / (2 * Real.pi) with hxd
  have hx0 : 0 < x := div_pos (Real.sqrt_pos.2 hN0) (by positivity)
  have hlog : Real.log x = toReal sc.ℓ - toReal MCx.lB := by
    rw [hxd, BridgeBSDCx.toReal_lB, Real.log_div (Real.sqrt_pos.2 hN0).ne' (by positivity),
      Real.log_sqrt hN0.le, ← hN,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num) Real.pi_pos.ne']
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; ring
    rw [h32]
    ring
  refine ⟨Lcl sc ε hc, differentiable_Lcl sc ε hc hC, fun s => ?_, fun s hs => ?_⟩
  · have h := toC_respects (hcont.2.1 (ofC s))
    rw [toC_mul, BridgeBSD800.toC_ofZ] at h
    unfold Lcl
    rw [← h]
    refine toC_respects (LamEe_respects _ _ _ _ _ (cx_eqv_iff.2 ?_))
    rw [toC_ofC, toC_add, toC_neg, BridgeBSD800.toC_two, toC_ofC]
    ring
  · have h := FEe_eq_L sc ε hc hC hs
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    unfold FEe at h
    have hx : ((x : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE sc) = 1 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx0.ne'),
        ← Complex.ofReal_log hx0.le, hlog, BridgeBSDeL.kappaE, toReal_add, toReal_neg,
        ← Complex.exp_add]
      rw [← Complex.exp_zero]
      congr 1
      push_cast
      ring
    rw [← h]
    calc Lcl sc ε hc s
        = Lcl sc ε hc s * (((x : ℝ) : ℂ) ^ s * Complex.exp (s * BridgeBSDeL.kappaE sc)) *
            (Complex.Gamma s * (Complex.Gamma s)⁻¹) := by rw [hx, mul_inv_cancel₀ hG]; ring
      _ = _ := by ring

end Gen

/-! ## 2. The conductor at the self-dual scales: `N = 3 N(f)` -/

theorem toReal_delC : toReal delC = (1 / 2) * (Real.log 3 - Real.log 128) := by
  unfold delC
  rw [toReal_mul, toReal_ofQ, qR_invSucc, toReal_add, toReal_neg, toReal_lnat, toReal_lnat]
  norm_num
  ring

theorem toReal_delK : toReal delK = -((1 / 2) * Real.log 128) := by
  unfold delK
  rw [toReal_neg, toReal_mul, toReal_ofQ, qR_invSucc, toReal_lnat]
  norm_num

theorem toReal_lnat2 {Q : ℕ} (hQ : 1 ≤ Q) : toReal (R.lnat (2 * Q - 1)) = Real.log (2 * Q) := by
  rw [toReal_lnat]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

/-- `κ₃ = 1`: `32 e^{2ℓ} = 3Q²`. -/
theorem N_of_C {sc : MCx.ScaleE} {Q : ℕ} (hQ : 1 ≤ Q) (h : R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delC)) :
    32 * Real.exp (2 * toReal sc.ℓ) = 3 * (Q : ℝ) ^ 2 := by
  have e := eqv_iff.1 h
  rw [toReal_add, toReal_lnat2 hQ, toReal_delC] at e
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < 2 * Q := by linarith
  rw [e, show 2 * (Real.log (2 * Q) + 1 / 2 * (Real.log 3 - Real.log 128)) =
    (2 * Real.log (2 * Q) + Real.log 3) - Real.log 128 by ring, Real.exp_sub, Real.exp_add,
    show 2 * Real.log (2 * (Q : ℝ)) = Real.log ((2 * Q) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity), Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  ring

/-- `κ₃ = √−3`: `32 e^{2ℓ} = Q²`. -/
theorem N_of_K {sc : MCx.ScaleE} {Q : ℕ} (hQ : 1 ≤ Q) (h : R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delK)) :
    32 * Real.exp (2 * toReal sc.ℓ) = (Q : ℝ) ^ 2 := by
  have e := eqv_iff.1 h
  rw [toReal_add, toReal_lnat2 hQ, toReal_delK] at e
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < 2 * Q := by linarith
  rw [e, show 2 * (Real.log (2 * Q) + -(1 / 2 * Real.log 128)) =
    2 * Real.log (2 * Q) - Real.log 128 by ring, Real.exp_sub,
    show 2 * Real.log (2 * (Q : ℝ)) = Real.log ((2 * Q) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity), Real.exp_log (by norm_num)]
  ring

/-- `c = 2a` halves the bound. -/
theorem cbd_half {c a : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) (h : ∀ m, c (m + 1) = 2 * a (m + 1)) :
    MCx.CBd a B := fun m => by
  have := hc m
  rw [h, Int.natAbs_mul] at this
  have e : (2 : ℤ).natAbs = 2 := rfl
  rw [e] at this
  omega

theorem tcond_pos1 (n : ℕ) : 1 ≤ tcond n := SX.CS.AD.tcond_pos n

/-! ## 3. The sextic functional equations -/

/-- The box modulus of `λ̃_E`. -/
abbrev QX (E : ℤ) : ℕ := 3 ^ e3X E * tcond E.natAbs

/-- **The functional equation of `y² + y = x³ + k`** (the minimal model of `y² = x³ + 16(4k + 1)`),
for `E = 4k + 1` sixth-power free at the tame primes, unconditional in the local data:
`Λ(s) = (√N/2π)^s Γ(s) L(W, s)` is entire with `Λ(2 − s) = ε Λ(s)`,
`ε = s₃(E) λ̃₃(tcond|E|) λ_T(f₃(E)) = ±1`, `N = 3Q²` (`κ₃ = 1`) or `Q²` (`κ₃ = √−3`). -/
theorem sextic_FE_X (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) (sc : MCx.ScaleE)
    (h1 : k3X (4 * k + 1) = false → R.Eqv sc.ℓ (R.lnat (2 * QX (4 * k + 1) - 1) + delC))
    (hK : k3X (4 * k + 1) = true → R.Eqv sc.ℓ (R.lnat (2 * QX (4 * k + 1) - 1) + delK)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : SX.ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1)) ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          Λ s = ((Real.sqrt (if k3X (4 * k + 1) then (QX (4 * k + 1) : ℝ) ^ 2 else 3 * (QX (4 * k + 1) : ℝ) ^ 2) /
            (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.WXc k) s := by
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_X k hsf
  have hcf := (SXT.L_WX_cont k).1
  have ha := cbd_half (SXT.tX_bd k) hcf
  have hQ : 1 ≤ QX (4 * k + 1) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (tcond_pos1 _)
  refine ⟨ε, hε, hεu, ?_⟩
  have FA := SX.CS.thetaFE_two hcf (SXT.tX_bd k) ha (F sc h1 hK)
  cases hk : k3X (4 * k + 1)
  · exact FE_of_theta sc ε ha hε (fun _ => rfl) FA (by rw [if_neg (by decide)]; exact N_of_C hQ (h1 hk))
  · exact FE_of_theta sc ε ha hε (fun _ => rfl) FA (by rw [if_pos rfl]; exact N_of_K hQ (hK hk))

/-- **The functional equation of `y² = x³ + D`** from the place-2 half `Loc2 D` (place 3 is `loc3`):
`N = 3Q²` (`κ₃ = 1`) or `Q²` (`κ₃ = √−3`), `Q = 2^{e₂} 3^{e₃(D)} tcond|D|`,
`ε = s₂ s₃(D) λ₂(f₃ t) λ₃(f₂ t) λ_T(f₃) = ±1`, `t = tcond|D|`. -/
theorem sextic_FE_of {D : ℤ} (hD : D ≠ 0) (hsf : SF6 D.natAbs) (H2 : Loc2 D) (sc : MCx.ScaleE)
    (h1 : k3 D = false → R.Eqv sc.ℓ (R.lnat (2 * (2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs)) - 1) + delC))
    (hK : k3 D = true → R.Eqv sc.ℓ (R.lnat (2 * (2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs)) - 1) + delK)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : SX.ZW) = H2.s2 * s3 D * lam2 D (f3 D * tW D) * lam3 D (H2.B2.f * tW D) * lamTm D (f3 D) ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          Λ s = ((Real.sqrt (if k3 D then ((2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs) : ℕ) : ℝ) ^ 2
              else 3 * ((2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs) : ℕ) : ℝ) ^ 2) /
            (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.ED D) s := by
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_D hD hsf H2
  have hcf : ∀ m, SX.thetaS D (m + 1) = 2 * CF.aN (SX.ED D) (m + 1) :=
    fun m => SX.thetaS_eq_aN D hD (m + 1) (Nat.succ_pos m)
  have ha := cbd_half (SXT.tS_bd hD) hcf
  have hQ : 1 ≤ 2 ^ H2.e2 * (3 ^ e3 D * tcond D.natAbs) :=
    Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.mul_pos (Nat.pow_pos (by norm_num)) (tcond_pos1 _))
  refine ⟨ε, hε, hεu, ?_⟩
  have FA := SX.CS.thetaFE_two hcf (SXT.tS_bd hD) ha (F sc h1 hK)
  cases hk : k3 D
  · exact FE_of_theta sc ε ha hε (fun _ => rfl) FA (by rw [if_neg (by decide)]; exact N_of_C hQ (h1 hk))
  · exact FE_of_theta sc ε ha hε (fun _ => rfl) FA (by rw [if_pos rfl]; exact N_of_K hQ (hK hk))

/-! ## 5. The self-dual scale exists once `Q ≥ 6`; the unconditional statements -/

/-- A scale `ℓ = log 2Q + δ` with `0 ≤ ℓ ≤ log 2Q`. -/
def scQ (Q : ℕ) (d : R) (h0 : 0 ≤ toReal (R.lnat (2 * Q - 1)) + toReal d) (hd : toReal d ≤ 0) :
    MCx.ScaleE where
  ℓ := R.lnat (2 * Q - 1) + d
  J := 2 * Q - 1
  K := 2 * Q - 1 + 1
  h0 := le_iff.2 (by
    have hq0 : qR (0 : TDLean.Constructive.Q) = 0 := by
      unfold qR; rw [show (0 : TDLean.Constructive.Q).num = 0 from rfl]; simp
    rw [toReal_ofQ, toReal_add, hq0]; exact h0)
  hJ := R.le_trans (le_iff.2 (by rw [toReal_add]; linarith)) (Cx.lnat_le_pow _)
  hK := by
    refine le_iff.2 ?_
    rw [toReal_exp, toReal_ofQ, qR_mq', toReal_add]
    calc Real.exp (toReal (R.lnat (2 * Q - 1)) + toReal d) ≤ Real.exp (toReal (R.lnat (2 * Q - 1))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [toReal_lnat, Real.exp_log (by positivity)]; push_cast; ring

theorem exists_sc (Q : ℕ) (hQ : 6 ≤ Q) (b : Bool) : ∃ sc : MCx.ScaleE,
    (b = false → R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delC)) ∧ (b = true → R.Eqv sc.ℓ (R.lnat (2 * Q - 1) + delK)) := by
  have hL := toReal_lnat2 (Q := Q) (by omega)
  have hQr : (6 : ℝ) ≤ Q := by exact_mod_cast hQ
  have l128 : Real.log 128 ≤ Real.log ((2 * Q) ^ 2) := Real.log_le_log (by norm_num) (by nlinarith)
  rw [Real.log_pow] at l128
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have l3' : Real.log 3 ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)
  have l0 : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
  cases b
  · refine ⟨scQ Q delC (by rw [hL, toReal_delC]; push_cast at l128; linarith)
      (by rw [toReal_delC]; linarith), fun _ => R.eqv_refl _, fun h => absurd h (by decide)⟩
  · refine ⟨scQ Q delK (by rw [hL, toReal_delK]; push_cast at l128; linarith)
      (by rw [toReal_delK]; linarith), fun h => absurd h (by decide), fun _ => R.eqv_refl _⟩

/-- **The functional equation of `y² + y = x³ + k`**, no hypothesis beyond `SF6` and `Q ≥ 6`. -/
theorem sextic_FE_X' (k : ℤ) (hsf : SF6 (4 * k + 1).natAbs) (hQ : 6 ≤ QX (4 * k + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : SX.ZW) = s3X (4 * k + 1) * lam3X (4 * k + 1) (tW (4 * k + 1)) * lamTm (4 * k + 1) (f3X (4 * k + 1)) ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          Λ s = ((Real.sqrt (if k3X (4 * k + 1) then (QX (4 * k + 1) : ℝ) ^ 2 else 3 * (QX (4 * k + 1) : ℝ) ^ 2) /
            (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.WXc k) s := by
  obtain ⟨sc, h1, hK⟩ := exists_sc _ hQ (k3X (4 * k + 1))
  exact sextic_FE_X k hsf sc h1 hK

/-- **The functional equation of `y² = x³ + D`, both local halves instantiated**: `e₂(D) ≠ 0`,
`D` sixth-power free at the tame primes, `Q = 2^{e₂} 3^{e₃} tcond|D| ≥ 6`; `N = 3Q²` (`κ₃ = 1`) or `Q²`
(`κ₃ = √−3`); `ε = s₃ λ₂(f₃ t) λ₃(2^{e₂} t) λ_T(f₃) = ±1`. -/
theorem sextic_FE {D : ℤ} (hD : D ≠ 0) (h0 : e2 D ≠ 0) (hsf : SF6 D.natAbs)
    (hQ : 6 ≤ 2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : SX.ZW) = s3 D * lam2 D (f3 D * tW D) * lam3 D (((2 ^ e2 D : ℕ) : SX.ZW) * tW D) * lamTm D (f3 D) ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          Λ s = ((Real.sqrt (if k3 D then ((2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs) : ℕ) : ℝ) ^ 2
              else 3 * ((2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs) : ℕ) : ℝ) ^ 2) /
            (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L (SX.ED D) s := by
  obtain ⟨sc, h1, hK⟩ := exists_sc _ hQ (k3 D)
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_Dfull hD h0 hsf
  have hcf : ∀ m, SX.thetaS D (m + 1) = 2 * CF.aN (SX.ED D) (m + 1) :=
    fun m => SX.thetaS_eq_aN D hD (m + 1) (Nat.succ_pos m)
  have ha := cbd_half (SXT.tS_bd hD) hcf
  have hQ1 : 1 ≤ 2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs) := by omega
  refine ⟨ε, hε, hεu, ?_⟩
  have FA := SX.CS.thetaFE_two hcf (SXT.tS_bd hD) ha (F sc h1 hK)
  cases hk : k3 D
  · exact FE_of_theta sc ε ha hε (fun _ => rfl) FA (by rw [if_neg (by decide)]; exact N_of_C hQ1 (h1 hk))
  · exact FE_of_theta sc ε ha hε (fun _ => rfl) FA (by rw [if_pos rfl]; exact N_of_K hQ1 (hK hk))

/-! ## 4. Acceptance: the cube sums `x³ + y³ = p` -/

section Cube

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)

include hp h5 in
theorem sf6_27p2 : SF6 (27 * (p * p)) := by
  intro l hl hl5 hd
  have hl1 : l ∣ 27 * (p * p) := Nat.dvd_trans (Dvd.intro_left (l ^ 5) (by ring)) hd
  rcases SX.CS.AD.prime_dvd_mulN hl hl1 with h | h
  · have := SX.CS.AD.prime_dvd_pow3 (e := 3) hl (by norm_num; exact h); omega
  · have hlp : l ∣ p := by rcases SX.CS.AD.prime_dvd_mulN hl h with h' | h' <;> exact h'
    rcases hp.2 l hlp with e | e
    · omega
    subst e
    have h4 : l ^ 4 ∣ 27 := by
      have : l ^ 2 * l ^ 4 ∣ l ^ 2 * 27 := by
        have e1 : l ^ 2 * l ^ 4 = l ^ 6 := by ring
        have e2 : l ^ 2 * 27 = 27 * (l * l) := by ring
        rw [e1, e2]; exact hd
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) this
    have := Nat.le_of_dvd (by norm_num) h4
    have : 5 ^ 4 ≤ l ^ 4 := Nat.pow_le_pow_left hl5 4
    omega

include hp h5 in
theorem tcond_27p2 : tcond (27 * (p * p)) = p := by
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  have hpp3 : ¬ 3 ∣ p * p := fun h => by
    rcases SX.CS.AD.prime_dvd_mulN TDLean.Millennium.BSD.CS.isPrime3 h with h' | h' <;> exact hp3 (Nat.mod_eq_zero_of_dvd h')
  have hpp : 2 ≤ p * p := by nlinarith
  have hodd : p % 2 = 1 := TDLean.Millennium.BSD.CF.prime_odd hp (by omega)
  have hpp2 : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
  rw [SX.CS.AD.tcond_peel (l := 3) (e := 3) (m := p * p) (by nlinarith)
    (SX.CS.lf_eq (by nlinarith) (by norm_num) ⟨9 * (p * p), by ring⟩ fun d hd hd3 => by
      have : d = 2 := by omega
      subst this; omega) (by norm_num) (by ring) hpp3 (by positivity)]
  rw [if_neg (by norm_num), one_mul]
  rw [SX.CS.AD.tcond_peel (l := p) (e := 2) (m := 1) hpp
    (SX.CS.lf_eq hpp (by omega) ⟨p, rfl⟩ (SX.CS.small_ndvd_p hp)) (by norm_num) (by ring)
    (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) (by norm_num)]
  rw [if_pos h5, SX.CS.AD.tcond_one, mul_one]

include hp h5 in
theorem p_mod3 : p % 3 ≠ 0 := fun h => by
  rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

include hp h5 in
theorem v3_Ec : SX.CS.AD.k3v (SX.CS.Ec p) = 0 ∧ SX.CS.AD.r3N (SX.CS.Ec p).natAbs = p * p := by
  have h3 : (p * p) % 3 ≠ 0 := by
    have := p_mod3 hp h5
    rw [Nat.mul_mod]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with e | e <;> rw [e] <;> decide
  have hpos : 0 < p * p := by positivity
  have hn : (SX.CS.Ec p).natAbs = 3 ^ 3 * (p * p) := by rw [SX.CS.Ec_natAbs]; ring
  refine ⟨?_, ?_⟩
  · unfold SX.CS.AD.k3v; rw [hn, SX.CS.AD.v3N_eq hpos h3]
  · rw [hn, SX.CS.AD.r3N_eq hpos h3]

include hp h5 in
theorem tW_Ec : tW (SX.CS.Ec p) = (p : SX.ZW) := by
  show ((tcond (SX.CS.Ec p).natAbs : ℕ) : SX.ZW) = _
  rw [SX.CS.Ec_natAbs, tcond_27p2 hp h5]

include hp h5 in
/-- `λ_T(3) = χ_p(3)² = 1` for `E = −27p²`. -/
theorem lamTm_Ec3 : lamTm (SX.CS.Ec p) ((3 : ℤ) : SX.ZW) = 1 := by
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  unfold lamTm
  rw [SX.CS.Ec_natAbs, SX.CS.pf_27p2 _ hp h2 h3, if_neg (by norm_num), if_pos h5,
    SX.CS.AD.tameF_int hp h5 (n := 3) (fun h => by
      have := Int.le_of_dvd (by norm_num) h; omega)]
  ring

section Five

variable (hp9 : p % 9 = 5)

include hp h5 hp9 in
theorem k3cX_Ec : SX.CS.AD.k3cX (SX.CS.Ec p) = 1 := by
  unfold SX.CS.AD.k3cX
  rw [(v3_Ec hp h5).2]
  have h9 : (p * p) % 9 = 7 := by rw [Nat.mul_mod, hp9]
  generalize p * p = m at h9 ⊢
  have : ((m : ℤ) % 9) = 7 := by omega
  unfold SX.e9
  rw [this]
  decide

include hp h5 hp9 in
theorem cls_Ec : k3X (SX.CS.Ec p) = false ∧ e3X (SX.CS.Ec p) = 1 ∧ s3X (SX.CS.Ec p) = -1 ∧
    f3X (SX.CS.Ec p) = ((3 : ℤ) : SX.ZW) := by
  have hc := k3cX_Ec hp h5 hp9
  have hv := (v3_Ec hp h5).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold k3X; rw [hc, hv]; rfl
  · unfold e3X; rw [hv]; rfl
  · unfold s3X; rw [hc, hv]; rfl
  · unfold f3X; rw [hc, hv]; decide

theorem lam3c_two : SX.CS.AD.lam3c 1 0 ((2 : ℕ) : SX.ZW) = -1 := by decide +kernel

include hp h5 hp9 in
/-- `λ̃₃(p) = λ₃(2) = −1` in the class `(1, 0)`. -/
theorem lam3X_Ec : lam3X (SX.CS.Ec p) (p : SX.ZW) = -1 := by
  have hE : SX.CS.Ec p ≠ 0 := by
    have := Int.natAbs_pos.mp (by rw [SX.CS.Ec_natAbs]; positivity); exact this
  rw [SX.CS.AD.lam3X_eq hE, k3cX_Ec hp h5 hp9, (v3_Ec hp h5).1, ← lam3c_two]
  refine SX.CS.AD.lam3c_congr3 1 (SX.wdvd_iff.mpr ⟨?_, ?_⟩)
  · rw [SX.ZW.re_sub, SX.ZW.re_natCast, SX.ZW.re_natCast]
    exact ⟨((p : ℤ) - 2) / 3, by omega⟩
  · rw [SX.ZW.im_sub, SX.ZW.im_natCast, SX.ZW.im_natCast]
    exact ⟨0, by ring⟩

include hp hp9 in
theorem h5_of : 5 ≤ p := SX.CS.p_ge5C hp hp9

end Five

/-- **Acceptance (`p ≡ 5 mod 9`)**: `sextic_FE_X` at `E = −27p²` (class `(1, 0)` at `3`, `Q = 3p`,
`κ₃ = 1`) recovers `BridgeBSDCubeFE.cube_FE`: conductor `3Q² = 27p²`, and the root number computed from
the local data, `ε = s₃ · λ̃₃(p) · λ_T(3) = (−1)(−1)(1) = +1`. -/
theorem cube_FE_of_sextic (p : ℕ) (hp : IsPrime p) (hp9 : p % 9 = 5) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (27 * (p : ℝ) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) s := by
  have h5 := h5_of hp hp9
  have hE := BridgeBSDCubeFE.kC_eq hp hp9
  obtain ⟨hk, he, hs, hf⟩ := cls_Ec hp h5 hp9
  have hsf : SF6 (4 * BridgeBSDCubeFE.kC p + 1).natAbs := by
    rw [hE, SX.CS.Ec_natAbs]; exact sf6_27p2 hp h5
  have hQ : QX (SX.CS.Ec p) = 3 * p := by
    unfold QX; rw [he, SX.CS.Ec_natAbs, tcond_27p2 hp h5, pow_one]
  have h1 : k3X (4 * BridgeBSDCubeFE.kC p + 1) = false →
      R.Eqv (BridgeBSDCubeFE.scP hp hp9).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delC) := by
    intro _
    rw [hE, hQ]
    have e := eqv_iff.1 (SX.CS.shiftL hp hp9 (R.ofQ 0))
    refine eqv_iff.2 ?_
    rw [show 2 * (3 * p) - 1 = 2 * (p * 3) - 1 by ring_nf]
    show toReal (SX.CS.ellC p) = _
    generalize SX.CS.ellC p = X at e ⊢
    generalize R.lnat (2 * (p * 3) - 1) = Y at e ⊢
    generalize delC = d at e ⊢
    rw [toReal_add, toReal_neg, toReal_neg, toReal_add, toReal_neg, toReal_add, toReal_neg] at e
    rw [toReal_add]
    linarith
  have hK : k3X (4 * BridgeBSDCubeFE.kC p + 1) = true →
      R.Eqv (BridgeBSDCubeFE.scP hp hp9).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delK) := by
    intro h; rw [hE, hk] at h; exact absurd h (by decide)
  obtain ⟨ε, hε, hεu, Λ, hd, hfe, hL⟩ := sextic_FE_X (BridgeBSDCubeFE.kC p) hsf _ h1 hK
  rw [hE, hs, tW_Ec hp h5, lam3X_Ec hp h5 hp9, hf, lamTm_Ec3 hp h5] at hεu
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso; rw [h] at hεu; revert hεu; decide
  refine ⟨Λ, hd, fun s => by rw [hfe, hε1]; simp, fun s hs' => ?_⟩
  rw [hL s hs', hE, hk, if_neg (by decide), hQ]
  have e : (3 : ℝ) * ((3 * p : ℕ) : ℝ) ^ 2 = 27 * (p : ℝ) ^ 2 := by push_cast; ring
  rw [e]
  rfl

include hp h5 in
theorem cls_EcK (hp9 : p % 9 = 2) : k3X (SX.CS.Ec p) = true ∧ e3X (SX.CS.Ec p) = 1 := by
  have hc : SX.CS.AD.k3cX (SX.CS.Ec p) = 2 := by
    unfold SX.CS.AD.k3cX
    rw [(v3_Ec hp h5).2]
    have h9 : (p * p) % 9 = 4 := by rw [Nat.mul_mod, hp9]
    generalize p * p = m at h9 ⊢
    have : ((m : ℤ) % 9) = 4 := by omega
    unfold SX.e9
    rw [this]
    decide
  have hv := (v3_Ec hp h5).1
  exact ⟨by unfold k3X; rw [hc, hv]; rfl, by unfold e3X; rw [hv]; rfl⟩

/-- **Acceptance (`p ≡ 2 mod 9`)**: `sextic_FE_X` at `E = −27p²` (class `(2, 0)` at `3`, `κ₃ = √−3`,
`Q = 3p`) gives the conductor `Q² = 9p²` of `BridgeBSDCube2FE.cube_FE2`, with a root number
`ε = s₃ λ̃₃(p) λ_T(−√−3) = ±1` (its value `+1` needs `χ_p(√−3)²` for the inert `p`). -/
theorem cube_FE2_of_sextic (p : ℕ) (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (9 * (p : ℝ) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) s := by
  have h5 := SX.CS.p_ge5K hp hp9 hp2
  have hE := BridgeBSDCube2FE.kC_eqK hp hp2
  obtain ⟨hk, he⟩ := cls_EcK hp h5 hp9
  have hsf : SF6 (4 * BridgeBSDCubeFE.kC p + 1).natAbs := by
    rw [hE, SX.CS.Ec_natAbs]; exact sf6_27p2 hp h5
  have hQ : QX (SX.CS.Ec p) = 3 * p := by
    unfold QX; rw [he, SX.CS.Ec_natAbs, tcond_27p2 hp h5, pow_one]
  have h1 : k3X (4 * BridgeBSDCubeFE.kC p + 1) = false →
      R.Eqv (BridgeBSDCube2FE.scPK hp hp9 hp2).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delC) := by
    intro h; rw [hE, hk] at h; exact absurd h (by decide)
  have hK : k3X (4 * BridgeBSDCubeFE.kC p + 1) = true →
      R.Eqv (BridgeBSDCube2FE.scPK hp hp9 hp2).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delK) := by
    intro _
    rw [hE, hQ]
    have e := eqv_iff.1 (SX.CS.shiftLK hp hp9 hp2 (R.ofQ 0))
    refine eqv_iff.2 ?_
    rw [show 2 * (3 * p) - 1 = 2 * (p * 3) - 1 by ring_nf]
    show toReal (SX.CS.ellK p) = _
    generalize SX.CS.ellK p = X at e ⊢
    generalize R.lnat (2 * (p * 3) - 1) = Y at e ⊢
    generalize delK = d at e ⊢
    rw [toReal_add, toReal_neg, toReal_neg, toReal_add, toReal_neg, toReal_add, toReal_neg] at e
    rw [toReal_add]
    linarith
  obtain ⟨ε, hε, -, Λ, hd, hfe, hL⟩ := sextic_FE_X (BridgeBSDCubeFE.kC p) hsf _ h1 hK
  refine ⟨ε, hε, Λ, hd, hfe, fun s hs' => ?_⟩
  rw [hL s hs', hE, hk, if_pos rfl, hQ]
  have e : (((3 * p : ℕ) : ℝ)) ^ 2 = 9 * (p : ℝ) ^ 2 := by push_cast; ring
  rw [e]
  rfl

end Cube

end TDLean.Audit.BridgeBSDSexticFE

/-- info: 'TDLean.Audit.BridgeBSDSexticFE.sextic_FE_X' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticFE.sextic_FE_X

/-- info: 'TDLean.Audit.BridgeBSDSexticFE.sextic_FE_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticFE.sextic_FE_of

/-- info: 'TDLean.Audit.BridgeBSDSexticFE.cube_FE_of_sextic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticFE.cube_FE_of_sextic

/-- info: 'TDLean.Audit.BridgeBSDSexticFE.cube_FE2_of_sextic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticFE.cube_FE2_of_sextic

/-- info: 'TDLean.Audit.BridgeBSDSexticFE.sextic_FE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDSexticFE.sextic_FE
