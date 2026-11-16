/-
  TDLean.PureReal.CRSThetaHolo308 -- **H251: the theta integrand is holomorphic on the half-strip rectangles, with no axioms at
  all** (the parts of `TDLean.Constructive.CxRSThetaHolo` the height-308 chain uses): on every `rHS N` the clamped
  integrand `C.Hth` has the derivative `C.Gth` (`C.Hth_deriv`), a bound (`C.Gth_bd`), and is uniformly continuous with an
  explicit modulus (`C.Hth_ucs`, via `C.ucs_of_deriv`).

  Guards: `TDLean/Audit/PureRealWave298.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSTheta308
import TDLean.PureReal.CHoloCalc
import TDLean.PureReal.CRealPow
import TDLean.PureReal.CGammaHolo
import TDLean.PureReal.CCircle
import TDLean.PureReal.CFdPoint

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- A function with a bounded derivative on `D` is uniformly continuous there, with an explicit modulus. -/
theorem ucs_of_deriv {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {F : C → C}
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {G : (z : C) → D z → C} {ω : Nat → Nat}
    {B' : Nat} (hF : HasDerivOnD D (fun z _ => F z) G ω)
    (hG : ∀ z hz, R.Le (n1 (G z hz)) (R.ofQ (qn B'))) :
    UCS D F (fun k => ω 0 + (B' + 1) * (k + 1)) := by
  intro k z w hz hw h
  have h' : R.Le (n1 (w + -z)) (R.ofQ (invSucc (ω 0 + (B' + 1) * (k + 1)))) :=
    R.le_of_eqv_of_le (n1_sub_comm _ _) h
  have d := hF 0 z (w + -z) hz (hDe (eqv_symm (cz_alg z w)) hw)
    (R.le_trans h' (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have dl := diff_le_of_rem (hG z hz) d
  refine R.le_of_eqv_of_le (n1_sub_comm _ _) (R.le_of_eqv_of_le (n1_respects (add_respects
    (hFe (eqv_symm (cz_alg z w))) (eqv_refl _))) (R.le_trans dl (R.le_trans
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans h' (R.ofQ_le (Q.invSucc_anti
        (Nat.le_add_left _ _))))) ?_)))
  exact R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

/-! ## The rectangles `rHS N` -/

/-- `‖z‖ ≤ N + 1 + Bb` on `rHS N`. -/
theorem rHS_norm {N Bb : Nat} {φ : Q} (hφ : Q.Lt 0 φ) (hbB : Q.Le φ (qn Bb)) {z : C}
    (hz : (rHS N hφ).In z) : R.Le (n1 z) (R.ofQ (qn (N + 1 + Bb))) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  have hre : R.Le (R.abs z.re) (R.ofQ (qn (N + 1))) := R.le_of_eqv_of_le (R.abs_of_nonneg' h1) h2
  have him : R.Le (R.abs z.im) (R.ofQ (qn Bb)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg' h3) (R.le_trans h4 (R.ofQ_le hbB))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (mq_add _ _))

/-- The strip condition `Re e^u ≥ κ` on `rHS N`. -/
theorem rHS_DK {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) :
    ∀ u, (rHS N hφ).In u → DK Kk u := fun u hu => strip_DK hc hu.1.1 hu.2.1 hu.2.2

/-- The bound `X_N = 2 eB(N+1)` of `‖e^u‖` on `rHS N`. -/
abbrev XN (N : Nat) : Nat := 2 * eB (N + 1)

theorem rHS_expX {φ : Q} (hφ : Q.Lt 0 φ) (N : Nat) :
    ∀ u, (rHS N hφ).In u → R.Le (n1 (cexp u)) (R.ofQ (qn (XN N))) := fun u hu =>
  R.le_trans (norm_exp_le2 u) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono hu.1.2) (exp_le_eB (N + 1))))
    (R.le_of_eqv (qn_mul_eqv _ _)))

/-- On `rHS N` the clamp is the identity. -/
theorem clS_on {φ : Q} (hφ : Q.Lt 0 φ) {N : Nat} {z : C} (hz : (rHS N hφ).In z) : Eqv (clS φ z) z :=
  ⟨R.rpos_of_nonneg hz.1.1, R.clampQ_eqv hz.2.1 hz.2.2⟩

/-! ## The linear map and the exponential -/

/-- `z ↦ c z` has derivative `c` on any domain (the remainder is `0`). -/
theorem linD {D : C → Prop} (c : C) :
    HasDerivOnD D (fun z _ => c * z) (fun z _ => c) (fun _ => 0) := by
  intro k z h _ _ _
  have e : Eqv (c * (z + h) + -(c * z) + -(c * h)) (ofR (R.ofQ 0)) :=
    ⟨RE.eqvQ [c.re, c.im, z.re, z.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5)))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .const 0) (by decide +kernel),
     RE.eqvQ [c.re, c.im, z.re, z.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
        (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .const 0) (by decide +kernel)⟩
  exact R.le_of_eqv_of_le (n1_zero_eqv e) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (n1_nonneg _))

/-- The ball radius for `w z` on `rHS N`, and the bound for `‖e^{wz}‖` and `‖w‖`. -/
abbrev rBth (S N Bb : Nat) : Nat := S * (N + 1 + Bb)
abbrev expBth (S N Bb : Nat) : Nat := 2 * eB (rBth S N Bb) + S

theorem wz_ball {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) {N : Nat} {z : C} (hz : (rHS N hφ).In z) :
    R.Le (n1 (w * z)) (R.ofQ (qn (rBth S N Bb))) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hS (rHS_norm hφ hbB hz) (R.ofQ_le (Q.ofNat_nonneg _))
    (n1_nonneg _)) (R.le_of_eqv (qn_mul_eqv _ _)))

theorem exp_wz_bd {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) {N : Nat} {z : C} (hz : (rHS N hφ).In z) :
    R.Le (n1 (cexp (w * z))) (R.ofQ (qn (expBth S N Bb))) := by
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (wz_ball hS hφ hbB hz))))
      (exp_le_eB _))) ?_)
  have e : R.Le (R.ofQ (qn 2) * R.ofQ (qn (eB (rBth S N Bb)))) (R.ofQ (qn (expBth S N Bb))) :=
    R.le_trans (R.le_of_eqv (qn_mul_eqv 2 (eB (rBth S N Bb))))
      (R.ofQ_le (mq_le_of (Nat.le_add_right (2 * eB (rBth S N Bb)) S)))
  exact e

theorem w_le_expB {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) (N Bb : Nat) :
    R.Le (n1 w) (R.ofQ (qn (expBth S N Bb))) :=
  R.le_trans hS (R.ofQ_le (mq_le_of (Nat.le_add_left S (2 * eB (rBth S N Bb)))))

/-- **`z ↦ e^{wz}` has derivative `e^{wz} w` on `rHS N`.** -/
theorem expLin_rHS {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) (N : Nat) :
    HasDerivOnD (rHS N hφ).In (fun z _ => cexp (w * z)) (fun z _ => cexp (w * z) * w)
      (fun k => 0 + (expBth S N Bb + 1) * (ωe (cxB (rBth S N Bb + 1) * ((expBth S N Bb + 1) * (2 * k + 1 + 1) + 1)) + 1)) :=
  compD (E := fun y => R.Le (n1 y) (R.ofQ (qn (rBth S N Bb))))
    (fun h hy => R.le_of_eqv_of_le (R.eqv_symm (n1_respects h)) hy) (exp_hasDerivOnD (rBth S N Bb))
    (fun h => cexp_respects h) (linD w) (fun z hz => wz_ball hS hφ hbB hz)
    (fun z hz => exp_wz_bd hS hφ hbB hz) (fun _ _ => w_le_expB hS N Bb)

/-! ## The theta factor and its derivative on `rHS N` -/

/-- `Ψ` on `rHS N` (the same series as `Psi`, with the rectangle as domain). -/
abbrev PsiN {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : C) (hu : (rHS N hφ).In u) : C :=
  psiC (D := (rHS N hφ).In) (Kk := Kk) (rHS_DK hc hφ N) u hu

abbrev PsiN' {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : C) (hu : (rHS N hφ).In u) : C :=
  psiC' (D := (rHS N hφ).In) (Kk := Kk) (X := XN N) (rHS_DK hc hφ N) (rHS_expX hφ N) u hu

/-- The bounds of `Ψ` and `Ψ'` on `rHS N`. -/
abbrev BPsi (Kk : Nat) : Nat := (Kk + 1) * (0 + 2) + 2
abbrev BPsi' (Kk N : Nat) : Nat := 4 * XN N * ((Kk + 1) * (Kk + 1)) * (0 + 2) + 2

theorem PsiN_bd {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : C) (hu : (rHS N hφ).In u) :
    R.Le (n1 (PsiN hc hφ N u hu)) (R.ofQ (qn (BPsi Kk))) := dLim_bd _

theorem PsiN'_bd {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : C) (hu : (rHS N hφ).In u) :
    R.Le (n1 (PsiN' hc hφ N u hu)) (R.ofQ (qn (BPsi' Kk N))) := dLim_bd _

/-- The derivative series `Ψ'(u) = Σₙ −λₙ e^u e^{−λₙ e^u}` as a total function on `DK`, with the
  pointwise bound `‖e^u‖ ≤ bound(‖e^u‖)`. -/
abbrev DKX (Kk X : Nat) (u : C) : Prop := DK Kk u ∧ R.Le (n1 (cexp u)) (R.ofQ (qn X))

theorem exp_le_bound (u : C) : R.Le (n1 (cexp u)) (R.ofQ (qn (R.bound (n1 (cexp u))))) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

abbrev PsiD (Kk : Nat) (u : C) (hu : DK Kk u) : C :=
  psiC' (D := DKX Kk (R.bound (n1 (cexp u)))) (Kk := Kk) (X := R.bound (n1 (cexp u)))
    (fun _ h => h.1) (fun _ h => h.2) u ⟨hu, exp_le_bound u⟩

/-- **The total derivative** `G(z) = e^{w·clS z} w Ψ(clS z) + e^{w·clS z} Ψ'(clS z)`. -/
def Gth (w : C) (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (z : C) : C :=
  cexp (w * clS φ z) * w * Psi Kk (clS φ z) (clS_DK hc hφ z) + cexp (w * clS φ z) * PsiD Kk (clS φ z) (clS_DK hc hφ z)

/-- On `rHS N`: `H(z) = e^{wz} Ψ_N(z)`. -/
theorem Hth_on {w : C} {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {N : Nat} {z : C}
    (hz : (rHS N hφ).In z) :
    Eqv (Hth w φ hc (Q.le_of_lt hφ) z) (cexp (w * z) * PsiN hc hφ N z hz) :=
  mul_respects (cexp_respects (mul_respects (eqv_refl _) (clS_on hφ hz)))
    (dLim_congr _ _ fun n => cexp_respects (mul_respects (eqv_refl _) (cexp_respects (clS_on hφ hz))))

/-- On `rHS N`: `G(z) = e^{wz} w Ψ_N(z) + e^{wz} Ψ_N'(z)`. -/
theorem Gth_on {w : C} {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {N : Nat} {z : C}
    (hz : (rHS N hφ).In z) :
    Eqv (Gth w φ hc (Q.le_of_lt hφ) z) (cexp (w * z) * w * PsiN hc hφ N z hz + cexp (w * z) * PsiN' hc hφ N z hz) := by
  have ec := clS_on hφ hz
  refine add_respects (mul_respects (mul_respects (cexp_respects (mul_respects (eqv_refl _) ec)) (eqv_refl _))
    (dLim_congr _ _ fun n => cexp_respects (mul_respects (eqv_refl _) (cexp_respects ec)))) ?_
  refine mul_respects (cexp_respects (mul_respects (eqv_refl _) ec)) (dLim_congr _ _ fun n => ?_)
  exact mul_respects (mul_respects (eqv_refl _) (cexp_respects ec)) (cexp_respects (mul_respects (eqv_refl _) (cexp_respects ec)))

/-! ## Holomorphy and uniform continuity -/

/-- The modulus of `H` on `rHS N` (from `mulD`). -/
abbrev ωHth (S Kk Bb N : Nat) : Nat → Nat := fun k =>
  (0 + (expBth S N Bb + 1) * (ωe (cxB (rBth S N Bb + 1) * ((expBth S N Bb + 1) * (2 * (BPsi Kk * (3 * k + 2 + 1)) + 1 + 1) + 1)) + 1)) +
    (tK2 Kk (XN N) * (0 + 2) * (expBth S N Bb * (3 * k + 2 + 1) + 1) + 0) +
    BPsi' Kk N * (expBth S N Bb * S + 1) * (3 * k + 2 + 1)

/-- **`H` has the derivative `G` on every `rHS N`.** -/
theorem Hth_deriv {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (N : Nat) :
    HasDerivOnD (rHS N hφ).In (fun z _ => Hth w φ hc (Q.le_of_lt hφ) z) (fun z _ => Gth w φ hc (Q.le_of_lt hφ) z)
      (ωHth S Kk Bb N) := by
  have hF := expLin_rHS hS hφ hbB N
  have hG := psiC_hasDeriv (D := (rHS N hφ).In) (Kk := Kk) (X := XN N) (rHS_DK hc hφ N) (rHS_expX hφ N)
  have hBF' : ∀ z (hz : (rHS N hφ).In z), R.Le (n1 (cexp (w * z) * w)) (R.ofQ (qn (expBth S N Bb * S))) := fun z hz =>
    R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (exp_wz_bd hS hφ hbB hz) hS (R.ofQ_le (Q.ofNat_nonneg _))
      (n1_nonneg _)) (R.le_of_eqv (qn_mul_eqv _ _)))
  have hM := mulD hF hG (fun z hz => exp_wz_bd hS hφ hbB hz) hBF' (PsiN_bd hc hφ N) (PsiN'_bd hc hφ N)
  exact hasDerivOnD_congrG (hasDerivOnD_congr hM fun z hz => eqv_symm (Hth_on hc hφ hz))
    fun z hz => eqv_symm (Gth_on hc hφ hz)

/-- The bound of `G` on `rHS N`. -/
abbrev BGth (S Kk Bb N : Nat) : Nat := expBth S N Bb * S * BPsi Kk + expBth S N Bb * BPsi' Kk N

theorem Gth_bd {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (N : Nat) :
    ∀ z (hz : (rHS N hφ).In z), R.Le (n1 (Gth w φ hc (Q.le_of_lt hφ) z)) (R.ofQ (qn (BGth S Kk Bb N))) := by
  intro z hz
  have h1 : R.Le (n1 (cexp (w * z) * w * PsiN hc hφ N z hz)) (R.ofQ (qn (expBth S N Bb * S * BPsi Kk))) := by
    refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (n1_mul_le _ _) (rmul_le2 (exp_wz_bd hS hφ hbB hz) hS
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (PsiN_bd hc hφ N z hz)
      (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (n1_nonneg _)) ?_)
    exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_refl _))
      (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by pring))))
  have h2 : R.Le (n1 (cexp (w * z) * PsiN' hc hφ N z hz)) (R.ofQ (qn (expBth S N Bb * BPsi' Kk N))) :=
    R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (exp_wz_bd hS hφ hbB hz) (PsiN'_bd hc hφ N z hz)
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (qn_mul_eqv _ _)))
  refine R.le_of_eqv_of_le (n1_respects (Gth_on hc hφ hz)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h1 h2)
    (R.le_of_eqv (mq_add _ _))))

/-- The uniform-continuity modulus of `H` on `rHS N`. -/
abbrev ωUS (S Kk Bb N : Nat) : Nat → Nat := fun k => ωHth S Kk Bb N 0 + (BGth S Kk Bb N + 1) * (k + 1)

/-- **`H` is uniformly continuous on every `rHS N`.** -/
theorem Hth_ucs {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (N : Nat) :
    UCS (rHS N hφ).In (Hth w φ hc (Q.le_of_lt hφ)) (ωUS S Kk Bb N) :=
  ucs_of_deriv (fun h ha => Rct.In_respects h ha) (fun h => Hth_respects w φ hc (Q.le_of_lt hφ) h)
    (Hth_deriv hS hc hφ hbB N) (Gth_bd hS hc hφ hbB N)

end C

end TDLean.PureReal
