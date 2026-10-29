/-
  TDLean.Constructive.CxRSThetaHolo -- **the theta integrand is holomorphic on the half-strip rectangles**
  (W585, Riemann–Siegel RS2b): on every `rHS N = [0, N+1] × [0, φ]` the clamped integrand
  `H(z) = e^{w·clS z} Ψ(clS z)` (`Cx.Hth`) agrees with `e^{wz} Ψ(z)`, has the derivative
  `G(z) = e^{wz} w Ψ(z) + e^{wz} Ψ'(z)` (`Cx.Gth`, with `Ψ' = Σ −λₙ e^z e^{−λₙ e^z}` from `CxThetaCx`), and is
  uniformly continuous with an explicit modulus.

  * `z ↦ e^{wz}` has derivative `e^{wz} w` on `rHS N` (`Cx.expLin_rHS`: `Cx.compD` of `exp` on the ball
    `‖y‖ ≤ S(N+1+Bb)` with the linear map, `Cx.linD`);
  * `Ψ` has derivative `Ψ'` there (`Cx.psiC_hasDeriv` with `Re e^u ≥ κ` from `Cx.CosLow` and
    `‖e^u‖ ≤ 2 eB(N+1)`);
  * the product rule `Cx.mulD` with the bounds `‖e^{wz}‖ ≤ 2 eB(S(N+1+Bb))`, `‖Ψ‖ ≤ 2(Kk+1)+2`,
    `‖Ψ'‖ ≤ 8X(Kk+1)² + 2` (`Cx.dLim_bd`), then the congruences to the clamped total functions
    (`Cx.Hth_deriv`), and `Cx.ucs_of_deriv` (`Cx.Hth_ucs`).

  Together with `Cx.Hth_decay` these are the hypotheses of `Cx.hint_rotate` for the theta integrand.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSTheta
import TDLean.Constructive.CxDerivRulesD
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxRectCIF
import TDLean.Constructive.CxNewmanGlobal

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The rectangles `rHS N` -/

/-- `‖z‖ ≤ N + 1 + Bb` on `rHS N`. -/
theorem rHS_norm {N Bb : Nat} {φ : Q} (hφ : Q.Lt 0 φ) (hbB : Q.Le φ (mq Bb)) {z : Cx}
    (hz : (rHS N hφ).In z) : R.Le (norm z) (R.ofQ (mq (N + 1 + Bb))) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  have hre : R.Le (R.abs z.re) (R.ofQ (mq (N + 1))) := R.le_of_eqv_of_le (R.abs_of_nonneg h1) h2
  have him : R.Le (R.abs z.im) (R.ofQ (mq Bb)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg h3) (R.le_trans h4 (R.ofQ_le hbB))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (mq_add _ _))

/-- The strip condition `Re e^u ≥ κ` on `rHS N`. -/
theorem rHS_DK {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) :
    ∀ u, (rHS N hφ).In u → DK Kk u := fun u hu => strip_DK hc hu.1.1 hu.2.1 hu.2.2

/-- The bound `X_N = 2 eB(N+1)` of `‖e^u‖` on `rHS N`. -/
abbrev XN (N : Nat) : Nat := 2 * eB (N + 1)

theorem rHS_expX {φ : Q} (hφ : Q.Lt 0 φ) (N : Nat) :
    ∀ u, (rHS N hφ).In u → R.Le (norm (exp u)) (R.ofQ (mq (XN N))) := fun u hu =>
  R.le_trans (norm_exp_le2 u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hu.1.2) (exp_le_eB (N + 1))))
    (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qeq)))))

/-- On `rHS N` the clamp is the identity. -/
theorem clS_on {φ : Q} (hφ : Q.Lt 0 φ) {N : Nat} {z : Cx} (hz : (rHS N hφ).In z) : Eqv (clS φ z) z :=
  ⟨R.rpos_of_nonneg hz.1.1, R.clampQ_eqv hz.2.1 hz.2.2⟩

/-! ## The linear map and the exponential -/

/-- `z ↦ c z` has derivative `c` on any domain (the remainder is `0`). -/
theorem linD {D : Cx → Prop} (c : Cx) :
    HasDerivOnD D (fun z _ => c * z) (fun z _ => c) (fun _ => 0) := by
  intro k z h _ _ _
  have e : Eqv (c * (z + h) + -(c * z) + -(c * h)) (ofR (R.ofQ 0)) :=
    ⟨RE.eqv [c.re, c.im, z.re, z.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5)))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
     RE.eqv [c.re, c.im, z.re, z.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
        (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩
  exact R.le_of_eqv_of_le (norm_zero_eqv e) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))

/-- The ball radius for `w z` on `rHS N`, and the bound for `‖e^{wz}‖` and `‖w‖`. -/
abbrev rBth (S N Bb : Nat) : Nat := S * (N + 1 + Bb)
abbrev expBth (S N Bb : Nat) : Nat := 2 * eB (rBth S N Bb) + S

theorem wz_ball {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (mq Bb)) {N : Nat} {z : Cx} (hz : (rHS N hφ).In z) :
    R.Le (norm (w * z)) (R.ofQ (mq (rBth S N Bb))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hS (rHS_norm hφ hbB hz) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qeq)))))

theorem exp_wz_bd {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (mq Bb)) {N : Nat} {z : Cx} (hz : (rHS N hφ).In z) :
    R.Le (norm (exp (w * z))) (R.ofQ (mq (expBth S N Bb))) := by
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (wz_ball hS hφ hbB hz))))
      (exp_le_eB _))) ?_)
  have e : R.Le (R.ofQ (mq 2) * R.ofQ (mq (eB (rBth S N Bb)))) (R.ofQ (mq (expBth S N Bb))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (Q.le_of_eqv_of_le
      (by qeq : Q.Eqv (mq 2 * mq (eB (rBth S N Bb))) (mq (2 * eB (rBth S N Bb))))
      (ofInt_le (Int.ofNat_le.mpr (Nat.le_add_right _ _)))))
  exact e

theorem w_le_expB {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) (N Bb : Nat) :
    R.Le (norm w) (R.ofQ (mq (expBth S N Bb))) :=
  R.le_trans hS (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.le_add_left _ _))))

/-- **`z ↦ e^{wz}` has derivative `e^{wz} w` on `rHS N`.** -/
theorem expLin_rHS {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (mq Bb)) (N : Nat) :
    HasDerivOnD (rHS N hφ).In (fun z _ => exp (w * z)) (fun z _ => exp (w * z) * w)
      (fun k => 0 + (expBth S N Bb + 1) * (expC (rBth S N Bb) * ((expBth S N Bb + 1) * (2 * k + 1 + 1) + 1) + 1)) :=
  compD (E := fun y => R.Le (norm y) (R.ofQ (mq (rBth S N Bb))))
    (fun h hy => R.le_of_eqv_of_le (R.eqv_symm (norm_respects h)) hy) (exp_hasDerivOnD (rBth S N Bb))
    (fun h => exp_respects h) (linD w) (fun z hz => wz_ball hS hφ hbB hz)
    (fun z hz => exp_wz_bd hS hφ hbB hz) (fun _ _ => w_le_expB hS N Bb)

/-! ## The theta factor and its derivative on `rHS N` -/

/-- `Ψ` on `rHS N` (the same series as `Psi`, with the rectangle as domain). -/
abbrev PsiN {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : Cx) (hu : (rHS N hφ).In u) : Cx :=
  psiC (D := (rHS N hφ).In) (Kk := Kk) (rHS_DK hc hφ N) u hu

abbrev PsiN' {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : Cx) (hu : (rHS N hφ).In u) : Cx :=
  psiC' (D := (rHS N hφ).In) (Kk := Kk) (X := XN N) (rHS_DK hc hφ N) (rHS_expX hφ N) u hu

/-- The bounds of `Ψ` and `Ψ'` on `rHS N`. -/
abbrev BPsi (Kk : Nat) : Nat := (Kk + 1) * (0 + 2) + 2
abbrev BPsi' (Kk N : Nat) : Nat := 4 * XN N * ((Kk + 1) * (Kk + 1)) * (0 + 2) + 2

theorem PsiN_bd {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : Cx) (hu : (rHS N hφ).In u) :
    R.Le (norm (PsiN hc hφ N u hu)) (R.ofQ (mq (BPsi Kk))) := dLim_bd _

theorem PsiN'_bd {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (N : Nat) (u : Cx) (hu : (rHS N hφ).In u) :
    R.Le (norm (PsiN' hc hφ N u hu)) (R.ofQ (mq (BPsi' Kk N))) := dLim_bd _

/-- The derivative series `Ψ'(u) = Σₙ −λₙ e^u e^{−λₙ e^u}` as a total function on `DK`, with the
  pointwise bound `‖e^u‖ ≤ bound(‖e^u‖)`. -/
abbrev DKX (Kk X : Nat) (u : Cx) : Prop := DK Kk u ∧ R.Le (norm (exp u)) (R.ofQ (mq X))

theorem exp_le_bound (u : Cx) : R.Le (norm (exp u)) (R.ofQ (mq (R.bound (norm (exp u))))) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

abbrev PsiD (Kk : Nat) (u : Cx) (hu : DK Kk u) : Cx :=
  psiC' (D := DKX Kk (R.bound (norm (exp u)))) (Kk := Kk) (X := R.bound (norm (exp u)))
    (fun _ h => h.1) (fun _ h => h.2) u ⟨hu, exp_le_bound u⟩

/-- **The total derivative** `G(z) = e^{w·clS z} w Ψ(clS z) + e^{w·clS z} Ψ'(clS z)`. -/
def Gth (w : Cx) (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (z : Cx) : Cx :=
  exp (w * clS φ z) * w * Psi Kk (clS φ z) (clS_DK hc hφ z) + exp (w * clS φ z) * PsiD Kk (clS φ z) (clS_DK hc hφ z)

/-- On `rHS N`: `H(z) = e^{wz} Ψ_N(z)`. -/
theorem Hth_on {w : Cx} {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {N : Nat} {z : Cx}
    (hz : (rHS N hφ).In z) :
    Eqv (Hth w φ hc (Q.le_of_lt hφ) z) (exp (w * z) * PsiN hc hφ N z hz) :=
  mul_respects (exp_respects (mul_respects (eqv_refl _) (clS_on hφ hz)))
    (dLim_congr _ _ fun n => exp_respects (mul_respects (eqv_refl _) (exp_respects (clS_on hφ hz))))

/-- On `rHS N`: `G(z) = e^{wz} w Ψ_N(z) + e^{wz} Ψ_N'(z)`. -/
theorem Gth_on {w : Cx} {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {N : Nat} {z : Cx}
    (hz : (rHS N hφ).In z) :
    Eqv (Gth w φ hc (Q.le_of_lt hφ) z) (exp (w * z) * w * PsiN hc hφ N z hz + exp (w * z) * PsiN' hc hφ N z hz) := by
  have ec := clS_on hφ hz
  refine add_respects (mul_respects (mul_respects (exp_respects (mul_respects (eqv_refl _) ec)) (eqv_refl _))
    (dLim_congr _ _ fun n => exp_respects (mul_respects (eqv_refl _) (exp_respects ec)))) ?_
  refine mul_respects (exp_respects (mul_respects (eqv_refl _) ec)) (dLim_congr _ _ fun n => ?_)
  exact mul_respects (mul_respects (eqv_refl _) (exp_respects ec)) (exp_respects (mul_respects (eqv_refl _) (exp_respects ec)))

/-! ## Holomorphy and uniform continuity -/

/-- The modulus of `H` on `rHS N` (from `mulD`). -/
abbrev ωHth (S Kk Bb N : Nat) : Nat → Nat := fun k =>
  (0 + (expBth S N Bb + 1) * (expC (rBth S N Bb) * ((expBth S N Bb + 1) * (2 * (BPsi Kk * (3 * k + 2 + 1)) + 1 + 1) + 1) + 1)) +
    (tK2 Kk (XN N) * (0 + 2) * (expBth S N Bb * (3 * k + 2 + 1) + 1) + 0) +
    BPsi' Kk N * (expBth S N Bb * S + 1) * (3 * k + 2 + 1)

/-- **`H` has the derivative `G` on every `rHS N`.** -/
theorem Hth_deriv {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (N : Nat) :
    HasDerivOnD (rHS N hφ).In (fun z _ => Hth w φ hc (Q.le_of_lt hφ) z) (fun z _ => Gth w φ hc (Q.le_of_lt hφ) z)
      (ωHth S Kk Bb N) := by
  have hF := expLin_rHS hS hφ hbB N
  have hG := psiC_hasDeriv (D := (rHS N hφ).In) (Kk := Kk) (X := XN N) (rHS_DK hc hφ N) (rHS_expX hφ N)
  have hBF' : ∀ z (hz : (rHS N hφ).In z), R.Le (norm (exp (w * z) * w)) (R.ofQ (mq (expBth S N Bb * S))) := fun z hz =>
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (exp_wz_bd hS hφ hbB hz) hS (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qeq)))))
  have hM := mulD hF hG (fun z hz => exp_wz_bd hS hφ hbB hz) hBF' (PsiN_bd hc hφ N) (PsiN'_bd hc hφ N)
  exact hasDerivOnD_congrG (hasDerivOnD_congr hM fun z hz => eqv_symm (Hth_on hc hφ hz))
    fun z hz => eqv_symm (Gth_on hc hφ hz)

/-- The bound of `G` on `rHS N`. -/
abbrev BGth (S Kk Bb N : Nat) : Nat := expBth S N Bb * S * BPsi Kk + expBth S N Bb * BPsi' Kk N

theorem Gth_bd {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (N : Nat) :
    ∀ z (hz : (rHS N hφ).In z), R.Le (norm (Gth w φ hc (Q.le_of_lt hφ) z)) (R.ofQ (mq (BGth S Kk Bb N))) := by
  intro z hz
  have h1 : R.Le (norm (exp (w * z) * w * PsiN hc hφ N z hz)) (R.ofQ (mq (expBth S N Bb * S * BPsi Kk))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 (exp_wz_bd hS hφ hbB hz) hS
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (PsiN_bd hc hφ N z hz)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) ?_)
    exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_refl _))
      (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qeq))))
  have h2 : R.Le (norm (exp (w * z) * PsiN' hc hφ N z hz)) (R.ofQ (mq (expBth S N Bb * BPsi' Kk N))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (exp_wz_bd hS hφ hbB hz) (PsiN'_bd hc hφ N z hz)
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qeq)))))
  refine R.le_of_eqv_of_le (norm_respects (Gth_on hc hφ hz)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 h2)
    (R.le_of_eqv (mq_add _ _))))

/-- The uniform-continuity modulus of `H` on `rHS N`. -/
abbrev ωUS (S Kk Bb N : Nat) : Nat → Nat := fun k => ωHth S Kk Bb N 0 + (BGth S Kk Bb N + 1) * (k + 1)

/-- **`H` is uniformly continuous on every `rHS N`.** -/
theorem Hth_ucs {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (N : Nat) :
    UCS (rHS N hφ).In (Hth w φ hc (Q.le_of_lt hφ)) (ωUS S Kk Bb N) :=
  ucs_of_deriv (fun h ha => Rct.In_respects h ha) (fun h => Hth_respects w φ hc (Q.le_of_lt hφ) h)
    (Hth_deriv hS hc hφ hbB N) (Gth_bd hS hc hφ hbB N)

end Cx

end TDLean.Constructive
