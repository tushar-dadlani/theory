/-
  TDLean.Constructive.CxPerron1 -- **W396: the Perron kernel `1/s` around rectangles of any width**.

  For `y = e^ℓ`, `1 < c ≤ 2`, `V = ∫_{−(T+2)}^{T+2} y^{c+it}/(c+it) · i dt` and any width `W`:
  * `Cx.perron1_pos` (`ℓ ≥ 0`, rectangle `[−(W+3), c]`, pole `0` inside):
    **`‖V − 2πi‖ ≤ 4(W+5)·e_H + 2(2T+4)·e_V`**;
  * `Cx.perron1_neg` (`ℓ ≤ 0`, rectangle `[c, W+3]`, no pole): **`‖V‖ ≤ 4(W+5)·e_H + 2(2T+4)·e_V`**,
  with `e_H = 2e^{cℓ}·2/(T+2)` on the horizontal sides and `e_V = 2e^{∓(W+3)ℓ}·2/(W+3)` on the far side.
  Unlike `1/(s(s+1))` (W298), `1/s` decays only like `1/T`, so the sides are bounded separately
  (`Cx.rint_sub_right2`, `Cx.rint_add_left2`); the width is chosen later against `ℓ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerronD

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The integrand of `∫ y^s/s ds` along `Re s = c`, `|Im s| ≤ T+2`. -/
def pI1 (ℓ : R) (c : Q) (T : Nat) (t : R) : Cx :=
  ePow ℓ (vp c (-mq (T + 2)) (mq (T + 2)) t) * kern 0 0 (0 + 1) (vp c (-mq (T + 2)) (mq (T + 2)) t) * cI

/-- The horizontal-side bound `2e^{cℓ}·2/(T+2)`. -/
abbrev eH1 (ℓ : R) (c : Q) (T : Nat) : R := R.ofQ (mq 2) * R.exp (R.ofQ c * ℓ) * R.ofQ (mq 2 * invSucc (T + 1))

/-- The far-side bound `2e^{xℓ}·2/(W+3)`. -/
abbrev eV1 (ℓ : R) (x : Q) (W : Nat) : R := R.ofQ (mq 2) * R.exp (R.ofQ x * ℓ) * R.ofQ (mq 2 * invSucc (W + 2))

theorem eH1_nonneg (ℓ : R) (c : Q) (T : Nat) : R.Le (R.ofQ 0) (eH1 ℓ c T) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)))

theorem eV1_nonneg (ℓ : R) (x : Q) (W : Nat) : R.Le (R.ofQ 0) (eV1 ℓ x W) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)))

/-- **`∮` minus the right side**, with separate bounds for the horizontal sides and the left side. -/
theorem rint_sub_right2 {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {eH eV : R} (heH : R.Le (R.ofQ 0) eH) (heV : R.Le (R.ofQ 0) eV)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) eH ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) eH ∧
      R.Le (norm (F (vp r.x1 r.y1 r.y2 t))) eV) :
    R.Le (norm (rint F r hF hM + -intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI)
        (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2))
      ((eH * R.ofQ (Q.abs (r.x2 - r.x1)) + eH * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (eH * R.ofQ (Q.abs (r.x2 - r.x1)) + eH * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (eV * R.ofQ (Q.abs (r.y2 - r.y1)) + eV * R.ofQ (Q.abs (r.y2 - r.y1)))) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 heH fun t _ => (hb t).1
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 heH fun t _ => (hb t).2.1
  have b4 := intI_bound_R (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2 heV fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2
  exact R.le_of_eqv_of_le (norm_respects (sub_right_alg _ _ _ _)) (R.le_trans (norm3 _ _ _)
    (R.add_le_add (R.add_le_add b1 b3) b4))

/-- **`∮` plus the left side**, with separate bounds for the horizontal sides and the right side. -/
theorem rint_add_left2 {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {eH eV : R} (heH : R.Le (R.ofQ 0) eH) (heV : R.Le (R.ofQ 0) eV)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) eH ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) eH ∧
      R.Le (norm (F (vp r.x2 r.y1 r.y2 t))) eV) :
    R.Le (norm (rint F r hF hM + intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI)
        (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2))
      ((eH * R.ofQ (Q.abs (r.x2 - r.x1)) + eH * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (eV * R.ofQ (Q.abs (r.y2 - r.y1)) + eV * R.ofQ (Q.abs (r.y2 - r.y1))) +
        (eH * R.ofQ (Q.abs (r.x2 - r.x1)) + eH * R.ofQ (Q.abs (r.x2 - r.x1)))) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 heH fun t _ => (hb t).1
  have b2 := intI_bound_R (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2 heV fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 heH fun t _ => (hb t).2.1
  exact R.le_of_eqv_of_le (norm_respects (add_left_alg _ _ _ _)) (R.le_trans (norm3' _ _ _)
    (R.add_le_add (R.add_le_add b1 b2) b3))

theorem k0_bd (ℓ : R) {x : Q} {z : Cx} (hre : R.Le (z.re * ℓ) (R.ofQ x * ℓ)) {D : Nat}
    (b0 : R.Le (norm (kern 0 0 (0 + 1) z)) (R.ofQ (mq 2 * invSucc (D + 1)))) :
    R.Le (norm (ePow ℓ z * kern 0 0 (0 + 1) z)) (R.ofQ (mq 2) * R.exp (R.ofQ x * ℓ) * R.ofQ (mq 2 * invSucc (D + 1))) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (ePow_bd hre) b0
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)) (norm_nonneg _))

theorem q_far1 (T : Nat) : Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem q_far2 (T : Nat) : Q.Le (0 + mq (T + 2)) (mq (T + 2)) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-! ### `y ≥ 1`: the pole at `0` inside -/

/-- **The Perron kernel `1/s`, `y ≥ 1`**: `‖V − 2πi‖ ≤ 4(W+5)e_H + 2(2T+4)e_V`. -/
theorem perron1_pos (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat) (hℓ : R.Le (R.ofQ 0) ℓ)
    {M : Nat} {ω : Nat → Nat} (hg : UCI (pI1 ℓ c T) M ω) (ha : Q.Le (Q.abs (-mq (T + 2))) (mq M))
    (hb : Q.Le (Q.abs (mq (T + 2))) (mq M)) :
    R.Le (norm (intI (pI1 ℓ c T) hg ha hb + -c2pi))
      ((eH1 ℓ c T * R.ofQ (mq (W + 5)) + eH1 ℓ c T * R.ofQ (mq (W + 5))) +
        (eH1 ℓ c T * R.ofQ (mq (W + 5)) + eH1 ℓ c T * R.ofQ (mq (W + 5))) +
        (eV1 ℓ (-mq (W + 3)) W * R.ofQ (mq (2 * T + 4)) + eV1 ℓ (-mq (W + 3)) W * R.ofQ (mq (2 * T + 4)))) := by
  have hM := rA_bd c hc hc2 T W
  obtain ⟨G, ωd, BE, B', hd, hbE, hb'⟩ := holo_ePowA ℓ hc hc2 T W
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rA c hc T W).In a → (rA c hc T W).In b := fun h ha => Rct.In_respects h ha
  have hE := ucs_of_deriv hDe hFe hd hb'
  have k0 := kucs (pM T W) q_abs0 hM
  have kb0 := kb2 (pM T W) q_abs0 hM
  have h0 := ucs_mul hE k0 (fun z hz => hbE z hz) kb0
  have c0 := cifA0 ℓ hc hc2 T W h0
  have hval : Eqv (rint (fun z => ePow ℓ z * kern 0 0 (0 + 1) z) (rA c hc T W) h0 hM) c2pi :=
    eqv_trans c0 (eqv_trans (mul_respects (eqv_refl _) (ePow_ctr0 ℓ)) (cmul1 _))
  have hre : ∀ z, (rA c hc T W).In z → R.Le (z.re * ℓ) (R.ofQ c * ℓ) := fun z hz => reℓ_le_pos hℓ hz.1.2
  have sb := rint_sub_right2 h0 hM (eH1_nonneg ℓ c T) (eV1_nonneg ℓ (-mq (W + 3)) W) fun t =>
    ⟨k0_bd ℓ (hre _ (hp_in _ (Q.le_refl _) (Q.le_of_lt (rA c hc T W).hy) t))
        (kfar T (Or.inr (farHi (q_far1 T) (R.le_refl _)))),
     k0_bd ℓ (hre _ (hp_in _ (Q.le_of_lt (rA c hc T W).hy) (Q.le_refl _) t))
        (kfar T (Or.inr (farLo (q_far2 T) (R.le_refl _)))),
     k0_bd ℓ (z := vp (-mq (W + 3)) (-mq (T + 2)) (mq (T + 2)) t) (x := -mq (W + 3)) (R.le_refl _)
        (kfar (W + 1) (z := vp (-mq (W + 3)) (-mq (T + 2)) (mq (T + 2)) t) (px := 0)
          (Or.inl (farHi (q_far1 (W + 1)) (R.le_refl _))))⟩
  have X := R.ofQ_le (wA_x c hc hc2 W)
  have Y := R.ofQ_le (wA_y T)
  have eH0 := eH1_nonneg ℓ c T
  have eV0 := eV1_nonneg ℓ (-mq (W + 3)) W
  have sb2 := R.le_trans sb (R.add_le_add (R.add_le_add
    (R.add_le_add (R.mul_le_mul_left' eH0 X) (R.mul_le_mul_left' eH0 X))
    (R.add_le_add (R.mul_le_mul_left' eH0 X) (R.mul_le_mul_left' eH0 X)))
    (R.add_le_add (R.mul_le_mul_left' eV0 Y) (R.mul_le_mul_left' eV0 Y)))
  have eV := intI_congr (vp_uci h0 (Q.le_of_lt (rA c hc T W).hx) (Q.le_refl _) (pM T W)) hg hM.y1 hM.y2
    ha hb (fun _ => eqv_refl _)
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hval)
    (neg_respects (eqv_symm eV)))) sb2)

/-! ### `y ≤ 1`: no pole -/

section
variable (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat)

include hc in
theorem holo_k0B : HoloOn (rB c hc2 T W).In (fun z _ => ePow ℓ z * kern 0 0 (0 + 1) z) := by
  have hB : ∀ z, (rB c hc2 T W).In z → Ball (pM T W + pM T W) z := fun z hz => in_ball (rB_bd c hc hc2 T W) hz
  have h0 : HoloOn (rB c hc2 T W).In (fun z hz => inv (z + -ctr 0 0) ⟨0, far_norm (farB0 hc hc2 T W hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr 0 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (farB0 hc hc2 T W hz))
  have hk := holo_congr h0 (F' := fun z _ => kern 0 0 (0 + 1) z) fun z hz =>
    eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl 0) (farB0 hc hc2 T W hz)) _)
  exact holo_mul (holo_mono (D := Ball (pM T W + pM T W)) (F := fun s _ => ePow ℓ s) hB (holo_ePow _ ℓ)) hk

include hc in
/-- **`∮_{∂rB} y^s/s = 0`.** -/
theorem cauchyB1 {ωH : Nat → Nat} (hH : UCS (rB c hc2 T W).In (fun z => ePow ℓ z * kern 0 0 (0 + 1) z) ωH) :
    Eqv (rint (fun z => ePow ℓ z * kern 0 0 (0 + 1) z) (rB c hc2 T W) hH (rB_bd c hc hc2 T W)) (ofR (R.ofQ 0)) := by
  obtain ⟨G, ωd, B, B', hd, hb, hb'⟩ := holo_k0B ℓ hc hc2 T W
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a * kern 0 0 (0 + 1) a) (ePow ℓ b * kern 0 0 (0 + 1) b) :=
    fun h => mul_respects (ePow_respects ℓ h) (kern_respects _ _ _ h)
  have hDe : ∀ {a b : Cx}, Eqv a b → (rB c hc2 T W).In a → (rB c hc2 T W).In b :=
    fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb'
  have e := rect_cauchy hFe hF hd (M := pM T W) (by unfold pM; omega) (rB c hc2 T W) (fun _ h => h)
    (rB_bd c hc hc2 T W)
  exact eqv_trans (rint_congr hH (hF.mono fun _ h => h) _ _ fun z _ => eqv_refl _) e

end

/-- **The Perron kernel `1/s`, `y ≤ 1`**: `‖V‖ ≤ 4(W+5)e_H + 2(2T+4)e_V`. -/
theorem perron1_neg (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat) (hℓ : R.Le ℓ (R.ofQ 0))
    {M : Nat} {ω : Nat → Nat} (hg : UCI (pI1 ℓ c T) M ω) (ha : Q.Le (Q.abs (-mq (T + 2))) (mq M))
    (hb : Q.Le (Q.abs (mq (T + 2))) (mq M)) :
    R.Le (norm (intI (pI1 ℓ c T) hg ha hb))
      ((eH1 ℓ c T * R.ofQ (mq (W + 5)) + eH1 ℓ c T * R.ofQ (mq (W + 5))) +
        (eV1 ℓ (mq (W + 3)) W * R.ofQ (mq (2 * T + 4)) + eV1 ℓ (mq (W + 3)) W * R.ofQ (mq (2 * T + 4))) +
        (eH1 ℓ c T * R.ofQ (mq (W + 5)) + eH1 ℓ c T * R.ofQ (mq (W + 5)))) := by
  have hM := rB_bd c hc hc2 T W
  obtain ⟨G, ωd, BE, B', hd, hbE, hb'⟩ := holo_mono (D := Ball (pM T W + pM T W)) (D' := (rB c hc2 T W).In)
    (F := fun s _ => ePow ℓ s) (fun z hz => in_ball hM hz) (holo_ePow (pM T W + pM T W) ℓ)
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rB c hc2 T W).In a → (rB c hc2 T W).In b := fun h ha => Rct.In_respects h ha
  have hE := ucs_of_deriv hDe hFe hd hb'
  have k0 := kucs (pM T W) q_abs0 hM
  have kb0 := kb2 (pM T W) q_abs0 hM
  have h0 := ucs_mul hE k0 (fun z hz => hbE z hz) kb0
  have c0 := cauchyB1 ℓ hc hc2 T W h0
  have hre : ∀ z, (rB c hc2 T W).In z → R.Le (z.re * ℓ) (R.ofQ c * ℓ) := fun z hz => reℓ_le_neg hℓ hz.1.1
  have sb := rint_add_left2 h0 hM (eH1_nonneg ℓ c T) (eV1_nonneg ℓ (mq (W + 3)) W) fun t =>
    ⟨k0_bd ℓ (hre _ (hp_in _ (Q.le_refl _) (Q.le_of_lt (rB c hc2 T W).hy) t))
        (kfar T (Or.inr (farHi (q_far1 T) (R.le_refl _)))),
     k0_bd ℓ (hre _ (hp_in _ (Q.le_of_lt (rB c hc2 T W).hy) (Q.le_refl _) t))
        (kfar T (Or.inr (farLo (q_far2 T) (R.le_refl _)))),
     k0_bd ℓ (z := vp (mq (W + 3)) (-mq (T + 2)) (mq (T + 2)) t) (x := mq (W + 3)) (R.le_refl _)
        (kfar (W + 1) (z := vp (mq (W + 3)) (-mq (T + 2)) (mq (T + 2)) t) (px := 0)
          (Or.inl (farLo (q_far2 (W + 1)) (R.le_refl _))))⟩
  have X := R.ofQ_le (wB_x c hc hc2 W)
  have Y := R.ofQ_le (wA_y T)
  have eH0 := eH1_nonneg ℓ c T
  have eV0 := eV1_nonneg ℓ (mq (W + 3)) W
  have sb2 := R.le_trans sb (R.add_le_add (R.add_le_add
    (R.add_le_add (R.mul_le_mul_left' eH0 X) (R.mul_le_mul_left' eH0 X))
    (R.add_le_add (R.mul_le_mul_left' eV0 Y) (R.mul_le_mul_left' eV0 Y)))
    (R.add_le_add (R.mul_le_mul_left' eH0 X) (R.mul_le_mul_left' eH0 X)))
  have eV := intI_congr (vp_uci h0 (Q.le_refl _) (Q.le_of_lt (rB c hc2 T W).hx) (pM T W)) hg hM.y1 hM.y2
    ha hb (fun _ => eqv_refl _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm eV) (eqv_symm (eqv_trans (add_respects c0 (eqv_refl _))
    (zero_add' _))))) sb2

end Cx

end TDLean.Constructive
