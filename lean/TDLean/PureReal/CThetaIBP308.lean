/-
  TDLean.PureReal.CThetaIBP308 -- **H319: the `Γ`-factor's critical-line side by parts: `∫(t − b) Re(G'/G) = [(t − b)Θ] − ∫Θ`, with no axioms at all** (the parts of `TDLean.Constructive.CxThetaIBP` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave419.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamSideH308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- The step size for `L` to move by at most `1/(k+1)`. -/
abbrev LWK (j S e' S' k : Nat) : Nat := (lgK (2 * j + 1) S + lgK e' S' + 4) * (2 * k + 1 + 1) + SxW j S (2 * k + 1)

/-- **`L` moves by at most `1/(k+1)` over steps of size `1/(LWK + 1)`.** -/
theorem cti_re1 (v0 : Q) (j S e' S' : Nat) :
    Q.Eqv ((((qn (lgK (2 * j + 1) S)) * (v0)) + ((qn (lgK e' S')) * ((qn 1) * (v0)))) + ((v0) * (qn 4))) ((qn (lgK (2 * j + 1) S + lgK e' S' + 4)) * (v0)) := by pring

theorem Lxi_closeK {j S e' S' : Nat} {u w w' : C} (hU : R.Le (n1 u) (R.ofQ (qn 1))) (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j + 1) S w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) (k : Nat)
    (h : R.Le (n1 (w + -w')) (R.ofQ (invSucc (LWK j S e' S' k)))) :
    R.Le (n1 (Lxi u w h1 h2 hZ + -Lxi u w' h1' h2' hZ')) (R.ofQ (invSucc k)) := by
  have ha := lg_lip h1' h1
  have hb : R.Le (n1 (lgD e' S' _ h2 + -lgD e' S' _ h2')) (R.ofQ (qn (lgK e' S')) * (R.ofQ (qn 1) * n1 (w + -w'))) :=
    R.le_trans (lg_lip h2' h2) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv_of_le
      (n1_respects (eqv_trans (usub_alg _ _ _) (mul_respects (eqv_refl _) (sc_shift_alg _ _ _))))
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r hU (n1_nonneg _)))))
  have hc : R.Le (n1 (-(w * ofR R.lpi) + -(-(w' * ofR R.lpi)))) (n1 (w + -w') * R.ofQ (qn 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_respects (negmul_sub_alg _ _ _)) (n1_neg _))
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) norm_lpi_le))
  have hd := Sx_close h1.1 h1'.1 hZ hZ' h1.2 h1'.2 (2 * k + 1) (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have hlin : R.Le (R.ofQ (qn (lgK (2 * j + 1) S)) * n1 (w + -w') +
      R.ofQ (qn (lgK e' S')) * (R.ofQ (qn 1) * n1 (w + -w')) + n1 (w + -w') * R.ofQ (qn 4))
      (R.ofQ (invSucc (2 * k + 1))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (w + -w')]
      (e1 := .add (.add (.mul (.const (qn (lgK (2 * j + 1) S))) (.var 0))
        (.mul (.const (qn (lgK e' S'))) (.mul (.const (qn 1)) (.var 0)))) (.mul (.var 0) (.const (qn 4))))
      (e2 := .mul (.const (qn (lgK (2 * j + 1) S + lgK e' S' + 4))) (.var 0)) fun v => cti_re1 (v 0) j S e' S')) ?_
    exact small_mul (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  refine R.le_of_eqv_of_le (n1_respects (l4_alg _ _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _)
      (R.add_le_add ha hb)) hc) hlin)) hd) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))))))

/-! ## The left edge at real heights -/

theorem rot_mi_im (z : C) : R.Eqv (-I * (z + -hf)).re z.im :=
  R.eqv_trans (RE.eqvQ [(z + -hf).re, (z + -hf).im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
    (e2 := .var 1) (by decide +kernel))
    (RE.eqvQ [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel))

theorem im_le_norm_half (z : C) : R.Le z.im (n1 (z + -hf)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) (by decide +kernel)))
    (R.le_trans (R.le_abs_self' _) (abs_im_le (z + -hf)))

theorem im_le_norm (z : C) : R.Le z.im (n1 z) := R.le_trans (R.le_abs_self' _) (abs_im_le z)

section
variable {r : Rct} {M : Nat} (hM : r.Bd M)

include hM in
theorem vp_FDlR {k : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1) (t : R) :
    FD (2 * 2 + 1) (M + M) k (vp r.x1 r.y1 r.y2 t) := by
  refine ⟨pt_re_ge (vp_re_eqv r.x1 r.y1 r.y2 t) h6, ?_,
    R.le_trans (R.ofQ_le hk) (R.le_trans (R.clampQ_lo r.y1 r.y2 t) (im_le_norm_half (vp r.x1 r.y1 r.y2 t)))⟩
  have := in_ballR hM (vp_in r (Q.le_refl r.x1) (Q.le_of_lt' r.hx) t)
  rwa [Nat.two_mul] at this

theorem vp_ZlR (hZ : Q.Le (qn Z0) r.y1) (t : R) : R.Le (R.ofQ (qn Z0)) (n1 (vp r.x1 r.y1 r.y2 t)) :=
  R.le_trans (R.ofQ_le hZ) (R.le_trans (R.clampQ_lo r.y1 r.y2 t) (im_le_norm (vp r.x1 r.y1 r.y2 t)))

include hM in
theorem vp_LDmiR {e : Nat} (he : Q.Le (invSucc e) r.y1) (t : R) :
    LD e (M + M + 1) (-I * (vp r.x1 r.y1 r.y2 t + -hf)) := by
  refine ⟨R.le_trans (R.ofQ_le he) (R.le_trans (R.clampQ_lo r.y1 r.y2 t) (R.le_of_eqv (R.eqv_symm (rot_mi_im (vp r.x1 r.y1 r.y2 t))))), ?_⟩
  have := in_ballR hM (vp_in r (Q.le_refl r.x1) (Q.le_of_lt' r.hx) t)
  rw [Nat.two_mul] at this
  exact rot_norm norm_mcI_le1 this

variable {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1)
  (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (qn Z0) r.y1)

/-- **`Θ(t) = Im L(x₁ + it)`**, the continuous argument of `G` along the left edge. -/
abbrev lftTheta (t : R) : R :=
  (Lxi (-I) (vp r.x1 r.y1 r.y2 t) ⟨(vp_FDlR hM h6 hk t).1, (vp_FDlR hM h6 hk t).2.1⟩ (vp_LDmiR hM he t)
    (vp_ZlR hZ t)).im

theorem lftTheta_resp {t t' : R} (h : R.Eqv t t') : R.Eqv (lftTheta hM h6 hk he hZ t) (lftTheta hM h6 hk he hZ t') :=
  (Lxi_respects (vp_resp _ _ _ h) _ _ _ _ _ _).2

/-- **`Θ` is uniformly continuous.** -/
theorem lftTheta_uc (N : Nat) : R.UCOn (lftTheta hM h6 hk he hZ) N (LWK 2 (M + M) e (M + M + 1)) := by
  intro K t s _ _ hts
  have hd : R.Le (n1 (vp r.x1 r.y1 r.y2 t + -vp r.x1 r.y1 r.y2 s)) (R.ofQ (invSucc (LWK 2 (M + M) e (M + M + 1) K))) :=
    R.le_trans (n1_vp_sub _ _ _ _ _) hts
  exact R.le_trans (im_sub_le_norm _ _) (Lxi_closeK norm_mcI_le1 _ _ _ _ _ _ K hd)

end

/-! ## The integration by parts -/

/-- **`Re(G'/G)(x₁ + it)`** (kernel index `E + 1`). -/
abbrev lftH {j S : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w) (r : Rct) (E : Nat) (t : R) : R :=
  (wF (GmT hC) (GmTD hC) (E + 1) (vp r.x1 r.y1 r.y2 t)).re

section
variable {j S : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD j S w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w)
  {M : Nat} (hM : r.Bd M) {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1)
  (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (qn Z0) r.y1) (E : Nat)

include hsub in
theorem lftH_uc : R.UCOn (lftH hC r E) M (((gfHolo hC hsub).ucs (E + 1)).1) :=
  reUCI (vp_uci0 ((gfHolo hC hsub).ucs (E + 1)).2 (Q.le_refl _) (Q.le_of_lt' r.hx) M)

theorem lftH_bd (t : R) :
    R.Le (R.abs (lftH hC r E t)) (R.ofQ (qn ((gfHolo hC hsub).B' * (2 * (gfHolo hC hsub).B * ((E + 1) * (E + 1)))))) :=
  R.le_trans (abs_re_le _) (wF_bd_r (gfHolo hC hsub) (E + 1) (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t))

theorem lftH_resp {t t' : R} (h : R.Eqv t t') : R.Eqv (lftH hC r E t) (lftH hC r E t') :=
  (mul_respects (GmTD_resp hC (vp_resp _ _ _ h)) (kern_respects 0 0 _ (GmT_resp hC (vp_resp _ _ _ h)))).1

include hsub in
/-- **On every sub-rectangle, `∫ₛᵗ Re(G'/G)(x₁ + iτ) dτ = Θ(t) − Θ(s)`.** -/
theorem lft_int_sub (hM1 : 1 ≤ M) {c : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E)
    (hlowG : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (n1 (GmT hC w)))
    {s t : Q} (hs : Q.Le (Q.abs s) (qn M)) (ht : Q.Le (Q.abs t) (qn M)) (h1 : Q.Le r.y1 s) (hst : Q.Lt s t)
    (h2 : Q.Le t r.y2) :
    R.Eqv (R.integral (lftH_uc hC hsub (M := M) E) hs ht)
      (lftTheta hM h6 hk he hZ (R.ofQ t) + -lftTheta hM h6 hk he hZ (R.ofQ s)) := by
  have hx1 := Q.le_of_lt' r.hx
  have hM' : (subR r s t hst).Bd M := ⟨hM.x1, hM.x2, hs, ht⟩
  have hsub' : ∀ z, (subR r s t hst).In z → ∀ w, DB z m w → rC.In w := fun z hz => hsub z (subR_in h1 h2 hz)
  have key := (gf_lft hC hsub' hM' hM1 hE
    (fun τ => hlowG _ (subR_in h1 h2 (vp_in (subR r s t hst) (Q.le_refl _) hx1 τ)))
    h6 (Q.le_trans hk h1) (Q.le_trans he h1) (Q.le_trans hZ h1)).2
  have uG := vp_uci ((gfHolo hC hsub').ucs (E + 1)).2 (r := subR r s t hst) (Q.le_refl _) hx1 M
  have vq : ∀ q, Q.Le s q → Q.Le q t → Eqv (vp r.x1 s t (R.ofQ q)) (vp r.x1 r.y1 r.y2 (R.ofQ q)) := fun q hq1 hq2 =>
    ⟨R.eqv_refl _, R.eqv_trans (clamp_self hq1 hq2) (R.eqv_symm (clamp_self (Q.le_trans h1 hq1) (Q.le_trans hq2 h2)))⟩
  have eI : R.Eqv (R.integral (lftH_uc hC hsub (M := M) E) hs ht) (R.integral (imUCI uG) hs ht) :=
    R.integral_unique (R.integral_spec (lftH_uc hC hsub (M := M) E) hs ht)
      (R.IsIntegralOn_congr_on (f := fun x => (wF (GmT hC) (GmTD hC) (E + 1) (vp r.x1 s t x) * I).im)
        (g := lftH hC r E) (Q.le_of_lt' hst)
        (fun q hq1 hq2 => R.eqv_trans (im_mul_cI _) (mul_respects (GmTD_resp hC (vq q hq1 hq2))
          (kern_respects 0 0 _ (GmT_resp hC (vq q hq1 hq2)))).1) (R.integral_spec (imUCI uG) hs ht))
  refine R.eqv_trans eI (R.eqv_trans (R.eqv_symm (intI_im uG hs ht)) ?_)
  have key' : R.Eqv (intI _ uG hs ht).im _ := key
  refine R.eqv_trans key' (R.eqv_trans (im_add_neg _ _) ?_)
  have vT : Eqv (vp (subR r s t hst).x1 (subR r s t hst).y1 (subR r s t hst).y2 (R.ofQ (subR r s t hst).y2))
      (vp r.x1 r.y1 r.y2 (R.ofQ t)) := vq t (Q.le_of_lt' hst) (Q.le_refl t)
  have vS : Eqv (vp (subR r s t hst).x1 (subR r s t hst).y1 (subR r s t hst).y2 (R.ofQ (subR r s t hst).y1))
      (vp r.x1 r.y1 r.y2 (R.ofQ s)) := vq s (Q.le_refl s) (Q.le_of_lt' hst)
  have et := (Lxi_respects (u := -I) vT
    ⟨(vp_FDl hM' h6 (Q.le_trans hk h1) (Q.le_of_lt' (subR r s t hst).hy) (Q.le_refl _)).1,
      (vp_FDl hM' h6 (Q.le_trans hk h1) (Q.le_of_lt' (subR r s t hst).hy) (Q.le_refl _)).2.1⟩
    ⟨(vp_FDlR hM h6 hk (R.ofQ t)).1, (vp_FDlR hM h6 hk (R.ofQ t)).2.1⟩
    (vp_LDmi hM' (Q.le_trans he h1) (Q.le_of_lt' (subR r s t hst).hy) (Q.le_refl _)) (vp_LDmiR hM he (R.ofQ t))
    (vp_Zl (Q.le_trans hZ h1) (Q.le_of_lt' (subR r s t hst).hy) (Q.le_refl _)) (vp_ZlR hZ (R.ofQ t))).2
  have es := (Lxi_respects (u := -I) vS
    ⟨(vp_FDl hM' h6 (Q.le_trans hk h1) (Q.le_refl _) (Q.le_of_lt' (subR r s t hst).hy)).1,
      (vp_FDl hM' h6 (Q.le_trans hk h1) (Q.le_refl _) (Q.le_of_lt' (subR r s t hst).hy)).2.1⟩
    ⟨(vp_FDlR hM h6 hk (R.ofQ s)).1, (vp_FDlR hM h6 hk (R.ofQ s)).2.1⟩
    (vp_LDmi hM' (Q.le_trans he h1) (Q.le_refl _) (Q.le_of_lt' (subR r s t hst).hy)) (vp_LDmiR hM he (R.ofQ s))
    (vp_Zl (Q.le_trans hZ h1) (Q.le_refl _) (Q.le_of_lt' (subR r s t hst).hy)) (vp_ZlR hZ (R.ofQ s))).2
  exact R.add_respects et (R.neg_respects es)

include hsub in
/-- **`∫_{y₁}^{y₂} (t − b) Re(G'/G)(x₁ + it) dt = (y₂ − b)Θ(y₂) − (y₁ − b)Θ(y₁) − ∫ Θ`.** -/
theorem lft_ibp (hM1 : 1 ≤ M) {c : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E)
    (hlowG : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (n1 (GmT hC w)))
    {b : Q} {Bb : Nat} (hb0 : Q.Le (Q.abs b) (qn Bb))
    {ωW : Nat → Nat} (hW : R.UCOn (fun x => (x + -R.ofQ b) * lftH hC r E x) M ωW) :
    R.Eqv (R.integral hW hM.y1 hM.y2)
      (((R.ofQ r.y2 + -R.ofQ b) * lftTheta hM h6 hk he hZ (R.ofQ r.y2) +
        -((R.ofQ r.y1 + -R.ofQ b) * lftTheta hM h6 hk he hZ (R.ofQ r.y1))) +
        -R.integral (lftTheta_uc hM h6 hk he hZ M) hM.y1 hM.y2) := by
  have hD := R.hasDerivIQ_of_int_lt (lftH_uc hC hsub (M := M) E) hM.y1 hM.y2 (R.ofQ_le (Q.ofNat_nonneg _))
    (fun y _ => lftH_bd hC hsub E y) (fun _ _ e => lftH_resp hC E e) (fun _ _ e => lftTheta_resp hM h6 hk he hZ e)
    (fun s t hs ht h1 hst h2 => lft_int_sub hC hsub hM h6 hk he hZ E hM1 hE hlowG hs ht h1 hst h2)
  exact R.integral_lin_ibp (lftTheta_uc hM h6 hk he hZ M) hW (Q.le_of_lt' r.hy) hM.y1 hM.y2 hD
    (fun _ _ e => lftTheta_resp hM h6 hk he hZ e)
    (fun t h1 h2 => lin_bdQ hb0 (R.abs_ofQ_le (abs_between h1 h2 hM.y1 hM.y2)))
    (fun t _ _ => lftH_bd hC hsub E (R.ofQ t))

end

end C

end TDLean.PureReal
