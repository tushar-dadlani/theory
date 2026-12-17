/-
  TDLean.Constructive.CxStripH -- **the difference `H(w) = π^{−w}Γ(w)ζ_C(2w) − Λ(w)` is
  holomorphic** on `FD j S k`: `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, `‖w − 1/2‖ ≥ 1/(k+1)`; it respects
  equality, and it vanishes on `Re w ≥ 1/2 + 1/(j'+1)` (`Cx.LamC_eq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIdentity2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sh_dbl_alg (w : Cx) : Eqv ((w + w) + -ofR (R.ofQ 1)) ((w + -hf) + (w + -hf)) :=
  ⟨RE.eqv [w.re, w.im]
      (e1 := (.add (.add (.var 0) (.var 0)) (.neg (.const 1))))
      (e2 := (.add (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.var 0) (.neg (.const (invSucc 1)))))) fun v => by qrh,
    RE.eqv [w.re, w.im]
      (e1 := (.add (.add (.var 1) (.var 1)) (.neg (.const 0))))
      (e2 := (.add (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) fun v => by qrh⟩

theorem sh_halfx_alg (x : Cx) : Eqv x (hf * (x + x)) :=
  ⟨RE.eqv [x.re, x.im]
      (e1 := (.var 0))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (.neg (.mul (.const 0) (.add (.var 1) (.var 1)))))) fun v => by qrh,
    RE.eqv [x.re, x.im]
      (e1 := (.var 1))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.var 1))) (.mul (.const 0) (.add (.var 0) (.var 0))))) fun v => by qrh⟩

theorem sh_zh_alg (z h : Cx) : Eqv ((z + h) + (z + h)) ((z + z) + (h + h)) :=
  ⟨RE.eqv [z.re, z.im, h.re, h.im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))))
      (e2 := (.add (.add (.var 0) (.var 0)) (.add (.var 2) (.var 2)))) fun v => by qringc,
    RE.eqv [z.re, z.im, h.re, h.im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))
      (e2 := (.add (.add (.var 1) (.var 1)) (.add (.var 3) (.var 3)))) fun v => by qringc⟩

theorem sh_g2_alg (G h : Cx) : Eqv ((G * ofR (R.ofQ 2)) * h) (G * (h + h)) :=
  ⟨RE.eqv [G.re, G.im, h.re, h.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.const 2)) (.neg (.mul (.var 1) (.const 0)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 2))) (.var 3)))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.var 2))) (.neg (.mul (.var 1) (.add (.var 3) (.var 3)))))) fun v => by qr2,
    RE.eqv [G.re, G.im, h.re, h.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.const 2)) (.neg (.mul (.var 1) (.const 0)))) (.var 3)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 2))) (.var 2))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.var 3))) (.mul (.var 1) (.add (.var 2) (.var 2))))) fun v => by qr2⟩

/-- **The domain** `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, `‖w − 1/2‖ ≥ 1/(k+1)`. -/
abbrev FD (j S k : Nat) (w : Cx) : Prop :=
  ZStrip j w ∧ R.Le (norm w) (R.ofQ (mq S)) ∧ R.Le (R.ofQ (invSucc k)) (norm (w + -hf))

theorem FD_respects {j S k : Nat} {a b : Cx} (h : Eqv a b) (ha : FD j S k a) : FD j S k b :=
  ⟨R.le_trans ha.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.2.1,
    R.le_trans ha.2.2 (R.le_of_eqv (norm_respects (add_respects h (eqv_refl _))))⟩

theorem norm_le_double (x : Cx) : R.Le (norm x) (norm (x + x)) :=
  R.le_of_eqv_of_le (norm_respects (sh_halfx_alg x)) (R.le_trans (norm_mul_le_of (c := 1)
    (R.le_trans norm_hf_le (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 1)) (e2 := .const 1)
      fun v => by qr2)))) (R.le_of_eqv (RE.eqv [norm (x + x)] (e1 := .mul (.const 1) (.var 0))
        (e2 := .var 0) fun v => by qringc)))

theorem FD_cdom {j S k : Nat} {w : Cx} (hw : FD j S k w) : CDom j (S + S) k (w + w) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hw.1
  refine ⟨⟨?_, bd_add hw.2.1 hw.2.1⟩, ?_⟩
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
      (e2 := .add (.const (invSucc j)) (.const 0)) fun v => by qr2)) (R.add_le_add hw.1 h0)
  · exact R.le_trans hw.2.2 (R.le_trans (norm_le_double _) (R.le_of_eqv (norm_respects
      (eqv_symm (sh_dbl_alg w)))))

theorem FD_gd {j S k : Nat} {w : Cx} (hw : FD j S k w) : GD j S w := ⟨hw.1, hw.2.1⟩

theorem FD_apart0 {j S k : Nat} {w : Cx} (hw : FD j S k w) : R.Le (R.ofQ (invSucc j)) (norm w) :=
  R.le_trans hw.1 (R.le_trans (R.le_abs_self' _) (abs_re_le w))

/-- **Composition with `w ↦ 2w`.** -/
theorem dblD {D E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b)
    (hDE : ∀ w, D w → E (w + w)) {F G : (z : Cx) → E z → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD E F G ω) (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) :
    HasDerivOnD D (fun w hw => F (w + w) (hDE w hw)) (fun w hw => G (w + w) (hDE w hw) * ofR (R.ofQ 2))
      (fun k => 2 * ω (2 * k + 1) + 1) := by
  intro k z h hz hzh hh
  have hE' : E ((z + z) + (h + h)) := hEe (sh_zh_alg z h) (hDE _ hzh)
  have hn := norm_nonneg h
  have h2 : R.Le (norm (h + h)) (R.ofQ (invSucc (ω (2 * k + 1)))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hh hh) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (Q.le_of_eqv (by
        unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring))))))
  have d := hF (2 * k + 1) (z + z) (h + h) (hDE z hz) hE' h2
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe _ _ _ _ (sh_zh_alg z h))
    (eqv_refl _)) (neg_respects (sh_g2_alg _ _)))) (R.le_trans d (R.le_trans (R.mul_le_mul_ofQ
      (invSucc_nonneg _) (R.le_trans (norm_add_le _ _) (R.le_refl _))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h] (e1 := .mul (.const (invSucc (2 * k + 1))) (.add (.var 0) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-! ## The pieces -/

theorem gu_resp_s {s s' : Cx} (e : Eqv s s') (u : R) : Eqv (gu s u) (gu s' u) :=
  exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

/-- **`Γ` respects equality** (any witnesses). -/
theorem Gam_resp {j j' S S' : Nat} {s s' : Cx} (e : Eqv s s') (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs' : ZStrip j' s') (hS' : R.Le (norm s') (R.ofQ (mq S'))) :
    Eqv (Gam j S s hs hS) (Gam j' S' s' hs' hS') :=
  add_respects (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gu_resp_s e _)
    (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gu_resp_s e _)

theorem sh_ex_alg (w a : Cx) : Eqv (-((w + ofR (R.ofQ 0)) * a)) (-(w * a)) :=
  neg_respects (mul_respects (eqv_symm (cz_eqv w)) (eqv_refl _))

/-- `π^{−w} = e^{−w log π}` is holomorphic on `FD`. -/
theorem Ex_holo (j S k : Nat) : HoloOn (FD j S k) (fun w _ => exp (-(w * ofR R.lpi))) := by
  have hKE : ∀ z (hz : FD j S k z), R.Le (norm (-((z + ofR (R.ofQ 0)) * ofR R.lpi)))
      (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)))) := fun z hz =>
    bd_neg (bd_mul (bd_add hz.2.1 (norm_le_cxM _)) (norm_le_cxM _))
  have h := compD (D := FD j S k) (E := fun z => R.Le (norm z) (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) *
      cxM (ofR R.lpi)))))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
    (fun e => exp_respects e) (affcD (ofR (R.ofQ 0)) (ofR R.lpi)) hKE
    (B := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) + cxM (-(ofR (R.ofQ 1) * ofR R.lpi)))
    (fun z hz => R.le_mq_up (norm_exp_ball (hKE z hz)) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq_up (norm_le_cxM _) (Nat.le_add_left _ _))
  exact holo_congr (HoloOn.of h (fun z hz => norm_exp_ball (hKE z hz))
    (fun z hz => bd_mul (norm_exp_ball (hKE z hz)) (norm_le_cxM _)))
    fun z _ => exp_respects (sh_ex_alg z _)

theorem Gm_holo (j S k : Nat) : HoloOn (FD j S k) (fun w hw => Gam j S w (FD_gd hw).1 (FD_gd hw).2) := by
  have h := holo_mono (fun w (hw : FD j S k w) => FD_gd hw) (Gam_holo j S)
  exact h

theorem norm_two_le : R.Le (norm (ofR (R.ofQ 2))) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 2)) (e2 := .const (mq 2))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))

/-- `ζ_C(2w)` is holomorphic on `FD`. -/
theorem Zt_holo (j S k : Nat) : HoloOn (FD j S k) (fun w hw => zetaC j (S + S) (w + w)
    (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩) := by
  have d := dblD (D := FD j S k) (E := CDom j (S + S) k) (fun h ha => CDom_respects h ha)
    (fun w hw => FD_cdom hw) (zetaC_hasDeriv j (S + S) k) (fun a b ha hb e => zetaC_resp ha hb e)
  exact HoloOn.of d (fun w hw => zetaC_norm_le (FD_cdom hw))
    (fun w hw => bd_mul (zetaCD_norm_le (FD_cdom hw)) norm_two_le)

theorem L0_holo (j S k : Nat) : HoloOn (FD j S k) (fun w hw => Lam0 w hw.2.1) :=
  holo_mono (fun w hw => hw.2.1) (Lam0_holo S)

theorem Pl_holo (j S k : Nat) : HoloOn (FD j S k)
    (fun w hw => Pol w ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩) := by
  have h1 := holo_inv (holo_add (holo_id (D := FD j S k) (fun z hz => hz.2.1))
    (holo_const (-hf) (bd_neg norm_hf_le))) (K := k) (fun z hz => hz.2.2)
  have h2 := holo_inv (holo_id (D := FD j S k) (fun z hz => hz.2.1)) (K := j) (fun z hz => FD_apart0 hz)
  exact holo_mul (holo_const hf norm_hf_le) (holo_add h1 (holo_neg h2))

/-- **`H(w) = π^{−w}Γ(w)ζ_C(2w) − Λ(w)`** on `FD`. -/
def Hd (j S k : Nat) (w : Cx) (hw : FD j S k w) : Cx :=
  (exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
      zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩ +
    -(LamC w hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩)

theorem Hd_holo (j S k : Nat) : HoloOn (FD j S k) (Hd j S k) :=
  holo_add (holo_mul (holo_mul (Ex_holo j S k) (Gm_holo j S k)) (Zt_holo j S k))
    (holo_neg (holo_add (L0_holo j S k) (Pl_holo j S k)))

theorem Hd_resp (j S k : Nat) : ∀ a b (ha : FD j S k a) (hb : FD j S k b), Eqv a b →
    Eqv (Hd j S k a ha) (Hd j S k b hb) := fun a b ha hb e =>
  add_respects (mul_respects (mul_respects (exp_respects (neg_respects (mul_respects e (eqv_refl _))))
    (Gam_resp e _ _ _ _)) (zetaC_resp (FD_cdom ha) (FD_cdom hb) (add_respects e e)))
    (neg_respects (add_respects (eqv_trans (Lam0_eq _) (eqv_trans (add_respects (Iw_respects e)
      (Iw_respects (add_respects (eqv_refl _) (neg_respects e)))) (eqv_symm (Lam0_eq _))))
      (mul_respects (eqv_refl _) (add_respects (inv_resp (add_respects e (eqv_refl _)) _ _)
        (neg_respects (inv_resp e _ _))))))

theorem sub_zero_of {A L : Cx} (h : Eqv A L) : Eqv (A + -L) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects h (eqv_refl _)) ⟨RE.eqv [L.re] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) fun v => by qringc,
    RE.eqv [L.im] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc⟩

/-- **`H = 0` on the Mellin half-plane** `Re w ≥ 1/2 + 1/(j'+1)`. -/
theorem Hd_zero {j S k j' : Nat} {w : Cx} (hw : FD j S k w)
    (hσ : R.Le (R.ofQ (sigP j' + invSucc (2 * j' + 1))) w.re) : Eqv (Hd j S k w hw) (ofR (R.ofQ 0)) := by
  have e := LamC_eq hσ hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩
  have ez := zeta_eqv_zetaC (zhalf_of hσ) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩
  have eg := Gam_resp (eqv_refl w) (FD_gd hw).1 (FD_gd hw).2 (zstrip_of hσ) hw.2.1
  have hA := eqv_trans (mul_respects (mul_respects (eqv_refl (exp (-(w * ofR R.lpi)))) eg)
    (eqv_symm ez)) e
  exact sub_zero_of hA

end Cx

end TDLean.Constructive
