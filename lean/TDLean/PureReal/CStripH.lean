/-
  TDLean.PureReal.CStripH -- **H90: the difference `H(w) = π^{−w}Γ(w)ζ_C(2w) − Λ(w)` is holomorphic, with no axioms at
  all** (the parts of `TDLean.Constructive.CxStripH` the RH chain uses): on `C.FD j S k` (`Re w ≥ 1/(j+1)`,
  `n1 w ≤ S`, `n1 (w − 1/2) ≥ 1/(k+1)`) the function `C.Hd` is holomorphic (`C.Hd_holo`, via composition with `w ↦ 2w`,
  `C.dblD`), respects equality (`C.Hd_resp`), and vanishes on `Re w ≥ 1/2 + 1/(j'+1)` (`C.Hd_zero`, from `C.LamC_eq`).

  Guards: `TDLean/Audit/PureRealWave130.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CIdentity2

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def sh_dbl_algL : CE := (.add (.add (.var 0) (.var 0)) (.neg (.ofQ 1)))
def sh_dbl_algR : CE := (.add (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.add (.var 0) (.neg (.ofQ (invSucc 1)))))

theorem sh_dbl_alg (w : C) : Eqv ((w + w) + (-(ofR (R.ofQ 1)))) ((w + (-(ofR (R.ofQ (invSucc 1))))) + (w + (-(ofR (R.ofQ (invSucc 1)))))) := by
  have e : Eqv (sh_dbl_algL.toC [w]) (sh_dbl_algR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sh_halfx_algL : CE := (.var 0)
def sh_halfx_algR : CE := (.mul (.ofQ (invSucc 1)) (.add (.var 0) (.var 0)))

theorem sh_halfx_alg (x : C) : Eqv x ((ofR (R.ofQ (invSucc 1))) * (x + x)) := by
  have e : Eqv (sh_halfx_algL.toC [x]) (sh_halfx_algR.toC [x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sh_zh_algL : CE := (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
def sh_zh_algR : CE := (.add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1)))

theorem sh_zh_alg (z h : C) : Eqv ((z + h) + (z + h)) ((z + z) + (h + h)) := by
  have e : Eqv (sh_zh_algL.toC [z, h]) (sh_zh_algR.toC [z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sh_g2_algL : CE := (.mul (.mul (.var 0) (.ofQ 2)) (.var 1))
def sh_g2_algR : CE := (.mul (.var 0) (.add (.var 1) (.var 1)))

theorem sh_g2_alg (G h : C) : Eqv ((G * (ofR (R.ofQ 2))) * h) (G * (h + h)) := by
  have e : Eqv (sh_g2_algL.toC [G, h]) (sh_g2_algR.toC [G, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def subself_bL : CE := (.add (.var 0) (.neg (.var 0)))
def subself_bR : CE := (.ofQ 0)

theorem subself_b (L : C) : Eqv (L + (-L)) (ofR (R.ofQ 0)) := by
  have e : Eqv (subself_bL.toC [L]) (subself_bR.toC [L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **The domain** `Re w ≥ 1/(j+1)`, `n1 w ≤ S`, `n1 (w − 1/2) ≥ 1/(k+1)`. -/
abbrev FD (j S k : Nat) (w : C) : Prop :=
  ZStrip j w ∧ R.Le (n1 w) (R.ofQ (qn S)) ∧ R.Le (R.ofQ (invSucc k)) (n1 (w + -hf))

theorem FD_respects {j S k : Nat} {a b : C} (h : Eqv a b) (ha : FD j S k a) : FD j S k b :=
  ⟨R.le_trans ha.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (n1_respects (eqv_symm h)) ha.2.1,
    R.le_trans ha.2.2 (R.le_of_eqv (n1_respects (add_respects h (eqv_refl _))))⟩

theorem norm_le_double (x : C) : R.Le (n1 x) (n1 (x + x)) :=
  R.le_of_eqv_of_le (n1_respects (sh_halfx_alg x)) (R.le_trans (n1_mul_le_ofQ (c := 1)
    (R.le_trans norm_hf_le (R.le_of_eqv (R.ofQ_eqv (by decide : Q.Eqv (qn 1) 1)))))
    (R.le_of_eqv (one_mul_fe4 _)))

theorem FD_cdom {j S k : Nat} {w : C} (hw : FD j S k w) : CDom j (S + S) k (w + w) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg j)) hw.1
  refine ⟨⟨?_, bd_add hw.2.1 hw.2.1⟩, ?_⟩
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm (qadd0 _))) (R.add_le_add hw.1 h0)
  · exact R.le_trans hw.2.2 (R.le_trans (norm_le_double _) (R.le_of_eqv (n1_respects
      (eqv_symm (sh_dbl_alg w)))))

theorem FD_gd {j S k : Nat} {w : C} (hw : FD j S k w) : GD j S w := ⟨hw.1, hw.2.1⟩

theorem FD_apart0 {j S k : Nat} {w : C} (hw : FD j S k w) : R.Le (R.ofQ (invSucc j)) (n1 w) :=
  R.le_trans hw.1 (R.le_trans (R.le_abs_self' _) (abs_re_le w))

theorem dbl_c (k : Nat) (x : R) : R.Eqv (R.ofQ (invSucc (2 * k + 1)) * (x + x)) (R.ofQ (invSucc k) * x) :=
  RE.eqv [x] (e1 := .mul (.const (invSucc (2 * k + 1))) (.add (.var 0) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      show Q.Eqv (invSucc (2 * k + 1) * (v 0 + v 0)) (invSucc k * v 0)
      generalize v 0 = y; pring

/-- **Composition with `w ↦ 2w`.** -/
theorem dblD {D E : C → Prop} (hEe : ∀ {a b : C}, Eqv a b → E a → E b)
    (hDE : ∀ w, D w → E (w + w)) {F G : (z : C) → E z → C} {ω : Nat → Nat}
    (hF : HasDerivOnD E F G ω) (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) :
    HasDerivOnD D (fun w hw => F (w + w) (hDE w hw)) (fun w hw => G (w + w) (hDE w hw) * ofR (R.ofQ 2))
      (fun k => 2 * ω (2 * k + 1) + 1) := by
  intro k z h hz hzh hh
  have hE' : E ((z + z) + (h + h)) := hEe (sh_zh_alg z h) (hDE _ hzh)
  have h2 : R.Le (n1 (h + h)) (R.ofQ (invSucc (ω (2 * k + 1)))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hh hh) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (Q.le_of_eqv (Q.invSucc_double _)))))
  have d := hF (2 * k + 1) (z + z) (h + h) (hDE z hz) hE' h2
  exact R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hFe _ _ _ _ (sh_zh_alg z h))
    (eqv_refl _)) (neg_respects (sh_g2_alg _ _)))) (R.le_trans d (R.le_trans (R.mul_le_mul_ofQ
      (Q.invSucc_nonneg _) (n1_add_le _ _)) (R.le_of_eqv (dbl_c _ _))))

/-! ## The pieces -/

theorem gu_resp_s {s s' : C} (e : Eqv s s') (u : R) : Eqv (gu s u) (gu s' u) :=
  cexp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

/-- **`Γ` respects equality** (any witnesses). -/
theorem Gam_resp {j j' S S' : Nat} {s s' : C} (e : Eqv s s') (hs : ZStrip j s)
    (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs' : ZStrip j' s') (hS' : R.Le (n1 s') (R.ofQ (qn S'))) :
    Eqv (Gam j S s hs hS) (Gam j' S' s' hs' hS') :=
  add_respects (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gu_resp_s e _)
    (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gu_resp_s e _)

theorem sh_ex_alg (w a : C) : Eqv (-((w + ofR (R.ofQ 0)) * a)) (-(w * a)) :=
  neg_respects (mul_respects (eqv_symm (cz_eqv w)) (eqv_refl _))

/-- `π^{−w} = e^{−w log π}` is holomorphic on `FD`. -/
theorem Ex_holo (j S k : Nat) : HoloOn (FD j S k) (fun w _ => cexp (-(w * ofR R.lpi))) := by
  have hKE : ∀ z (_ : FD j S k z), R.Le (n1 (-((z + ofR (R.ofQ 0)) * ofR R.lpi)))
      (R.ofQ (qn ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)))) := fun z hz =>
    bd_neg (bd_mul (bd_add hz.2.1 (n1_le_cxM _)) (n1_le_cxM _))
  have h := compD (D := FD j S k) (E := fun z => R.Le (n1 z) (R.ofQ (qn ((S + cxM (ofR (R.ofQ 0))) *
      cxM (ofR R.lpi)))))
    (fun e ha => R.le_of_eqv_of_le (n1_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
    (fun e => cexp_respects e) (affcD (ofR (R.ofQ 0)) (ofR R.lpi)) hKE
    (B := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) + cxM (-(ofR (R.ofQ 1) * ofR R.lpi)))
    (fun z hz => R.le_mq (norm_exp_ball (hKE z hz)) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq (n1_le_cxM _) (Nat.le_add_left _ _))
  exact holo_congr (HoloOn.of h (fun z hz => norm_exp_ball (hKE z hz))
    (fun z hz => bd_mul (norm_exp_ball (hKE z hz)) (n1_le_cxM _)))
    fun z _ => cexp_respects (sh_ex_alg z _)

theorem Gm_holo (j S k : Nat) : HoloOn (FD j S k) (fun w hw => Gam j S w (FD_gd hw).1 (FD_gd hw).2) := by
  have h := holo_mono (D := GD j S) (D' := FD j S k) (F := fun s hs => Gam j S s hs.1 hs.2)
    (fun w hw => FD_gd hw) (Gam_holo j S)
  exact h

theorem norm_two_le : R.Le (n1 (ofR (R.ofQ 2))) (R.ofQ (qn 2)) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg' (R.ofQ_le (by decide : Q.Le 0 2)))
    (R.ofQ_eqv (by decide : Q.Eqv 2 (qn 2)))))

/-- `ζ_C(2w)` is holomorphic on `FD`. -/
theorem Zt_holo (j S k : Nat) : HoloOn (FD j S k) (fun w hw => zetaC j (S + S) (w + w)
    (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩) := by
  have d := dblD (D := FD j S k) (E := CDom j (S + S) k) (fun h ha => CDom_respects h ha)
    (fun w hw => FD_cdom hw) (zetaC_hasDeriv j (S + S) k) (fun a b ha hb e => zetaC_resp ha hb e)
  exact HoloOn.of d (fun w hw => zetaC_n1_le (FD_cdom hw))
    (fun w hw => bd_mul (zetaCD_n1_le (FD_cdom hw)) norm_two_le)

theorem L0_holo (j S k : Nat) : HoloOn (FD j S k) (fun w hw => Lam0 w hw.2.1) :=
  holo_mono (fun w hw => hw.2.1) (Lam0_holo S)

theorem Pl_holo (j S k : Nat) : HoloOn (FD j S k)
    (fun w hw => Pol w ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩) := by
  have h1 := holo_inv (holo_add (holo_id (D := FD j S k) (fun z hz => hz.2.1))
    (holo_const (-hf) (bd_neg norm_hf_le))) (K := k) (fun z hz => hz.2.2)
  have h2 := holo_inv (holo_id (D := FD j S k) (fun z hz => hz.2.1)) (K := j) (fun z hz => FD_apart0 hz)
  exact holo_mul (holo_const hf norm_hf_le) (holo_add h1 (holo_neg h2))

/-- **`H(w) = π^{−w}Γ(w)ζ_C(2w) − Λ(w)`** on `FD`. -/
def Hd (j S k : Nat) (w : C) (hw : FD j S k w) : C :=
  (cexp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
      zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩ +
    -(LamC w hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩)

theorem Hd_holo (j S k : Nat) : HoloOn (FD j S k) (Hd j S k) :=
  holo_add (holo_mul (holo_mul (Ex_holo j S k) (Gm_holo j S k)) (Zt_holo j S k))
    (holo_neg (holo_add (L0_holo j S k) (Pl_holo j S k)))

theorem Hd_resp (j S k : Nat) : ∀ a b (ha : FD j S k a) (hb : FD j S k b), Eqv a b →
    Eqv (Hd j S k a ha) (Hd j S k b hb) := fun a b ha hb e =>
  add_respects (mul_respects (mul_respects (cexp_respects (neg_respects (mul_respects e (eqv_refl _))))
    (Gam_resp e _ _ _ _)) (zetaC_resp (FD_cdom ha) (FD_cdom hb) (add_respects e e)))
    (neg_respects (add_respects (eqv_trans (Lam0_eq _) (eqv_trans (add_respects (Iw_respects e)
      (Iw_respects (add_respects (eqv_refl _) (neg_respects e)))) (eqv_symm (Lam0_eq _))))
      (mul_respects (eqv_refl _) (add_respects (inv_resp (add_respects e (eqv_refl _)) _ _)
        (neg_respects (inv_resp e _ _))))))

theorem sub_zero_of {A L : C} (h : Eqv A L) : Eqv (A + -L) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects h (eqv_refl _)) (subself_b L)

/-- **`H = 0` on the Mellin half-plane** `Re w ≥ 1/2 + 1/(j'+1)`. -/
theorem Hd_zero {j S k j' : Nat} {w : C} (hw : FD j S k w)
    (hσ : R.Le (R.ofQ (sigP j' + invSucc (2 * j' + 1))) w.re) : Eqv (Hd j S k w hw) (ofR (R.ofQ 0)) := by
  have e := LamC_eq hσ hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩
  have ez := zeta_eqv_zetaC (zhalf_of hσ) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩
  have eg := Gam_resp (eqv_refl w) (FD_gd hw).1 (FD_gd hw).2 (zstrip_of hσ) hw.2.1
  have hA := eqv_trans (mul_respects (mul_respects (eqv_refl (cexp (-(w * ofR R.lpi)))) eg)
    (eqv_symm ez)) e
  exact sub_zero_of hA

end C

end TDLean.PureReal
