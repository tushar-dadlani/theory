/-
  TDLean.PureReal.CGamFac308 -- **H310: the `Γ`-factor of `ξ` as a holomorphic function on a rectangle, with no axioms at all** (the parts of `TDLean.Constructive.CxGamFac` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave410.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCountSym308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## Bounds of `Γ` and `Γ′` (from `TDLean.Constructive.CxEFRefl` and `CxDigammaRec`) -/

/-- The bound of `Γ` on `ZStrip j`, `‖s‖ ≤ S`. -/
abbrev GamB (j S : Nat) : Nat := (4 * fact (S + 2) * (0 + 2) + 2) + (24 * (j + 1) * (j + 1) * (0 + 2) + 2)

theorem Gam_le {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) :
    R.Le (n1 (Gam j S s hs hS)) (R.ofQ (qn (GamB j S))) :=
  bd_add (dLim_bd (gR_bound hS)) (dLim_bd (gL_bound hs))

theorem gd_resp {s s' : C} (e : Eqv s s') (u : R) : Eqv (gd s u) (gd s' u) :=
  mul_respects (eqv_refl _) (gu_resp_s e u)

/-- **`Γ′` respects equality** (any witnesses). -/
theorem GamD_resp {j j' S S' : Nat} {s s' : C} (e : Eqv s s') (hs : ZStrip j s)
    (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs' : ZStrip j' s') (hS' : R.Le (n1 s') (R.ofQ (qn S'))) :
    Eqv (GamD j S s hs hS) (GamD j' S' s' hs' hS') :=
  add_respects (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gd_resp e _)
    (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gd_resp e _)

/-- The bound of `Γ′`. -/
abbrev GamDB (j S : Nat) : Nat := 2 * (2 * fact (S + 4)) * (0 + 2) + 2 + (2 * gKD j * (0 + 2) + 2)

theorem GamD_le {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) :
    R.Le (n1 (GamD j S s hs hS)) (R.ofQ (qn (GamDB j S))) :=
  bd_add (dLim_bd (gRd_bound hS)) (dLim_bd (gLd_bound hs))

theorem R.le_mq_up {z : R} {a b : Nat} (h : R.Le z (R.ofQ (qn a))) (hab : a ≤ b) : R.Le z (R.ofQ (qn b)) :=
  R.le_trans h (R.ofQ_le (diq_le_of hab))

/-! ## A rectangle clamp -/

/-- `w` clamped to the rectangle `r`. -/
abbrev clRB (r : Rct) (w : C) : C := ⟨R.clampQ r.x1 r.x2 w.re, R.clampQ r.y1 r.y2 w.im⟩

theorem clRB_in (r : Rct) (w : C) : r.In (clRB r w) :=
  ⟨⟨R.clampQ_lo _ _ _, R.clampQ_hi (Q.le_of_lt' r.hx) _⟩, ⟨R.clampQ_lo _ _ _, R.clampQ_hi (Q.le_of_lt' r.hy) _⟩⟩

theorem clRB_eqv {r : Rct} {w : C} (h : r.In w) : Eqv (clRB r w) w :=
  ⟨R.clampQ_eqv h.1.1 h.1.2, R.clampQ_eqv h.2.1 h.2.2⟩

theorem clRB_respects (r : Rct) {w w' : C} (e : Eqv w w') : Eqv (clRB r w) (clRB r w') :=
  ⟨R.clampQ_respects _ _ e.1, R.clampQ_respects _ _ e.2⟩

/-! ## `π^{−w} Γ(w)` and `G` on the strip -/

/-- `π^{−w} Γ(w)`. -/
abbrev GamP (j S : Nat) (w : C) (hw : GD j S w) : C := cexp (-(w * ofR R.lpi)) * Gam j S w hw.1 hw.2

/-- `(π^{−w} Γ(w))'`. -/
abbrev GamPD (j S : Nat) (w : C) (hw : GD j S w) : C :=
  cexp (-(w * ofR R.lpi)) * -(ofR (R.ofQ 1) * ofR R.lpi) * Gam j S w hw.1 hw.2 + cexp (-(w * ofR R.lpi)) * GamD j S w hw.1 hw.2

/-- The bound of `π^{−w}` on `‖w‖ ≤ S`. -/
abbrev ePB (S : Nat) : Nat := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi))

theorem ePi_bd {j S : Nat} (z : C) (hz : GD j S z) : R.Le (n1 (cexp (-(z * ofR R.lpi)))) (R.ofQ (qn (ePB S))) :=
  R.le_of_eqv_of_le (n1_respects (cexp_respects (eqv_symm (sh_ex_alg z _))))
    (norm_exp_ball (bd_neg (bd_mul (bd_add hz.2 (n1_le_cxM _)) (n1_le_cxM _))))

/-- **`π^{−w} Γ(w)` is differentiable** on `GD j S`. -/
def GamP_hasDeriv (j S : Nat) : { ω : Nat → Nat // HasDerivOnD (GD j S) (GamP j S) (GamPD j S) ω } := by
  have hKE : ∀ z (hz : GD j S z), R.Le (n1 (-((z + ofR (R.ofQ 0)) * ofR R.lpi)))
      (R.ofQ (qn ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)))) := fun z hz =>
    bd_neg (bd_mul (bd_add hz.2 (n1_le_cxM _)) (n1_le_cxM _))
  have h0 := compD (D := GD j S) (E := fun z => R.Le (n1 z) (R.ofQ (qn ((S + cxM (ofR (R.ofQ 0))) *
      cxM (ofR R.lpi)))))
    (fun e ha => R.le_of_eqv_of_le (n1_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
    (fun e => cexp_respects e) (affcD (ofR (R.ofQ 0)) (ofR R.lpi)) hKE
    (B := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) + cxM (-(ofR (R.ofQ 1) * ofR R.lpi)))
    (fun z hz => R.le_mq_up (norm_exp_ball (hKE z hz)) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq_up (n1_le_cxM _) (Nat.le_add_left _ _))
  have hE := hasDerivOnD_congrG (hasDerivOnD_congr h0 (fun z _ => cexp_respects (sh_ex_alg z _)))
    (G' := fun z _ => cexp (-(z * ofR R.lpi)) * -(ofR (R.ofQ 1) * ofR R.lpi))
    (fun z _ => mul_respects (cexp_respects (sh_ex_alg z _)) (eqv_refl _))
  have hEG := mulD hE (Gam_hasDeriv j S) (BF := ePB S) (BF' := ePB S * cxM (-(ofR (R.ofQ 1) * ofR R.lpi)))
    (BG := GamB j S) (BG' := GamDB j S)
    (fun z hz => ePi_bd z hz) (fun z hz => bd_mul (ePi_bd z hz) (n1_le_cxM _)) (fun z hz => Gam_le _ _)
    (fun z hz => GamD_le _ _)
  exact ⟨_, hEG⟩

/-- **`G(w) = 2w(w − ½) π^{−w} Γ(w)`** on the strip. -/
abbrev GFd (j S : Nat) (w : C) (hw : GD j S w) : C := Pw w * GamP j S w hw

/-- `G'`. -/
abbrev GFD (j S : Nat) (w : C) (hw : GD j S w) : C := Pwd w * GamP j S w hw + Pw w * GamPD j S w hw

abbrev GPB (j S : Nat) : Nat := ePB S * GamB j S
abbrev GPDB (j S : Nat) : Nat := ePB S * cxM (-(ofR (R.ofQ 1) * ofR R.lpi)) * GamB j S + ePB S * GamDB j S

theorem GamP_bd {j S : Nat} (z : C) (hz : GD j S z) : R.Le (n1 (GamP j S z hz)) (R.ofQ (qn (GPB j S))) :=
  bd_mul (ePi_bd z hz) (Gam_le _ _)

theorem GamPD_bd {j S : Nat} (z : C) (hz : GD j S z) : R.Le (n1 (GamPD j S z hz)) (R.ofQ (qn (GPDB j S))) :=
  bd_add (bd_mul (bd_mul (ePi_bd z hz) (n1_le_cxM _)) (Gam_le _ _)) (bd_mul (ePi_bd z hz) (GamD_le _ _))

/-- **`G` is differentiable** on `GD j S`. -/
def GFd_hasDeriv (j S : Nat) : { ω : Nat → Nat // HasDerivOnD (GD j S) (GFd j S) (GFD j S) ω } := by
  have hP := (GamP_hasDeriv j S).2
  have hW := hasDerivOnD_mono (D := Ball S) (D' := GD j S) (fun _ hz => hz.2) (Pw_hasDeriv S)
  exact ⟨_, mulD hW hP (BF := BP S) (BF' := BP' S) (BG := GPB j S) (BG' := GPDB j S)
    (fun z hz => Pw_bd hz.2) (fun z hz => Pwd_bd hz.2) (fun z hz => GamP_bd z hz) (fun z hz => GamPD_bd z hz)⟩

theorem GFd_resp {j S : Nat} {a b : C} (ha : GD j S a) (hb : GD j S b) (e : Eqv a b) :
    Eqv (GFd j S a ha) (GFd j S b hb) :=
  mul_respects (mul_respects (ofR_respects (R.eqv_refl _) |>.symm |>.symm) (mul_respects e (add_respects e (eqv_refl _))))
    (mul_respects (cexp_respects (neg_respects (mul_respects e (eqv_refl _)))) (Gam_resp e _ _ _ _))

theorem GFD_resp {j S : Nat} {a b : C} (ha : GD j S a) (hb : GD j S b) (e : Eqv a b) :
    Eqv (GFD j S a ha) (GFD j S b hb) :=
  add_respects
    (mul_respects (mul_respects (eqv_refl _) (add_respects (add_respects e (eqv_refl _)) e))
      (mul_respects (cexp_respects (neg_respects (mul_respects e (eqv_refl _)))) (Gam_resp e _ _ _ _)))
    (mul_respects (mul_respects (eqv_refl _) (mul_respects e (add_respects e (eqv_refl _))))
      (add_respects (mul_respects (mul_respects (cexp_respects (neg_respects (mul_respects e (eqv_refl _)))) (eqv_refl _))
          (Gam_resp e _ _ _ _))
        (mul_respects (cexp_respects (neg_respects (mul_respects e (eqv_refl _)))) (GamD_resp e _ _ _ _))))

/-! ## `G` on a rectangle, as a total function -/

section
variable {j S : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w)

/-- `G` at the point clamped into `r_C`. -/
abbrev GmT (w : C) : C := GFd j S (clRB rC w) (hC _ (clRB_in rC w))
/-- `G'` at the point clamped into `r_C`. -/
abbrev GmTD (w : C) : C := GFD j S (clRB rC w) (hC _ (clRB_in rC w))

abbrev GmB (j S : Nat) : Nat := BP S * GPB j S
abbrev GmB' (j S : Nat) : Nat := BP' S * GPB j S + BP S * GPDB j S

theorem GmT_resp {a b : C} (e : Eqv a b) : Eqv (GmT hC a) (GmT hC b) := GFd_resp _ _ (clRB_respects rC e)
theorem GmTD_resp {a b : C} (e : Eqv a b) : Eqv (GmTD hC a) (GmTD hC b) := GFD_resp _ _ (clRB_respects rC e)

theorem GmT_bd (w : C) : R.Le (n1 (GmT hC w)) (R.ofQ (qn (GmB j S))) :=
  bd_mul (Pw_bd (hC _ (clRB_in rC w)).2) (GamP_bd _ _)
theorem GmTD_bd (w : C) : R.Le (n1 (GmTD hC w)) (R.ofQ (qn (GmB' j S))) :=
  bd_add (bd_mul (Pwd_bd (hC _ (clRB_in rC w)).2) (GamP_bd _ _)) (bd_mul (Pw_bd (hC _ (clRB_in rC w)).2) (GamPD_bd _ _))

/-- **`G` is differentiable on `r_C`**, with derivative `G'`. -/
def GmT_hasDeriv : { ω : Nat → Nat // HasDerivOnD rC.In (fun z _ => GmT hC z) (fun z _ => GmTD hC z) ω } := by
  have hG := (GFd_hasDeriv j S).2
  have h1 := hasDerivOnD_mono hC hG
  have h2 := hasDerivOnD_congr h1 (F' := fun z _ => GmT hC z) (fun z hz => GFd_resp _ _ (eqv_symm (clRB_eqv hz)))
  exact ⟨_, hasDerivOnD_congrG h2 (G' := fun z _ => GmTD hC z) (fun z hz => GFD_resp _ _ (eqv_symm (clRB_eqv hz)))⟩

/-- `G` is uniformly continuous on `r_C`. -/
theorem GmT_ucs : UCS rC.In (GmT hC) (fun k => (GmT_hasDeriv hC).1 0 + (GmB' j S + 1) * (k + 1)) :=
  deriv_ucF (fun e ha => Rct.In_respects e ha) (GmT_hasDeriv hC).2 (fun z _ => GmTD_bd hC z) (fun e => GmT_resp hC e)

/-- The modulus of `G'` (discs of radius `4/(m+1)`). -/
def GmW (j S m : Nat) (k : Nat) : Nat :=
  dC (2 * (GmB j S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (0 + 1) + (8 * m + 7) +
    (BSddG (GmB j S) m + 1) * (k + 1)

theorem GmW_8 (j S m k : Nat) : 8 * m + 7 ≤ GmW j S m k := by
  unfold GmW; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
theorem GmW_0 (j S m k : Nat) :
    dC (2 * (GmB j S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (0 + 1) ≤ GmW j S m k := by
  unfold GmW; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
theorem GmW_k (j S m k : Nat) : (BSddG (GmB j S) m + 1) * (k + 1) ≤ GmW j S m k := by unfold GmW; exact Nat.le_add_left _ _

variable {rB : Rct} {m : Nat} (hsub : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)

include hsub in
/-- **`G'` is uniformly continuous** on `r_B`: on the radius-`4/(m+1)` disk around each point, inside `r_C`, `G'` has a
  derivative bounded independently of the point (`C.holo_deriv`). -/
theorem GmTD_ucs : UCS rB.In (GmTD hC) (GmW j S m) := by
  intro k z w hz hw h
  have hFuc : ∀ n a b, DS z m a → DS z m b →
      R.Le (n1 (a + -b)) (R.ofQ (invSucc ((GmT_hasDeriv hC).1 0 + (GmB' j S + 1) * (n + 1)))) →
      R.Le (n1 (GmT hC a + -GmT hC b)) (R.ofQ (invSucc n)) := fun n a b ha hb hab =>
    GmT_ucs hC n a b (hsub z hz a (DS_sub z m ha)) (hsub z hz b (DS_sub z m hb)) hab
  have hFB : ∀ a, DS z m a → R.Le (n1 (GmT hC a)) (R.ofQ (qn (GmB j S))) := fun a _ => GmT_bd hC a
  have hD := holo_deriv (F := GmT hC) (F' := GmTD hC) (z0 := z) (m := m)
    (fun n a h ha hah hh => (GmT_hasDeriv hC).2 n a h (hsub z hz a ha) (hsub z hz _ hah) hh) (fun e => GmT_resp hC e)
    (fun e => GmTD_resp hC e) (fun a _ => GmT_bd hC a) (fun a _ => GmTD_bd hC a) hFuc hFB
  have hB : ∀ s hs, R.Le (n1 (Sdd hFuc hFB s hs)) (R.ofQ (qn (BSddG (GmB j S) m))) := fun s hs => SddG_bd hFuc hFB s hs
  have h8 : R.Le (n1 (z + -w)) (R.ofQ (invSucc (8 * m + 7))) := R.le_trans h (R.ofQ_le (Q.invSucc_anti (GmW_8 j S m k)))
  have hwz : D8 z m w := R.le_trans (R.le_of_eqv (n1_sub_comm _ _)) h8
  have hzz : D8 z m z := R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.invSucc_nonneg _))
  have hl := deriv_lip_dep (D8_respects z m) hD hB (fun e => GmTD_resp hC e) hzz hwz
    (R.le_trans h (R.ofQ_le (Q.invSucc_anti (GmW_0 j S m k))))
  exact R.le_trans hl (small_mul (R.le_trans h (R.ofQ_le (Q.invSucc_anti (GmW_k j S m k)))))

include hsub in
theorem rB_sub_rC {z : C} (hz : rB.In z) : rC.In z :=
  hsub z hz z (R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (by decide) (Q.invSucc_nonneg _))))

/-- **`G` on the rectangle `r_B` as `HoloR`**. -/
def gfHolo : HoloR rB (GmT hC) (GmTD hC) where
  ωd := (GmT_hasDeriv hC).1
  ωF := fun k => (GmT_hasDeriv hC).1 0 + (GmB' j S + 1) * (k + 1)
  ωF' := GmW j S m
  B := GmB j S
  B' := GmB' j S
  der := fun n z h hz hzh hh => (GmT_hasDeriv hC).2 n z h (rB_sub_rC hsub hz) (rB_sub_rC hsub hzh) hh
  uF := fun n z w hz hw h => GmT_ucs hC n z w (rB_sub_rC hsub hz) (rB_sub_rC hsub hw) h
  uF' := GmTD_ucs hC hsub
  bF := fun z _ => GmT_bd hC z
  bF' := fun z _ => GmTD_bd hC z
  eF := fun e => GmT_resp hC e
  eF' := fun e => GmTD_resp hC e

end

end C

end TDLean.PureReal
