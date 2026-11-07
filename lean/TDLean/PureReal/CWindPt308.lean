/-
  TDLean.PureReal.CWindPt308 -- **H152: the winding kernel around a point and the corner algebra of the argument
  principle, with no axioms at all** (the parts of `TDLean.Constructive.CxWindPt` and `CxArgPrin` that do not need
  the exponential of a logarithmic derivative).

  * `C.wkn w m z = kern₀(z − w)`, total, `= 1/(z − w)` where `m|z − w| ≥ 1` (`C.wkn_inv`), the rational kernel at
    rational centres (`C.wkn_ctr`), uniformly continuous on rectangles (`C.wkn_ucs`), Lipschitz in the centre
    (`C.wkn_center_lip`), and **`∮_{∂r} wkn w` is Lipschitz in `w`** (`C.wint_lip`).
  * The sides of a rectangle as affine paths (`C.hp_step`, `C.vp_step`), points far from the boundary
    (`C.BdFar`, `C.far_low`, `C.far_wkn`, `C.pb_norm`).
  * The corners telescope: `e^{I_b + I_r − I_t − I_l} P = P` (`C.tele4`), `E P = P` with `P` apart from `0` gives
    `E = 1` (`C.cancel_apart`), the corners of `∂r` (`C.corner`).

  Still to port before the integrality of `∮ dz/(z − w)` (`Cx.side_exp`, `Cx.wint_int`): `e^{∫ γ'/γ} γ(a) = γ(b)`
  (`Cx.exp_logderiv` of `CxExpLog`, about 70 declarations).

  Guards: `TDLean/Audit/PureRealWave192.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CExpOneInt
import TDLean.PureReal.CLineShift

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def ws1L : CE := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))
def ws1R : CE := .add (.var 0) (.neg (.var 1))

theorem wsub1 (z z' w : C) : Eqv ((z + -w) + -(z' + -w)) (z + -z') := by
  have h : Eqv (ws1L.toC [z, z', w]) (ws1R.toC [z, z', w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def ws2L : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2))))
def ws2R : CE := .add (.var 2) (.neg (.var 1))

theorem wsub2 (z w w' : C) : Eqv ((z + -w) + -(z + -w')) (w' + -w) := by
  have h : Eqv (ws2L.toC [z, w, w']) (ws2R.toC [z, w, w']) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem wsub0 (u : C) : Eqv (u + -ctr 0 0) u :=
  ⟨RE.eqvQ [u.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel),
   RE.eqvQ [u.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)⟩

/-- **The winding kernel** around `w`: `kern₀(z − w)`. -/
abbrev wkn (w : C) (m : Nat) (z : C) : C := kern 0 0 m (z + -w)

theorem wkn_respects (w : C) (m : Nat) {a b : C} (h : Eqv a b) : Eqv (wkn w m a) (wkn w m b) :=
  kern_respects 0 0 m (add_respects h (eqv_refl _))

/-- At a rational centre it is the rational kernel. -/
theorem wkn_ctr (px py : Q) (m : Nat) (z : C) : Eqv (wkn (ctr px py) m z) (kern px py m z) := by
  have hd : R.Eqv (((z.re + -R.ofQ px) + -R.ofQ 0) * ((z.re + -R.ofQ px) + -R.ofQ 0) +
      ((z.im + -R.ofQ py) + -R.ofQ 0) * ((z.im + -R.ofQ py) + -R.ofQ 0))
      ((z.re + -R.ofQ px) * (z.re + -R.ofQ px) + (z.im + -R.ofQ py) * (z.im + -R.ofQ py)) :=
    RE.eqvQ [z.re + -R.ofQ px, z.im + -R.ofQ py]
      (e1 := .add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))
        (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (by decide +kernel)
  have hw : R.Eqv (wK 0 0 m (z + -ctr px py)) (wK px py m z) :=
    R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.mul_respects (R.eqv_refl _) hd))
  have e1 : R.Eqv ((z.re + -R.ofQ px) + -R.ofQ 0) (z.re + -R.ofQ px) :=
    RE.eqvQ [z.re + -R.ofQ px] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)
  have e2 : R.Eqv ((z.im + -R.ofQ py) + -R.ofQ 0) (z.im + -R.ofQ py) :=
    RE.eqvQ [z.im + -R.ofQ py] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)
  exact ⟨R.mul_respects e1 hw, R.neg_respects (R.mul_respects e2 hw)⟩

/-- **`wkn = 1/(z − w)`** where `m²|z − w|² ≥ 1`. -/
theorem wkn_inv {w z : C} {m : Nat} (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq 0 0 (z + -w)))
    (a : Apart0 (z + -w)) : Eqv (wkn w m z) (invA (z + -w) a) :=
  eqv_trans (kern_eq_inv h ⟨a.k, R.le_trans a.bound (R.le_of_eqv (n1_respects (eqv_symm (wsub0 _))))⟩)
    (inv_resp (wsub0 _) _ _)

/-- Uniform continuity on a rectangle whose translate lies in a box. -/
theorem wkn_ucs (w : C) (m : Nat) {B : Nat} {r : Rct} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) :
    UCS r.In (wkn w m) (fun k => kL m B * (k + 1)) :=
  fun k z z' hz hz' h => kern_ucs 0 0 m B k _ _ (hb z hz) (hb z' hz')
    (R.le_trans (R.le_of_eqv (n1_respects (wsub1 z z' w))) h)

/-- Lipschitz in the centre. -/
theorem wkn_center_lip {w w' z : C} {m B : Nat} (hz : PBox 0 0 B (z + -w)) (hz' : PBox 0 0 B (z + -w')) :
    R.Le (n1 (wkn w m z + -wkn w' m z)) (R.ofQ (qn (kL m B)) * n1 (w' + -w)) :=
  R.le_trans (kern_lip 0 0 m hz hz') (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_respects (wsub2 z w w'))))

/-- **`∮_{∂r} wkn w` is Lipschitz in `w`.** -/
theorem wint_lip {r : Rct} {w w' : C} {m B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w))
    (hb' : ∀ z, r.In z → PBox 0 0 B (z + -w')) (hM : r.Bd M) {d : Q} (hd0 : Q.Le 0 d)
    (hd : R.Le (n1 (w' + -w)) (R.ofQ d)) :
    R.Le (n1 (rint (wkn w m) r (wkn_ucs w m hb) hM + -rint (wkn w' m) r (wkn_ucs w' m hb') hM))
      (R.ofQ (qn 4 * (qn (kL m B) * d) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  have hN := ucs_neg (wkn_ucs w' m hb')
  have hS := ucs_add (wkn_ucs w m hb) hN
  have e := rint_add (wkn_ucs w m hb) hN hS hM
  have e2 := rint_neg (wkn_ucs w' m hb') hN hM
  have bd := rint_bound hS hM (Q.mul_nonneg (Q.ofNat_nonneg _) hd0) fun z hz =>
    R.le_trans (wkn_center_lip (hb z hz) (hb' z hz)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) hd)
      (R.le_of_eqv (R.ofQ_mulE _ _)))
  exact R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e (add_respects (eqv_refl _) e2)))) bd

/-! ### The sides as affine paths -/

def sAL : CE := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 2)))))
  (.neg (.var 1))

theorem sideA (A X w : C) : Eqv (((A + X) + -w) + -(A + -w) + -X) (ofR (R.ofQ 0)) := by
  have h : Eqv (sAL.toC [A, X, w]) ((CE.ofQ 0).toC [A, X, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem I_ofR (s : R) : Eqv (I * ofR s) ⟨R.ofQ 0, s⟩ :=
  ⟨RE.eqvQ [s] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
    (by decide +kernel),
   RE.eqvQ [s] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0) (by decide +kernel)⟩

theorem hp_step (y : Q) {a b : Q} (t t' : Q) (h0 : Q.Le a t) (h1 : Q.Le t t') (h2 : Q.Le t' b) :
    Eqv (hp y a b (R.ofQ t) + ofR (R.ofQ 1) * ofR (R.ofQ t' + -R.ofQ t)) (hp y a b (R.ofQ t')) :=
  eqv_trans (add_respects (eqv_refl _) (one_mul_eqv _))
    ⟨R.eqv_trans (R.add_respects (clamp_self h0 (Q.le_trans h1 h2)) (R.eqv_refl _)) (R.eqv_trans
      (RE.eqvQ [R.ofQ t, R.ofQ t'] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
        (by decide +kernel)) (R.eqv_symm (clamp_self (Q.le_trans h0 h1) h2))),
     RE.eqvQ [R.ofQ y] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel)⟩

theorem vp_step (x : Q) {a b : Q} (t t' : Q) (h0 : Q.Le a t) (h1 : Q.Le t t') (h2 : Q.Le t' b) :
    Eqv (vp x a b (R.ofQ t) + I * ofR (R.ofQ t' + -R.ofQ t)) (vp x a b (R.ofQ t')) :=
  eqv_trans (add_respects (eqv_refl _) (I_ofR _))
    ⟨RE.eqvQ [R.ofQ x] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel),
     R.eqv_trans (R.add_respects (clamp_self h0 (Q.le_trans h1 h2)) (R.eqv_refl _)) (R.eqv_trans
      (RE.eqvQ [R.ofQ t, R.ofQ t'] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
        (by decide +kernel)) (R.eqv_symm (clamp_self (Q.le_trans h0 h1) h2)))⟩

/-- `w` is `ℓ^∞`-far (`1/(E+1)`) from every boundary point of `r`. -/
abbrev BdFar (r : Rct) (E : Nat) (w : C) : Prop :=
  ∀ t : R, Far 0 0 E (hp r.y1 r.x1 r.x2 t + -w) ∧ Far 0 0 E (hp r.y2 r.x1 r.x2 t + -w) ∧
    Far 0 0 E (vp r.x1 r.y1 r.y2 t + -w) ∧ Far 0 0 E (vp r.x2 r.y1 r.y2 t + -w)

theorem far_low {E : Nat} {u : C} (h : Far 0 0 E u) : R.Le (R.ofQ (invSucc E)) (n1 u) :=
  R.le_trans (far_norm h) (R.le_of_eqv (n1_respects (wsub0 u)))

theorem far_wkn {E E' : Nat} (hE : E ≤ E') {w z : C} (h : Far 0 0 E (z + -w)) :
    Eqv (wkn w (E' + 1) z) (invA (z + -w) ⟨E, far_low h⟩) :=
  wkn_inv (far_dsq hE h) _

theorem pb_norm {B : Nat} {u : C} (h : PBox 0 0 B u) : R.Le (n1 u) (R.ofQ (qn (2 * B))) :=
  R.le_trans (R.le_of_eqv (n1_respects (eqv_symm (wsub0 u)))) (pbox_norm h)

/-! ### The corners of the argument principle -/

/-- **The corners telescope**: `e^{I_b + I_r − I_t − I_l} P = P`. -/
theorem tele4 {Ib Ir It Il P P2 P3 P4 : C} (hb : Eqv (cexp Ib * P) P2) (hr : Eqv (cexp Ir * P2) P3)
    (ht : Eqv (cexp It * P4) P3) (hl : Eqv (cexp Il * P) P4) :
    Eqv (cexp (Ib + Ir + -It + -Il) * P) P := by
  have e1 : Eqv (cexp (Ib + Ir + -It + -Il)) (cexp (-Il) * (cexp (-It) * (cexp Ir * cexp Ib))) :=
    eqv_trans (cexp_add _ _) (eqv_trans (mul_respects (eqv_trans (cexp_add _ _) (mul_respects
      (eqv_trans (cexp_add _ _) (mul_comm _ _)) (eqv_refl _))) (eqv_refl _)) (eqv_trans (mul_comm _ _)
        (mul_respects (eqv_refl _) (mul_comm _ _))))
  have a1 : Eqv ((cexp Ir * cexp Ib) * P) P3 :=
    eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) hb) hr)
  have a2 : Eqv (cexp (-It) * P3) P4 :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm ht)) (expneg_cancel _ _)
  have a3 : Eqv (cexp (-Il) * P4) P :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm hl)) (expneg_cancel _ _)
  refine eqv_trans (mul_respects e1 (eqv_refl _)) ?_
  refine eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_assoc _ _ _)) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) a1)) (eqv_trans
    (mul_respects (eqv_refl _) a2) a3)

theorem cancel_apart {E P : C} (a : Apart0 P) (h : Eqv (E * P) P) : Eqv E (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_invA P a)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects h (eqv_refl _)) (mul_invA P a))))

theorem vp_resp (x a b : Q) {s t : R} (h : R.Eqv s t) : Eqv (vp x a b s) (vp x a b t) :=
  ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩

theorem hp_resp (y a b : Q) {s t : R} (h : R.Eqv s t) : Eqv (hp y a b s) (hp y a b t) :=
  ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩

def ciL : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def ciR : CE := .mul (.mul (.var 0) (.var 2)) (.var 1)

theorem ci_alg (D X : C) : Eqv ((D * X) * I) ((D * I) * X) := by
  have h : Eqv (ciL.toC [D, X, I]) (ciR.toC [D, X, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem corner (r : Rct) {x y : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) (hy1 : Q.Le r.y1 y)
    (hy2 : Q.Le y r.y2) : Eqv (hp y r.x1 r.x2 (R.ofQ x)) (vp x r.y1 r.y2 (R.ofQ y)) :=
  ⟨clamp_self hx1 hx2, R.eqv_symm (clamp_self hy1 hy2)⟩

end C

end TDLean.PureReal
