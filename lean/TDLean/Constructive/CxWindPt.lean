/-
  TDLean.Constructive.CxWindPt -- **the winding kernel around a real point** `w`, toward winding
  numbers of polynomials.

  * `Cx.wkn w m z = kern₀(z − w)`, total, `= 1/(z − w)` where `m|z − w| ≥ 1` (`Cx.wkn_inv`), and the
    rational kernel at rational centres (`Cx.wkn_ctr`);
  * uniformly continuous on rectangles (`Cx.wkn_ucs`) and Lipschitz in the centre (`Cx.wkn_center_lip`);
  * **`∮_{∂r} wkn w` is Lipschitz in `w`** (`Cx.wint_lip`);
  * one side of `∂r` as an affine path: `e^{∫ D/(P − w)}(P(a) − w) = P(b) − w` (`Cx.side_exp`);
  * **integrality**: for `w` away from `∂r`, `∮_{∂r} dz/(z − w) = 2πin` (`Cx.wint_int`), from the four
    sides alone -- `w` may lie inside.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFactor
import TDLean.Constructive.CxArgPrin
import TDLean.Constructive.CxRectCIF

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem wsub1 (z z' w : Cx) : Eqv ((z + -w) + -(z' + -w)) (z + -z') :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im, z'.re, z'.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 4) (.neg (.var 2))))))
    (e2 := (.add (.var 0) (.neg (.var 4)))) fun v => by qringc,
  RE.eqv [z.re, z.im, w.re, w.im, z'.re, z'.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 5) (.neg (.var 3))))))
    (e2 := (.add (.var 1) (.neg (.var 5)))) fun v => by qringc⟩

theorem wsub2 (z w w' : Cx) : Eqv ((z + -w) + -(z + -w')) (w' + -w) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im, w'.re, w'.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 4))))))
    (e2 := (.add (.var 4) (.neg (.var 2)))) fun v => by qringc,
  RE.eqv [z.re, z.im, w.re, w.im, w'.re, w'.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 5))))))
    (e2 := (.add (.var 5) (.neg (.var 3)))) fun v => by qringc⟩

theorem wsub0 (u : Cx) : Eqv (u + -ctr 0 0) u :=
  ⟨RE.eqv [u.re, u.im]
    (e1 := (.add (.var 0) (.neg (.const 0))))
    (e2 := (.var 0)) fun v => by qringc,
  RE.eqv [u.re, u.im]
    (e1 := (.add (.var 1) (.neg (.const 0))))
    (e2 := (.var 1)) fun v => by qringc⟩

/-- **The winding kernel** around `w`: `kern₀(z − w)`. -/
abbrev wkn (w : Cx) (m : Nat) (z : Cx) : Cx := kern 0 0 m (z + -w)

theorem wkn_respects (w : Cx) (m : Nat) {a b : Cx} (h : Eqv a b) : Eqv (wkn w m a) (wkn w m b) :=
  kern_respects 0 0 m (add_respects h (eqv_refl _))

/-- At a rational centre it is the rational kernel. -/
theorem wkn_ctr (px py : Q) (m : Nat) (z : Cx) : Eqv (wkn (ctr px py) m z) (kern px py m z) := by
  have hd : R.Eqv (dsq 0 0 (z + -ctr px py)) (dsq px py z) :=
    RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.add (.var 0) (.neg (.const px))) (.neg (.const 0)))
        (.add (.add (.var 0) (.neg (.const px))) (.neg (.const 0))))
      (.mul (.add (.add (.var 1) (.neg (.const py))) (.neg (.const 0))) (.add (.add (.var 1) (.neg (.const py))) (.neg (.const 0)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const px))) (.add (.var 0) (.neg (.const px))))
        (.mul (.add (.var 1) (.neg (.const py))) (.add (.var 1) (.neg (.const py))))) fun v => by qringc
  have hw : R.Eqv (wK 0 0 m (z + -ctr px py)) (wK px py m z) :=
    R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.mul_respects (R.eqv_refl _) hd))
  exact ⟨R.mul_respects (RE.eqv [z.re] (e1 := .add (.add (.var 0) (.neg (.const px))) (.neg (.const 0)))
      (e2 := .add (.var 0) (.neg (.const px))) fun v => by qringc) hw,
    R.neg_respects (R.mul_respects (RE.eqv [z.im] (e1 := .add (.add (.var 0) (.neg (.const py))) (.neg (.const 0)))
      (e2 := .add (.var 0) (.neg (.const py))) fun v => by qringc) hw)⟩

/-- **`wkn = 1/(z − w)`** where `m²|z − w|² ≥ 1`. -/
theorem wkn_inv {w z : Cx} {m : Nat} (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 (z + -w)))
    (a : Apart0 (z + -w)) : Eqv (wkn w m z) (inv (z + -w) a) :=
  eqv_trans (kern_eq_inv h ⟨a.k, R.le_trans a.bound (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩)
    (inv_resp (wsub0 _) _ _)

/-- Uniform continuity on a rectangle whose translate lies in a box. -/
theorem wkn_ucs (w : Cx) (m : Nat) {B : Nat} {r : Rct} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) :
    UCS r.In (wkn w m) (fun k => kL m B * (k + 1)) :=
  fun k z z' hz hz' h => kern_ucs 0 0 m B k _ _ (hb z hz) (hb z' hz')
    (R.le_trans (R.le_of_eqv (norm_respects (wsub1 z z' w))) h)

/-- Lipschitz in the centre. -/
theorem wkn_center_lip {w w' z : Cx} {m B : Nat} (hz : PBox 0 0 B (z + -w)) (hz' : PBox 0 0 B (z + -w')) :
    R.Le (norm (wkn w m z + -wkn w' m z)) (R.ofQ (mq (kL m B)) * norm (w' + -w)) :=
  R.le_trans (kern_lip 0 0 m hz hz') (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_respects (wsub2 z w w'))))

/-- **`∮_{∂r} wkn w` is Lipschitz in `w`.** -/
theorem wint_lip {r : Rct} {w w' : Cx} {m B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w))
    (hb' : ∀ z, r.In z → PBox 0 0 B (z + -w')) (hM : r.Bd M) {d : Q} (hd0 : Q.Le 0 d)
    (hd : R.Le (norm (w' + -w)) (R.ofQ d)) :
    R.Le (norm (rint (wkn w m) r (wkn_ucs w m hb) hM + -rint (wkn w' m) r (wkn_ucs w' m hb') hM))
      (R.ofQ (mq 4 * (mq (kL m B) * d) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  have hN := ucs_neg (wkn_ucs w' m hb')
  have hS := ucs_add (wkn_ucs w m hb) hN
  have e := rint_add (wkn_ucs w m hb) hN hS hM
  have e2 := rint_neg (wkn_ucs w' m hb') hN hM
  have bd := rint_bound hS hM (Q.mul_nonneg (ofInt_nonneg _) hd0) fun z hz =>
    R.le_trans (wkn_center_lip (hb z hz) (hb' z hz)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd)
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e (add_respects (eqv_refl _) e2)))) bd

/-! ## Integrality away from the boundary -/

theorem sideA (A X w : Cx) : Eqv (((A + X) + -w) + -(A + -w) + -X) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [A.re, A.im, X.re, X.im, w.re, w.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.var 0) (.neg (.var 4))))) (.neg (.var 2))))
    (e2 := (.const 0)) fun v => by qringc,
  RE.eqv [A.re, A.im, X.re, X.im, w.re, w.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.add (.var 1) (.neg (.var 5))))) (.neg (.var 3))))
    (e2 := (.const 0)) fun v => by qringc⟩

theorem cI_ofR (s : R) : Eqv (cI * ofR s) ⟨R.ofQ 0, s⟩ :=
  ⟨RE.eqv [s]
    (e1 := (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))
    (e2 := (.const 0)) fun v => by qringc,
  RE.eqv [s]
    (e1 := (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))
    (e2 := (.var 0)) fun v => by qringc⟩

/-- **One side**: for an affine path `P` with step `D`, `e^{∫ D/(P − w)} (P(a) − w) = P(b) − w`. -/
theorem side_exp {P : R → Cx} {D w : Cx} {a b : Q} {M c B B' : Nat} {ωg : Nat → Nat}
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM1 : 1 ≤ M)
    (hP : ∀ t t' : Q, Q.Le a t → Q.Le t t' → Q.Le t' b →
      Eqv (P (R.ofQ t) + D * ofR (R.ofQ t' + -R.ofQ t)) (P (R.ofQ t')))
    (hPe : ∀ x y, R.Eqv x y → Eqv (P x) (P y))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (P t + -w)))
    (hB : ∀ t, R.Le (norm (P t + -w)) (R.ofQ (mq B))) (hD : R.Le (norm D) (R.ofQ (mq B')))
    {K : R → Cx} (hK : UCI K M ωg) (hKe : ∀ t, Eqv (K t) (D * inv (P t + -w) ⟨c, hlow t⟩)) :
    Eqv (exp (intI K hK ha hb) * (P (R.ofQ a) + -w)) (P (R.ofQ b) + -w) := by
  have hd : HasDerivI (fun t => P t + -w) (fun _ => D) a b ωg := by
    intro k t t' hat htt htb _
    refine R.le_trans (R.le_of_eqv (norm_zero_eqv ?_)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.abs_nonneg _))
    exact eqv_trans (add_respects (add_respects (add_respects (eqv_symm (hP t t' hat htt htb)) (eqv_refl _))
      (eqv_refl _)) (eqv_refl _)) (sideA _ _ _)
  have hγe : ∀ x y, R.Eqv x y → Eqv (P x + -w) (P y + -w) := fun x y h => add_respects (hPe x y h) (eqv_refl _)
  have hge : ∀ x y, R.Eqv x y → Eqv (D * inv (P x + -w) ⟨c, hlow x⟩) (D * inv (P y + -w) ⟨c, hlow y⟩) :=
    fun x y h => mul_respects (eqv_refl _) (inv_resp (hγe x y h) _ _)
  have e := exp_logderiv (γ := fun t => P t + -w) (γ' := fun _ => D) hd hγe hlow hB (fun _ => hD)
    (uci_congr hK hKe) hge hab ha hb hM1
  exact eqv_trans (mul_respects (exp_respects (intI_congr _ _ _ _ _ _ hKe)) (eqv_refl _)) e

theorem hp_step (y : Q) {a b : Q} (t t' : Q) (h0 : Q.Le a t) (h1 : Q.Le t t') (h2 : Q.Le t' b) :
    Eqv (hp y a b (R.ofQ t) + ofR (R.ofQ 1) * ofR (R.ofQ t' + -R.ofQ t)) (hp y a b (R.ofQ t')) :=
  eqv_trans (add_respects (eqv_refl _) (one_mul_eqv' _))
    ⟨R.eqv_trans (R.add_respects (clamp_self h0 (Q.le_trans h1 h2)) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.ofQ t, R.ofQ t']
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring)
        (R.eqv_symm (clamp_self (Q.le_trans h0 h1) h2))),
     RE.eqv [] (e1 := .add (.const y) (.const 0)) (e2 := .const y) fun v => by qr2⟩

theorem vp_step (x : Q) {a b : Q} (t t' : Q) (h0 : Q.Le a t) (h1 : Q.Le t t') (h2 : Q.Le t' b) :
    Eqv (vp x a b (R.ofQ t) + cI * ofR (R.ofQ t' + -R.ofQ t)) (vp x a b (R.ofQ t')) :=
  eqv_trans (add_respects (eqv_refl _) (cI_ofR _))
    ⟨RE.eqv [] (e1 := .add (.const x) (.const 0)) (e2 := .const x) fun v => by qr2,
     R.eqv_trans (R.add_respects (clamp_self h0 (Q.le_trans h1 h2)) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.ofQ t, R.ofQ t']
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring)
        (R.eqv_symm (clamp_self (Q.le_trans h0 h1) h2)))⟩

/-- `w` is `ℓ^∞`-far (`1/(E+1)`) from every boundary point of `r`. -/
abbrev BdFar (r : Rct) (E : Nat) (w : Cx) : Prop :=
  ∀ t : R, Far 0 0 E (hp r.y1 r.x1 r.x2 t + -w) ∧ Far 0 0 E (hp r.y2 r.x1 r.x2 t + -w) ∧
    Far 0 0 E (vp r.x1 r.y1 r.y2 t + -w) ∧ Far 0 0 E (vp r.x2 r.y1 r.y2 t + -w)

theorem far_low {E : Nat} {u : Cx} (h : Far 0 0 E u) : R.Le (R.ofQ (invSucc E)) (norm u) :=
  R.le_trans (far_norm h) (R.le_of_eqv (norm_respects (wsub0 u)))

theorem far_wkn {E E' : Nat} (hE : E ≤ E') {w z : Cx} (h : Far 0 0 E (z + -w)) :
    Eqv (wkn w (E' + 1) z) (inv (z + -w) ⟨E, far_low h⟩) :=
  wkn_inv (far_dsq hE h) _

theorem pb_norm {B : Nat} {u : Cx} (h : PBox 0 0 B u) : R.Le (norm u) (R.ofQ (mq (2 * B))) :=
  R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (wsub0 u)))) (pbox_norm h)

section Int
variable {r : Rct} {w : Cx} {E E' B M : Nat} (hE : E ≤ E') (hb : ∀ z, r.In z → PBox 0 0 B (z + -w))
  (hM : r.Bd M) (hM1 : 1 ≤ M) (hfar : BdFar r E w)
include hE hM1

theorem wside_h {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2)
    (hf : ∀ t, Far 0 0 E (hp y r.x1 r.x2 t + -w)) :
    Eqv (exp (intI (fun t => wkn w (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci (wkn_ucs w (E' + 1) hb) h1 h2 M) hM.x1 hM.x2) *
      (hp y r.x1 r.x2 (R.ofQ r.x1) + -w)) (hp y r.x1 r.x2 (R.ofQ r.x2) + -w) :=
  side_exp (D := ofR (R.ofQ 1)) (B' := 1) r.hx hM.x1 hM.x2 hM1 (fun t t' => hp_step y t t')
    (fun _ _ h => ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩) (fun t => far_low (hf t))
    (fun t => pb_norm (hb _ (hp_in r h1 h2 t))) (R.le_trans (R.le_of_eqv (norm_ofR _))
      (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))))
    _ fun t => eqv_trans (far_wkn hE (hf t)) (eqv_symm (one_mul_eqv' _))

theorem wside_v {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2)
    (hf : ∀ t, Far 0 0 E (vp x r.y1 r.y2 t + -w)) :
    Eqv (exp (intI (fun t => wkn w (E' + 1) (vp x r.y1 r.y2 t) * cI) (vp_uci (wkn_ucs w (E' + 1) hb) h1 h2 M) hM.y1 hM.y2) *
      (vp x r.y1 r.y2 (R.ofQ r.y1) + -w)) (vp x r.y1 r.y2 (R.ofQ r.y2) + -w) :=
  side_exp (D := cI) (B' := 1) r.hy hM.y1 hM.y2 hM1 (fun t t' => vp_step x t t')
    (fun _ _ h => ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩) (fun t => far_low (hf t))
    (fun t => pb_norm (hb _ (vp_in r h1 h2 t))) (R.le_trans norm_cI_le (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    _ fun t => eqv_trans (mul_respects (far_wkn hE (hf t)) (eqv_refl _)) (mul_comm _ _)

include hfar in
/-- **Integrality**: `∮_{∂r} dz/(z − w) = 2πin` for `w` away from the boundary. -/
theorem wint_int : ∃ n : Int, Eqv (rint (wkn w (E' + 1)) r (wkn_ucs w (E' + 1) hb) hM)
    (c2pi * ofR (R.ofQ (ofInt n))) := by
  have lx := Q.le_of_lt r.hx
  have ly := Q.le_of_lt r.hy
  have Sb := wside_h hE hb hM hM1 (Q.le_refl r.y1) ly fun t => (hfar t).1
  have St := wside_h hE hb hM hM1 ly (Q.le_refl r.y2) fun t => (hfar t).2.1
  have Sr := wside_v hE hb hM hM1 lx (Q.le_refl r.x2) fun t => (hfar t).2.2.2
  have Sl := wside_v hE hb hM hM1 (Q.le_refl r.x1) lx fun t => (hfar t).2.2.1
  have c21 := add_respects (corner r lx (Q.le_refl _) (Q.le_refl _) ly) (eqv_refl (-w))
  have c22 := add_respects (corner r lx (Q.le_refl _) ly (Q.le_refl _)) (eqv_refl (-w))
  have c11 := add_respects (corner r (Q.le_refl _) lx (Q.le_refl _) ly) (eqv_refl (-w))
  have c12 := add_respects (corner r (Q.le_refl _) lx ly (Q.le_refl _)) (eqv_refl (-w))
  have T := tele4 Sb (eqv_trans (mul_respects (eqv_refl _) c21) Sr) (eqv_trans St c22)
    (eqv_trans (mul_respects (eqv_refl _) c11) (eqv_trans Sl (eqv_symm c12)))
  exact exp_one_int (cancel_apart ⟨E, far_low (hfar _).1⟩ T)

end Int

end Cx

end TDLean.Constructive
