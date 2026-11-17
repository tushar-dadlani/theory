/-
  TDLean.PureReal.CZCert308 -- **H364: zero certificates for `ξ`: the Hurwitz closeness test as a Bool, and its
  soundness, with no axioms at all** (from `TDLean.Constructive.CxZCert`, W811; follow-up 6e (d)):

  * **`C.closeB`**: the closeness test of the Hurwitz dichotomy as a Boolean: some near root of the Taylor model of `F`
    around `z₀` passes `C.hclose`. **`C.closeB_true`**: `true` gives an exact zero of `F` in the window;
    **`C.closeB_false`**: `false` gives `‖F‖ ≥ 1/A` on the inner square.
  * The instance for `ξ` at a rational centre `σ + iy₀` (`C.xiCB`), with the holomorphy data on the disc taken from
    `C.Xi_hasDeriv` on a ball `‖w‖ ≤ S`.
  * **`C.ZData`** (rationals and naturals) and **`C.zcertChk q d : Bool`**; **`C.zcert_sound`**:
    `zcertChk q d = true → ZCut q`.

  Guards: `TDLean/Audit/PureRealWave464.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHurHolo308
import TDLean.PureReal.CThetaCut308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem zc_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  match a, b, h with
  | true, true, _ => ⟨rfl, rfl⟩

theorem zc_and_false {a b : Bool} (h : (a && b) = false) : a = false ∨ b = false :=
  match a, b, h with
  | false, _, _ => Or.inl rfl
  | true, false, _ => Or.inr rfl


/-! ## Stage 1: the closeness test as a Bool -/

section CT
variable {F F' : C → C} {z0 : C} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (n1 (F w)) (R.ofQ (qn X)))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The closeness test**: some near root of the Taylor model passes `hclose`. -/
noncomputable def closeB (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (n1 (F z0))) : Bool :=
  decide (∃ a, a ∈ (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).Near 0 ∧ hclose (hS0 z X) a = true)

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **`closeB = true`**: an exact zero of `F` in the window. -/
theorem closeB_true (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (n1 (F z0)))
    (h : closeB hF hFe hF'e hBF hBF' hFuc hFB hX hg = true) :
    ∃ v, hWin.In v ∧ Eqv (hGv F z0 m' v) (ofR (R.ofQ 0)) := by
  obtain ⟨a, ha, hca⟩ := of_decide_eq_true h
  have hc2 := zc_and hca
  have cr := close_lo (B := hbB z X) rfl (of_decide_eq_true hc2.1)
  have ci := close_lo (B := hbB z X) rfl (of_decide_eq_true hc2.2)
  have hs : HurStart (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)) a :=
    ⟨(mem_of_mem_filter ha).1, cr.1, cr.2, ci.1, ci.2⟩
  exact hurwitz_zero _ hs

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **`closeB = false`**: `‖F‖ ≥ 1/A` on the inner square `|Re v|, |Im v| ≤ 1/5`. -/
theorem closeB_false (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (n1 (F z0)))
    (h : closeB hF hFe hF'e hBF hBF' hFuc hFB hX hg = false) {x : C}
    (hx1 : R.Le (R.abs x.re) (R.ofQ q15)) (hx2 : R.Le (R.abs x.im) (R.ofQ q15)) :
    R.Le (R.ofQ (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1))) (n1 (hGv F z0 m' x)) := by
  have hc := of_decide_eq_false h
  have hfar : ∀ a, a ∈ (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).Near 0 →
      R.Le (R.ofQ (invSucc (4 * hS0 z X + 3))) (n1 (x + -a)) := fun a ha => by
    have hn : hclose (hS0 z X) a = false := by
      cases h : hclose (hS0 z X) a
      · rfl
      · exact absurd ⟨a, ha, h⟩ hc
    rcases zc_and_false hn with hr | hi
    · exact R.le_trans (far_coord (of_decide_eq_false hr) hx1) (abs_re_le (x + -a))
    · exact R.le_trans (far_coord (of_decide_eq_false hi) hx2) (abs_im_le (x + -a))
  have hW := sq15_win hx1 hx2
  have hgd := (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).hgood 0 x hW (fun a ha => hfar a ha)
  have hmd := (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).hmod 0 x hW
  refine R.le_trans ?_ (sub_le_norm hmd)
  refine R.le_trans ?_ (R.add_le_add hgd (R.le_refl _))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))
    (e2 := .add (.const (qn 2 * invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1))) (.neg (.const (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))))
    fun vv => by show Q.Eqv (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)) ((qn 2 * invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)) + (-(invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))); pring)

end CT

/-! ## Stage 2: the instance for `ξ` at a rational centre -/

/-- The disc `DB (σ + iy₀) m'` lies in the ball `‖w‖ ≤ S` once `|σ| + |y₀| + 4ρ(m') ≤ S`. -/
theorem zc_db_ball {σ y0 : Q} {m' S : Nat} (hS : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S)) {w : C}
    (hw : DB (ctr σ y0) m' w) : Ball S w := by
  have e : Eqv w (ctr σ y0 + (w + -ctr σ y0)) :=
    ⟨RE.eqvQ [w.re, R.ofQ σ] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel),
     RE.eqvQ [w.im, R.ofQ y0] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)⟩
  have hc : R.Eqv (n1 (ctr σ y0)) (R.ofQ (Q.abs σ + Q.abs y0)) :=
    RE.eqv [] (e1 := .add (.abs (.const σ)) (.abs (.const y0))) (e2 := .const (Q.abs σ + Q.abs y0)) fun _ => Q.eqv_refl' _
  refine R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv hc) hw) ?_))
  exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hS)

/-- The approximant check gives the centre value. -/
theorem zc_center {x : R} {z n : Nat} (h : Q.Le (invSucc z + invSucc n) (x.seq n)) : R.Le (R.ofQ (invSucc z)) x :=
  R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc z) ((invSucc z + invSucc n) + -invSucc n) by pring))
    (Q.add_le_add h (Q.le_refl _)))) (seq_lo' x n)

theorem one_le_XB (S : Nat) : 1 ≤ XB S := Nat.le_add_left 1 _

/-- **The closeness test for `ξ`** at the rational centre `σ + iy₀`, disc index `m'`, ball `S`, centre rate `z`. -/
noncomputable def xiCB {σ y0 : Q} {m' S : Nat} (hS : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S)) {z : Nat}
    (hg : R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0)))) : Bool :=
  closeB (F := Xi) (F' := Xid) (z0 := ctr σ y0) (m' := m') (ωF := (Xi_hasDeriv S).1)
    (ωu := fun k => (Xi_hasDeriv S).1 0 + (XB' S + 1) * (k + 1)) (BF := XB S) (BF' := XB' S) (X := XB S)
    (fun k a h ha hah hh => (Xi_hasDeriv S).2 k a h (zc_db_ball hS ha) (zc_db_ball hS hah) hh)
    (fun e => Xi_respects e) (fun e => Xid_respects e)
    (fun w hw => Xi_bd (zc_db_ball hS hw)) (fun w hw => Xid_bd (zc_db_ball hS hw))
    (fun k a b ha hb hab => Xi_ucs S k a b (zc_db_ball hS (gds_db ha)) (zc_db_ball hS (gds_db hb)) hab)
    (fun w hw => Xi_bd (zc_db_ball hS (gds_db hw))) (one_le_XB S) hg

theorem xiCB_true {σ y0 : Q} {m' S : Nat} (hS : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S)) {z : Nat}
    (hg : R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0)))) (h : xiCB (m' := m') hS hg = true) :
    ∃ v, hWin.In v ∧ Eqv (Xi (ctr σ y0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v)) (ofR (R.ofQ 0)) :=
  closeB_true _ _ _ _ _ _ _ _ _ h

theorem xiCB_false {σ y0 : Q} {m' S : Nat} (hS : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S)) {z : Nat}
    (hg : R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0)))) (h : xiCB (m' := m') hS hg = false) {x : C}
    (hx1 : R.Le (R.abs x.re) (R.ofQ q15)) (hx2 : R.Le (R.abs x.im) (R.ofQ q15)) :
    R.Le (R.ofQ (invSucc (hbA (hFn (hS0 z (XB S)) 0) z (XB S) m' - 1)))
      (n1 (Xi (ctr σ y0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * x))) :=
  closeB_false _ _ _ _ _ _ _ _ _ h hx1 hx2

/-! ## Stage 3: the certificate check and its soundness -/

/-- **A zero certificate**: centre `σ + iy₀`, ball `S`, disc index `m'`, centre rate `z` with approximant level `n`,
  margin `K`. -/
structure ZData where
  σ : Q
  y0 : Q
  S : Nat
  m' : Nat
  z : Nat
  n : Nat
  K : Nat

/-- **The certificate check** (a Bool): the ball contains the disc, the approximant of `‖ξ(z₀)‖` at level `n` is at
  least `1/(z+1) + 1/(n+1)`, the window lies right of `q + 1/(K+1)`, and the closeness test passes. -/
noncomputable def zcertChk (q : Q) (d : ZData) : Bool :=
  if hS : decide (Q.Le (Q.abs d.σ + Q.abs d.y0 + qn 4 * rho d.m') (qn d.S)) = true then
    if hg : decide (Q.Le (invSucc d.z + invSucc d.n) ((n1 (Xi (ctr d.σ d.y0))).seq d.n)) = true then
      decide (Q.Le (q + invSucc d.K + q920 * invSucc (16 * d.m' + 15)) d.σ) &&
        xiCB (m' := d.m') (of_decide_eq_true hS) (zc_center (of_decide_eq_true hg))
    else false
  else false

/-- The real part of a window point: `Re(z₀ + r v) ≥ σ − r·9/20`. -/
theorem zzdzce_re1 (σ r : Q) :
    Q.Eqv (σ + -(q920 * r)) ((σ) + ((r) * (-q920))) := by pring

theorem zc_re_lo {σ y0 r : Q} (hr : Q.Le 0 r) {v : C} (hv : hWin.In v) :
    R.Le (R.ofQ (σ + -(q920 * r))) (ctr σ y0 + ofR (R.ofQ r) * v).re := by
  have h1 : R.Le (R.ofQ r * R.ofQ (-q920)) (R.ofQ r * v.re) := R.mul_le_mul_left (R.ofQ_le hr) hv.1.1
  have e1 : R.Eqv (R.ofQ (σ + -(q920 * r))) (R.ofQ σ + R.ofQ r * R.ofQ (-q920)) :=
    RE.eqv [] (e1 := .const (σ + -(q920 * r))) (e2 := .add (.const σ) (.mul (.const r) (.const (-q920)))) fun v => zzdzce_re1 σ r
  have e2 : R.Eqv (R.ofQ σ + R.ofQ r * v.re) (ctr σ y0 + ofR (R.ofQ r) * v).re :=
    RE.eqvQ [v.re, v.im, R.ofQ r, R.ofQ σ]
      (e1 := .add (.var 3) (.mul (.var 2) (.var 0)))
      (e2 := .add (.var 3) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (by decide +kernel)
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv e2))

/-- **Soundness**: a passing certificate gives a member of the cut. -/
theorem zcert_sound {q : Q} {d : ZData} (h : zcertChk q d = true) : ZCut q := by
  unfold zcertChk at h
  by_cases hS : decide (Q.Le (Q.abs d.σ + Q.abs d.y0 + qn 4 * rho d.m') (qn d.S)) = true
  · rw [dif_pos hS] at h
    by_cases hg : decide (Q.Le (invSucc d.z + invSucc d.n) ((n1 (Xi (ctr d.σ d.y0))).seq d.n)) = true
    · rw [dif_pos hg] at h
      obtain ⟨hwin, hc⟩ := zc_and h
      obtain ⟨v, hv, h0⟩ := xiCB_true _ _ hc
      refine ⟨_, h0, d.K, R.le_trans (R.ofQ_le ?_) (zc_re_lo (y0 := d.y0) (Q.invSucc_nonneg _) hv)⟩
      exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (q + invSucc d.K) ((q + invSucc d.K + q920 * invSucc (16 * d.m' + 15)) +
        -(q920 * invSucc (16 * d.m' + 15))) by generalize q920 * invSucc (16 * d.m' + 15) = u; pring))
        (Q.add_le_add (of_decide_eq_true hwin) (Q.le_refl _))
    · rw [dif_neg hg] at h; exact absurd h (by decide)
  · rw [dif_neg hS] at h; exact absurd h (by decide)
end C

end TDLean.PureReal
