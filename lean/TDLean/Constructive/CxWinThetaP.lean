/-
  TDLean.Constructive.CxWinThetaP -- **W1167: the function `𝒢_δ(w)` is holomorphic and vanishes near `w = 1/2`**
  (move 18 / Θ link, step 5; exponent-shifted CxQShiftP).

  In the variable `w` (`s = 2w − 1/2`, `Cx.qns`), with `F(u) = Ce^{δu} − qSh u ≥ 0` (`Cx.QsHd`):
  `𝒢_δ(w) = ξ(w)·(s·E_δ(s) − C·s/(s−δ) + s·Φ(s)) + s·κ·ĝ(z(w))·ξ′(w)` (`Cx.twnG`) on
  `Dw = {1/4 + δ/2 + 1/(2j+2) ≤ Re w ≤ 5/8, ‖w‖ ≤ S}` (`Cx.twnD`). (The local identity of W1166 multiplied by
  `s/(s−δ)`; for `δ = 0` this is the `𝒢` of move 16.)
  * `Cx.twE_resp`, **`Cx.twnG_holo`**, **`Cx.twnG_resp`**;
  * `Cx.twnG_rat`: `𝒢_δ(p) = 0` at rational `p` near `1/2` (from `Cx.twq_ident`);
  * **`Cx.twnG_disk`**: `𝒢_δ(w) = 0` for `‖w − 1/2‖ ≤ 1/128` (`δ + 1/(j_d+1) ≤ 1/4`, `j ≥ 7`).

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaI
import TDLean.Constructive.CxQShiftP
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `E_δ` respects equality -/

theorem twmF_resp (δ : Q) {c c' : Cx} (e : Eqv c c') (u : R) :
    Eqv (qmF (c + -ofR (R.ofQ δ)) 0 u) (qmF (c' + -ofR (R.ofQ δ)) 0 u) :=
  qmF_resp (add_respects e (eqv_refl _)) u

theorem twoF_resp (δ : Q) (C : R) {c c' : Cx} (e : Eqv c c') (u : R) : Eqv (twoF δ C c u) (twoF δ C c' u) :=
  add_respects (mul_respects (eqv_refl _) (twmF_resp δ e u)) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (qmF_resp e u)))

theorem twE_resp (H : QsHd) (j : Nat) {s s' : Cx} (e : Eqv s s') (hs : tweDom H.δ j s) (hs' : tweDom H.δ j s') :
    Eqv (twE H j s hs) (twE H j s' hs') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => twoF_resp H.δ H.C e _

/-! ## The domain -/

/-- `L = 1/4 + δ/2 + 1/(2j+2)`. -/
abbrev twnL (δ : Q) (j : Nat) : Q := invSucc 3 + δ * invSucc 1 + invSucc (2 * j + 1)

/-- `Dw = {1/4 + δ/2 + 1/(2j+2) ≤ Re w ≤ 5/8, ‖w‖ ≤ S}`. -/
abbrev twnD (δ : Q) (j S : Nat) (w : Cx) : Prop :=
  R.Le (R.ofQ (twnL δ j)) w.re ∧ R.Le w.re (R.ofQ (mq 5 * invSucc 7)) ∧ R.Le (norm w) (R.ofQ (mq S))

theorem twnD_resp {δ : Q} {j S : Nat} {a b : Cx} (e : Eqv a b) (h : twnD δ j S a) : twnD δ j S b :=
  ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2.1,
    R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e))) h.2.2⟩

theorem twn_dom1 {δ : Q} {j S : Nat} {w : Cx} (hw : twnD δ j S w) : tweDom δ j (qns w) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (δ + invSucc j))
    (e2 := .add (.mul (.const (mq 2)) (.const (twnL δ j))) (.const (-invSucc 1))) fun v => by
      simp only [RE.ev]; generalize δ = d; unfold Q.Eqv twnL mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring))
    (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hw.1) (R.le_refl _))
      (R.le_of_eqv (R.eqv_symm (qns_re w))))

theorem twn_dom2 {δ : Q} (hδ0 : Q.Le 0 δ) {j S : Nat} {w : Cx} (hw : twnD δ j S w) : qΦD (qns w) :=
  ⟨R.le_trans (R.ofQ_le (Q.add_nonneg hδ0 (invSucc_nonneg j))) (twn_dom1 hw),
   R.le_trans (R.le_of_eqv (qns_re w)) (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hw.2.1)
    (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (mq 5 * invSucc 7))) (.const (-invSucc 1)))
      (e2 := .const (mq 3 * invSucc 3)) fun v => by simp only [RE.ev]; decide)))⟩

/-- `‖s − δ‖ ≥ 1/(j+1)` on the domain. -/
theorem twsd_ap {δ : Q} {j : Nat} {s : Cx} (hs : tweDom δ j s) : R.Le (R.ofQ (invSucc j)) (norm (twsd δ s)) := by
  have h : R.Le (R.ofQ (invSucc j)) (twsd δ s).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j)) (e2 := .add (.const (δ + invSucc j)) (.neg (.const δ)))
      fun v => by simp only [RE.ev]; generalize δ = d; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]
                  push_cast; iring)) (R.add_le_add hs (R.le_refl _))
  exact R.le_trans h (R.le_trans (R.le_abs_self' _) (abs_re_le _))

/-- The apartness datum of `s − δ`. -/
abbrev twsdA {δ : Q} {j S : Nat} {w : Cx} (hw : twnD δ j S w) : Apart0 (twsd δ (qns w)) := ⟨j, twsd_ap (twn_dom1 hw)⟩

/-- **`𝒢_δ(w) = ξ(w)·(sE_δ(s) − C·s/(s−δ) + sΦ(s)) + s·κ·ĝ(z(w))·ξ′(w)`**, `κ = −i·2πi·¼`. -/
abbrev twnG (H : QsHd) (j S : Nat) (w : Cx) (hw : twnD H.δ j S w) : Cx :=
  Xi w * (qns w * twE H j (qns w) (twn_dom1 hw) + ofR (R.ofQ (-1)) * (ofR H.C * (qns w * inv (twsd H.δ (qns w)) (twsdA hw))) +
    qns w * qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)) + qns w * (qnκ * (adW S0.adm w * Xid w))

theorem twsd_resp (δ : Q) {a b : Cx} (e : Eqv a b) : Eqv (twsd δ (qns a)) (twsd δ (qns b)) :=
  add_respects (qns_resp e) (eqv_refl _)

/-- **`𝒢_δ` respects equality.** -/
theorem twnG_resp (H : QsHd) (j S : Nat) : ∀ a b (ha : twnD H.δ j S a) (hb : twnD H.δ j S b), Eqv a b →
    Eqv (twnG H j S a ha) (twnG H j S b hb) := fun a b ha hb e =>
  add_respects (mul_respects (xiEnt.eF e) (add_respects (add_respects (mul_respects (qns_resp e) (twE_resp H j (qns_resp e) _ _))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (qns_resp e)
      (inv_respects (twsd_resp H.δ e) _ _)))))
    (mul_respects (qns_resp e) (qΦ_resp H.hG (qns_resp e) _ _ _ _ _ _))))
    (mul_respects (qns_resp e) (mul_respects (eqv_refl _) (mul_respects ((adWEnt S0.adm).eF e) (xiEnt.eF' e))))

theorem twnD_ball {δ : Q} {j S : Nat} : ∀ z, twnD δ j S z → Ball S z := fun _ h => h.2.2

/-- **`𝒢_δ` is holomorphic on `Dw`.** -/
theorem twnG_holo (H : QsHd) (j S : Nat) : HoloOn (twnD H.δ j S) (fun w hw => twnG H j S w hw) := by
  have hs : HoloOn (twnD H.δ j S) (fun w _ => qns w) :=
    holo_add (holo_mul (holo_const _ (qy_nq _)) (holo_id twnD_ball)) (holo_const _ (qy_nq _))
  have hsd : HoloOn (twnD H.δ j S) (fun w _ => twsd H.δ (qns w)) := holo_add hs (holo_const _ (norm_le_cxM _))
  have hi : HoloOn (twnD H.δ j S) (fun w hw => inv (twsd H.δ (qns w)) (twsdA hw)) :=
    holo_inv hsd (fun w hw => twsd_ap (twn_dom1 hw))
  have hE : HoloOn (twnD H.δ j S) (fun w hw => twE H j (qns w) (twn_dom1 hw)) :=
    qn_comp (fun e h => R.le_trans h (R.le_of_eqv e.1)) (twE_holo H j) (fun a b ha hb e => twE_resp H j e ha hb)
      (ofR (R.ofQ (-invSucc 1))) (ofR (R.ofQ (mq 2))) (qy_nq _) (fun w hw => twn_dom1 hw)
  have hP : HoloOn (twnD H.δ j S) (fun w hw => qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)) :=
    qn_comp (fun e h => ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2⟩) (qΦ_holo H.hG)
      (fun a b ha hb e => qΦ_resp H.hG e _ _ _ _ _ _) (ofR (R.ofQ (-invSucc 1))) (ofR (R.ofQ (mq 2))) (qy_nq _)
      (fun w hw => twn_dom2 H.hδ0 hw)
  exact holo_add (holo_mul (qn_ent xiEnt twnD_ball) (holo_add (holo_add (holo_mul hs hE)
    (holo_mul (holo_const _ (norm_le_cxM _)) (holo_mul (holo_const _ (norm_le_cxM _)) (holo_mul hs hi))))
    (holo_mul hs hP))) (holo_mul hs (holo_mul (holo_const _ (norm_le_cxM _))
      (holo_mul (qn_ent (adWEnt S0.adm) twnD_ball) (qn_ent xidEnt twnD_ball))))

/-! ## `𝒢_δ = 0` at rational points near `1/2` -/

/-- From `d·E − C + d·P = 0` and `d·i = 1`: `s·E − C·(s·i) + s·P = 0`. -/
theorem twn_conv (s d i E C P : Cx) (h : Eqv (d * E + ofR (R.ofQ (-1)) * C + d * P) (ofR (R.ofQ 0)))
    (hd : Eqv (d * i) (ofR (R.ofQ 1))) :
    Eqv (s * E + ofR (R.ofQ (-1)) * (C * (s * i)) + s * P) (ofR (R.ofQ 0)) := by
  have e : Eqv (s * E + ofR (R.ofQ (-1)) * (C * (s * i)) + s * P)
      ((s * i) * (d * E + ofR (R.ofQ (-1)) * C + d * P) + (s * E + s * P) * (ofR (R.ofQ 1) + -(d * i))) :=
    CE.eqv [s, d, i, E, C, P]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.const (-1)) (.mul (.var 4) (.mul (.var 0) (.var 2)))))
        (.mul (.var 0) (.var 5)))
      (e2 := .add (.mul (.mul (.var 0) (.var 2)) (.add (.add (.mul (.var 1) (.var 3)) (.mul (.const (-1)) (.var 4)))
        (.mul (.var 1) (.var 5)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 5)))
          (.add (.const 1) (.neg (.mul (.var 1) (.var 2))))))
      (fun v => by cering) (fun v => by cering)
  have h1 : Eqv (ofR (R.ofQ 1) + -(d * i)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects hd)) ⟨RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩
  refine eqv_trans e (eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) h) (fc6 _))
    (eqv_trans (mul_respects (eqv_refl _) h1) (fc6 _))) ⟨RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩)

/-- **`𝒢_δ(p) = 0`** at a rational point `p` near `1/2`. -/
theorem twnG_rat (H : QsHd) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {j jd S : Nat}
    (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) {x y : Q} (hp : QkP x y) (hw : twnD H.δ j S (ctr x y)) :
    Eqv (twnG H j S (ctr x y) hw) (ofR (R.ofQ 0)) := by
  have es := qn_s_eq x y
  have hs' : tweDom H.δ j (qks x y) := R.le_trans (twn_dom1 hw) (R.le_of_eqv es.1)
  have hi := twq_ident H hl hp hq hs'
  have hk : Eqv (Xi (ctr x y) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (Xi (ctr x y))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (kern0_inv (Nat.le_refl _) (hl _ (qn_p_box hp)))) (mul_inv _ _)
  have eE : Eqv (twE H j (qns (ctr x y)) (twn_dom1 hw)) (twE H j (qks x y) hs') := twE_resp H j es _ _
  have eP : Eqv (qΦ H.hG (qns (ctr x y)) (twn_dom2 H.hδ0 hw)) (qvPhi H.hG (qk_s0 hp) (qk_s1 hp) (qk_S hp)) :=
    qΦ_resp H.hG es _ _ _ _ _ _
  have hd : Eqv (twsd H.δ (qns (ctr x y)) * inv (twsd H.δ (qns (ctr x y))) (twsdA hw)) (ofR (R.ofQ 1)) := mul_inv _ _
  have esd : Eqv (twsd H.δ (qks x y)) (twsd H.δ (qns (ctr x y))) := add_respects (eqv_symm es) (eqv_refl _)
  have hi' := eqv_trans (eqv_symm (add_respects (add_respects (mul_respects esd (eqv_symm eE)) (eqv_refl _))
    (mul_respects esd (add_respects (eqv_symm eP) (eqv_refl _))))) hi
  have hc := twn_conv (qns (ctr x y)) _ _ _ _ _ hi' hd
  exact qn_galg _ _ _ _ _ _ _ _ hc hk (eqv_refl _)

/-! ## `𝒢_δ = 0` on a disk around `1/2` -/

theorem twn_L_le {δ : Q} (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ (invSucc 3)) {j : Nat} (hj : 7 ≤ j) :
    Q.Le (twnL δ j) (mq 31 * invSucc 63) := by
  have h1 : Q.Le (δ * invSucc 1) (invSucc 3 * invSucc 1) :=
    Q.mul_le_mul hδ0 hδ (invSucc_nonneg 1) (Q.le_refl _)
  exact Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) h1) (invSucc_anti (by omega : 15 ≤ 2 * j + 1)))
    (by decide)

theorem twn_near_D {δ : Q} (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ (invSucc 3)) {x y : Q} {j S : Nat} (hj : 7 ≤ j) (hS1 : 1 ≤ S)
    (h : R.Le (norm (ctr x y + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 63))) : twnD δ j S (ctr x y) := by
  have hp := qn_near_P h
  have hD := qn_near_D (j := 3) (Nat.le_refl _) hS1 h
  exact ⟨R.ofQ_le (Q.le_trans (twn_L_le hδ0 hδ hj) hp.1), hD.2.1, hD.2.2⟩

/-- **`𝒢_δ = 0` on the disk `‖w − 1/2‖ ≤ 1/128`.** -/
theorem twnG_disk (H : QsHd) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {j jd S : Nat}
    (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (hj : 7 ≤ j) (hS1 : 1 ≤ S) {w : Cx} (hw : twnD H.δ j S w)
    (hn : R.Le (norm (w + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 127))) : Eqv (twnG H j S w hw) (ofR (R.ofQ 0)) := by
  have hδq : Q.Le H.δ (invSucc 3) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  refine qn_dense (fun e h => twnD_resp e h) (twnG_holo H j S) (twnG_resp H j S) hw (N0 := 255) fun N hN => ?_
  have hq' := hq_near w N
  have h2 : R.Le (norm (ctr (w.re.seq N) (w.im.seq N) + -w)) (R.ofQ (invSucc 127)) :=
    R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) (R.le_trans hq' (R.ofQ_le (Q.le_trans
      (Q.add_le_add (invSucc_anti hN) (invSucc_anti hN)) (by decide))))
  have e : Eqv (ctr (w.re.seq N) (w.im.seq N) + -ctr (invSucc 1) 0)
      ((ctr (w.re.seq N) (w.im.seq N) + -w) + (w + -ctr (invSucc 1) 0)) :=
    CE.eqv [ctr (w.re.seq N) (w.im.seq N), w, ctr (invSucc 1) 0] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
  have hd : R.Le (norm (ctr (w.re.seq N) (w.im.seq N) + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 63)) :=
    R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h2 hn)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 127)) (.const (invSucc 127))) (e2 := .const (invSucc 63))
        fun v => by simp only [RE.ev]; decide))))
  exact ⟨twn_near_D H.hδ0 hδq hj hS1 hd, twnG_rat H hl hq (qn_near_P hd) _⟩

end Cx

end TDLean.Constructive
