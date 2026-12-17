/-
  TDLean.Constructive.CxWinL2C -- **W1272: the local identity and the function `𝒢` under the mean-square hypothesis**
  (move 20 axis C, step 2 of the L² converse; the `QsHd`-dependent part of W1166–W1167 (CxWinThetaI, CxWinThetaP)
  restated for `Cx.QsL`; **RH stays open**).

  With `F(u) = Ce^{δu} − qSh u` (`C = 0` under `QsL`) and `E(s) = Cx.wlE` (W1271):
  * `Cx.wly_term`, `Cx.wly_sum`, **`Cx.wlg_main`** (the moment side, from `Cx.wlx_taylor`), **`Cx.wlq_ident`**: at a
    rational `w₊ = p` near `1/2`, `(s−δ)·E(s) − C + (s−δ)·(Φ(s) − i·(2πi·¼·H(p))) = 0`;
  * `Cx.wlE_resp`, `Cx.wlnG` (`𝒢(w) = ξ(w)·(s·E(s) − C·s/(s−δ) + s·Φ(s)) + s·κ·ĝ(z(w))·ξ′(w)`), **`Cx.wlnG_holo`**,
    `Cx.wlnG_resp`, `Cx.wlnG_rat`, **`Cx.wlnG_disk`** (`𝒢 = 0` on `‖w − 1/2‖ ≤ 1/128`).
  The proofs are those of W1166–W1167 verbatim (renamed `tw → wl`); only the transform and its Taylor bound changed.

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinL2B
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

theorem wly_term (H : QsL) (s : Cx) (k : Nat) :
    Eqv (qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k))
      (ofR H.C * twy H.hδ1 s k + ofR (R.ofQ (-1)) * (qxc s k * qak H.hG k)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (twt_mom H.hG H.hδ1 H.C k)) ?_
  exact CE.eqv [qxc s k, ofR H.C, qmu (twc H.δ) (twc_two H.hδ1) k, qak H.hG k]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.const (-1)) (.var 3))))
    (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.const (-1)) (.mul (.var 0) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem wly_sum (H : QsL) (s : Cx) : ∀ n,
    Eqv (dsum (fun k => qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k)) n)
      (ofR H.C * dsum (twy H.hδ1 s) n + ofR (R.ofQ (-1)) * dsum (fun k => qxc s k * qak H.hG k) n)
  | 0 => wly_term H s 0
  | n + 1 => eqv_trans (add_respects (wly_sum H s n) (wly_term H s (n + 1)))
      (CE.eqv [ofR H.C, dsum (twy H.hδ1 s) n, dsum (fun k => qxc s k * qak H.hG k) n, twy H.hδ1 s (n + 1),
        qxc s (n + 1) * qak H.hG (n + 1)]
        (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.var 2)))
          (.add (.mul (.var 0) (.var 3)) (.mul (.const (-1)) (.var 4))))
        (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 3))) (.mul (.const (-1)) (.add (.var 2) (.var 4))))
        (fun v => by cering) (fun v => by cering))

/-- **The moment side of the local identity**:
  `‖(s−δ)E_δ(s) − C + C·(3−δ)y_{n+1} + (s−δ)·Σ_{k≤n} c_k a_k‖ ≤ ‖s−δ‖·2θ^{n+1}(C + M)(j_d + 1)`. -/
theorem wlg_main (H : QsL) {j : Nat} {s : Cx} (hs : tweDom H.δ j s) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1)
    {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) (hr : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb)))
    (n : Nat) :
    R.Le (norm (twsd H.δ s * wlE H j s hs + ofR (R.ofQ (-1)) * ofR H.C +
        ofR H.C * (twc H.δ * twy H.hδ1 s (n + 1)) + twsd H.δ s * dsum (fun k => qxc s k * qak H.hG k) n))
      (norm (twsd H.δ s) * ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1))))) := by
  have t := wlx_taylor H hs hθ0 hθ1 hq hr n
  have e := qg_alg (twsd H.δ s) (wlE H j s hs) (ofR H.C) (dsum (twy H.hδ1 s) n)
    (dsum (fun k => qxc s k * qak H.hG k) n) (twc H.δ * twy H.hδ1 s (n + 1)) (twy_geo H.hδ1 s n)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_symm (wly_sum H s n)))))) t)))

/-- **The local identity at a rational `w₊ = p`**:
  `(s−δ)·E_δ(s) − C + (s−δ)·(Φ(s) − i·(2πi·¼·H(p))) = 0`, `s = 2p − 1/2`, for `δ + 1/(j_d+1) ≤ 1/4`. -/
theorem wlq_ident (H : QsL) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {x y : Q}
    (hp : QkP x y) {j jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (hs : tweDom H.δ j (qks x y)) :
    Eqv (twsd H.δ (qks x y) * wlE H j (qks x y) hs + ofR (R.ofQ (-1)) * ofR H.C +
      twsd H.δ (qks x y) * (qvPhi H.hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) +
        -(cI * (c2pi * (ofR (R.ofQ (invSucc 3)) * qkH (2 * (2 * c + 1) + 1 + 1) (ctr x y))))))
      (ofR (R.ofQ 0)) := by
  have hδq : Q.Le H.δ (invSucc 3) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  refine qq_small (Kc := 4 * (jd + 1) * (cxM (ofR H.C) + H.M) + 2 * cxM (ofR H.C) + 256 * H.K + 260 * (qwH0 hl).2.B)
    fun n => ?_
  have hS := qk_S hp
  have hSd := tw_sd_le H.hδ0 H.hδ1 hS
  have b1 := wlg_main H hs qvθ_nonneg qvθ_le1 (jb := 3) hq (qk_r' hp) n
  have b3 := qv_line H.hG (qk_s0 hp) (qk_s1 hp) hS (qk_r hp) n
  have b4 := qk_box H.hG hl hp n
  have bR := twy_rn hδq H.hδ1 hp n
  have bC : R.Le (norm (ofR H.C)) (R.ofQ (mq (cxM (ofR H.C)))) := norm_le_cxM _
  have hCC : R.Le H.C (R.ofQ (mq (cxM (ofR H.C)))) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) bC)
  have pw := qk_pwq (n + 1)
  refine R.le_trans (R.le_of_eqv (norm_respects (qq_alg _ _ _ _ _ _ _ _))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add b1 (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 bC bR
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))))))
      (R.le_of_eqv_of_le (norm_neg _) (tw_ns2 hSd b3))))
      (R.le_of_eqv_of_le (norm_neg _) (tw_ns2 hSd (R.le_trans (qq_nci _) b4)))) ?_))
  -- the constants
  have hM0 : R.Le (R.ofQ 0) (H.C + R.ofQ (mq H.M)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide))
      (R.add_le_add H.hC0 (R.ofQ_le (ofInt_nonneg _)))
  have hq0 := qkq_nonneg (n + 1)
  have t1 : R.Le (norm (twsd H.δ (qks x y)) * ((R.ofQ (mq 2) * R.pw (R.ofQ qvθ) (n + 1)) *
      ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1)))))
      (R.ofQ (mq 2) * ((R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) * ((R.ofQ (mq (cxM (ofR H.C))) + R.ofQ (mq H.M)) *
        R.ofQ (mq (jd + 1))))) :=
    rmul_le2 hSd (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_refl _) pw) (R.eqv_refl _))
      (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le hq0))
        (R.mul_le_mul_nonneg (R.add_le_add hCC (R.le_refl _)) (R.ofQ_le (ofInt_nonneg _)))))
      (R.ofQ_le (by decide)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by decide)) (R.pw_nonneg (R.ofQ_le qvθ_nonneg) _))
        (R.mul_nonneg hM0 (R.ofQ_le (ofInt_nonneg _))))
  have t3 : R.Le (R.ofQ (mq 2) * ((R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2))))
      (R.ofQ (mq 2) * ((R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (0 + 2)))) :=
    R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) pw)) (R.eqv_refl _)) (R.mul_respects (R.mul_respects (R.eqv_refl _)
        (R.mul_respects (R.eqv_refl _) pw)) (R.eqv_refl _))))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add t1 (R.le_refl _)) t3) (R.le_refl _)) (R.le_of_eqv ?_)
  generalize cxM (ofR H.C) = a
  generalize H.M = b
  generalize H.K = k
  generalize (qwH0 hl).2.B = B
  generalize qkq (n + 1) = q
  exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (mq 2)) (.mul (.mul (.const (mq 2)) (.const q))
      (.mul (.add (.const (mq a)) (.const (mq b))) (.const (mq (jd + 1)))))) (.mul (.const (mq a)) (.mul (.const (mq 2)) (.const q))))
      (.mul (.const (mq 2)) (.add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * k))) (.const q))) (.const (mq (0 + 2))))
        (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * k))) (.const q))) (.const (mq (0 + 2)))))))
      (.mul (.const (mq 2)) (.const (mq 10 * (mq (13 * B) * q)))))
    (e2 := .mul (.const (mq (4 * (jd + 1) * (a + b) + 2 * a + 256 * k + 260 * B))) (.const q)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        Int.natCast_add]; push_cast; iring

theorem wlE_resp (H : QsL) (j : Nat) {s s' : Cx} (e : Eqv s s') (hs : tweDom H.δ j s) (hs' : tweDom H.δ j s') :
    Eqv (wlE H j s hs) (wlE H j s' hs') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => twoF_resp H.δ H.C e _

/-- **`𝒢_δ(w) = ξ(w)·(sE_δ(s) − C·s/(s−δ) + sΦ(s)) + s·κ·ĝ(z(w))·ξ′(w)`**, `κ = −i·2πi·¼`. -/
abbrev wlnG (H : QsL) (j S : Nat) (w : Cx) (hw : twnD H.δ j S w) : Cx :=
  Xi w * (qns w * wlE H j (qns w) (twn_dom1 hw) + ofR (R.ofQ (-1)) * (ofR H.C * (qns w * inv (twsd H.δ (qns w)) (twsdA hw))) +
    qns w * qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)) + qns w * (qnκ * (adW S0.adm w * Xid w))

/-- **`𝒢_δ` respects equality.** -/
theorem wlnG_resp (H : QsL) (j S : Nat) : ∀ a b (ha : twnD H.δ j S a) (hb : twnD H.δ j S b), Eqv a b →
    Eqv (wlnG H j S a ha) (wlnG H j S b hb) := fun a b ha hb e =>
  add_respects (mul_respects (xiEnt.eF e) (add_respects (add_respects (mul_respects (qns_resp e) (wlE_resp H j (qns_resp e) _ _))
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (qns_resp e)
      (inv_respects (twsd_resp H.δ e) _ _)))))
    (mul_respects (qns_resp e) (qΦ_resp H.hG (qns_resp e) _ _ _ _ _ _))))
    (mul_respects (qns_resp e) (mul_respects (eqv_refl _) (mul_respects ((adWEnt S0.adm).eF e) (xiEnt.eF' e))))

/-- **`𝒢_δ` is holomorphic on `Dw`.** -/
theorem wlnG_holo (H : QsL) (j S : Nat) : HoloOn (twnD H.δ j S) (fun w hw => wlnG H j S w hw) := by
  have hs : HoloOn (twnD H.δ j S) (fun w _ => qns w) :=
    holo_add (holo_mul (holo_const _ (qy_nq _)) (holo_id twnD_ball)) (holo_const _ (qy_nq _))
  have hsd : HoloOn (twnD H.δ j S) (fun w _ => twsd H.δ (qns w)) := holo_add hs (holo_const _ (norm_le_cxM _))
  have hi : HoloOn (twnD H.δ j S) (fun w hw => inv (twsd H.δ (qns w)) (twsdA hw)) :=
    holo_inv hsd (fun w hw => twsd_ap (twn_dom1 hw))
  have hE : HoloOn (twnD H.δ j S) (fun w hw => wlE H j (qns w) (twn_dom1 hw)) :=
    qn_comp (fun e h => R.le_trans h (R.le_of_eqv e.1)) (wlE_holo H j) (fun a b ha hb e => wlE_resp H j e ha hb)
      (ofR (R.ofQ (-invSucc 1))) (ofR (R.ofQ (mq 2))) (qy_nq _) (fun w hw => twn_dom1 hw)
  have hP : HoloOn (twnD H.δ j S) (fun w hw => qΦ H.hG (qns w) (twn_dom2 H.hδ0 hw)) :=
    qn_comp (fun e h => ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2⟩) (qΦ_holo H.hG)
      (fun a b ha hb e => qΦ_resp H.hG e _ _ _ _ _ _) (ofR (R.ofQ (-invSucc 1))) (ofR (R.ofQ (mq 2))) (qy_nq _)
      (fun w hw => twn_dom2 H.hδ0 hw)
  exact holo_add (holo_mul (qn_ent xiEnt twnD_ball) (holo_add (holo_add (holo_mul hs hE)
    (holo_mul (holo_const _ (norm_le_cxM _)) (holo_mul (holo_const _ (norm_le_cxM _)) (holo_mul hs hi))))
    (holo_mul hs hP))) (holo_mul hs (holo_mul (holo_const _ (norm_le_cxM _))
      (holo_mul (qn_ent (adWEnt S0.adm) twnD_ball) (qn_ent xidEnt twnD_ball))))

/-- **`𝒢_δ(p) = 0`** at a rational point `p` near `1/2`. -/
theorem wlnG_rat (H : QsL) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {j jd S : Nat}
    (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) {x y : Q} (hp : QkP x y) (hw : twnD H.δ j S (ctr x y)) :
    Eqv (wlnG H j S (ctr x y) hw) (ofR (R.ofQ 0)) := by
  have es := qn_s_eq x y
  have hs' : tweDom H.δ j (qks x y) := R.le_trans (twn_dom1 hw) (R.le_of_eqv es.1)
  have hi := wlq_ident H hl hp hq hs'
  have hk : Eqv (Xi (ctr x y) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (Xi (ctr x y))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (kern0_inv (Nat.le_refl _) (hl _ (qn_p_box hp)))) (mul_inv _ _)
  have eE : Eqv (wlE H j (qns (ctr x y)) (twn_dom1 hw)) (wlE H j (qks x y) hs') := wlE_resp H j es _ _
  have eP : Eqv (qΦ H.hG (qns (ctr x y)) (twn_dom2 H.hδ0 hw)) (qvPhi H.hG (qk_s0 hp) (qk_s1 hp) (qk_S hp)) :=
    qΦ_resp H.hG es _ _ _ _ _ _
  have hd : Eqv (twsd H.δ (qns (ctr x y)) * inv (twsd H.δ (qns (ctr x y))) (twsdA hw)) (ofR (R.ofQ 1)) := mul_inv _ _
  have esd : Eqv (twsd H.δ (qks x y)) (twsd H.δ (qns (ctr x y))) := add_respects (eqv_symm es) (eqv_refl _)
  have hi' := eqv_trans (eqv_symm (add_respects (add_respects (mul_respects esd (eqv_symm eE)) (eqv_refl _))
    (mul_respects esd (add_respects (eqv_symm eP) (eqv_refl _))))) hi
  have hc := twn_conv (qns (ctr x y)) _ _ _ _ _ hi' hd
  exact qn_galg _ _ _ _ _ _ _ _ hc hk (eqv_refl _)

/-- **`𝒢_δ = 0` on the disk `‖w − 1/2‖ ≤ 1/128`.** -/
theorem wlnG_disk (H : QsL) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {j jd S : Nat}
    (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (hj : 7 ≤ j) (hS1 : 1 ≤ S) {w : Cx} (hw : twnD H.δ j S w)
    (hn : R.Le (norm (w + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 127))) : Eqv (wlnG H j S w hw) (ofR (R.ofQ 0)) := by
  have hδq : Q.Le H.δ (invSucc 3) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  refine qn_dense (fun e h => twnD_resp e h) (wlnG_holo H j S) (wlnG_resp H j S) hw (N0 := 255) fun N hN => ?_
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
  exact ⟨twn_near_D H.hδ0 hδq hj hS1 hd, wlnG_rat H hl hq (qn_near_P hd) _⟩


end Cx

end TDLean.Constructive
