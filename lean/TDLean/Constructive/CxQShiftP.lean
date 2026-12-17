/-
  TDLean.Constructive.CxQShiftP -- **W1119: the function `𝒢(w)` is holomorphic and vanishes near `w = 1/2`**
  (move 16, option B, step 2, T7 of route T, part 2).

  In the variable `w` (`s = 2w − 1/2`, `Cx.qns`):
  `𝒢(w) = ξ(w)·(s·E(s) − C + s·Φ(s)) − s·i·(2πi·¼·ĝ(z(w))·ξ′(w))` (`Cx.qnG`) on
  `Dw = {1/4 + 1/(2j+2) ≤ Re w ≤ 5/8, ‖w‖ ≤ S}` (`Cx.qnD`).
  * `Cx.qn_comp`: a holomorphic function composed with an affine map; `Cx.qn_ent`: entire functions on bounded sets;
    `Cx.qE_resp`: `E` respects equality of `s`;
  * **`Cx.qnG_holo`**, **`Cx.qnG_resp`**;
  * `Cx.qnG_rat`: `𝒢(p) = 0` at rational `p` near `1/2` (from `Cx.qq_ident`, multiplied by `ξ(p)`);
  * `Cx.qn_dense`: a holomorphic function vanishing at the rational approximants of `w` vanishes at `w`;
  * **`Cx.qnG_disk`**: `𝒢(w) = 0` for `‖w − 1/2‖ ≤ 1/128`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftJ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Composition with an affine map, entire functions -/

/-- **`w ↦ F(b·w + a)` is holomorphic** where `F` is. -/
theorem qn_comp {D D' : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F : (z : Cx) → D z → Cx}
    (hF : HoloOn D F) (hFe : ∀ a b (ha : D a) (hb : D b), Eqv a b → Eqv (F a ha) (F b hb)) (a b : Cx) {Bb : Nat}
    (hb : R.Le (norm b) (R.ofQ (mq Bb))) (map : ∀ w, D' w → D (b * w + a)) :
    HoloOn D' (fun w hw => F (b * w + a) (map w hw)) := by
  obtain ⟨G, ω, B, B', hd, hbF, hbG⟩ := hF
  refine ⟨fun w hw => G (b * w + a) (map w hw) * b, fun k => Bb * (ω (Bb * (k + 1)) + 1), B, B' * Bb, ?_,
    fun w hw => hbF _ _, fun w hw => bd_mul (hbG _ _) hb⟩
  intro k w h hw hwh hh
  have hz := map w hw
  have e : Eqv (b * (w + h) + a) ((b * w + a) + b * h) :=
    CE.eqv [a, b, w, h] (e1 := .add (.mul (.var 1) (.add (.var 2) (.var 3))) (.var 0))
      (e2 := .add (.add (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)
  have hzh : D ((b * w + a) + b * h) := hDe e (map _ hwh)
  have nbh : R.Le (norm (b * h)) (R.ofQ (mq Bb) * norm h) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hb (norm_nonneg _))
  have hh' : R.Le (norm (b * h)) (R.ofQ (invSucc (ω (Bb * (k + 1))))) :=
    R.le_trans nbh (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hh) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have d := hd (Bb * (k + 1)) _ _ hz hzh hh'
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe _ _ (map _ hwh) hzh e) (eqv_refl _))
    (neg_respects (CE.eqv [G (b * w + a) hz, b, h] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering))))) ?_
  refine R.le_trans d (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) nbh) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const (invSucc (Bb * (k + 1)))) (.mul (.const (mq Bb)) (.var 0)))
    (e2 := .mul (.const (ofInt (Bb : Int) * invSucc (Bb * (k + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq; simp only [mul_num, mul_den]; push_cast; iring))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) (norm_nonneg _))

/-- **Entire functions are holomorphic on bounded sets.** -/
theorem qn_ent {F F' : Cx → Cx} (E : Ent F F') {D : Cx → Prop} {S : Nat} (hD : ∀ z, D z → Ball S z) :
    HoloOn D (fun z _ => F z) :=
  holo_mono (D := Ball S) (F := fun w _ => F w) hD
    (HoloOn.of (E.der S) (fun z hz => E.bF S z hz) (fun z hz => E.bF' S z hz))

/-! ## `E` respects equality -/

theorem qmF_resp {c c' : Cx} (e : Eqv c c') (u : R) : Eqv (qmF c 0 u) (qmF c' 0 u) :=
  mul_respects (eqv_refl _) (exp_respects (add_respects (mul_respects (neg_respects e) (eqv_refl _)) (eqv_refl _)))

theorem qoF_resp (C : R) {c c' : Cx} (e : Eqv c c') (u : R) : Eqv (qoF C c u) (qoF C c' u) :=
  add_respects (mul_respects (eqv_refl _) (qmF_resp e u)) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qmF_resp e u)))

/-- **`E` respects equality of `s`.** -/
theorem qE_resp (H : QsH) (j : Nat) {s s' : Cx} (e : Eqv s s') (hs : qeDom j s) (hs' : qeDom j s') :
    Eqv (qE H j s hs) (qE H j s' hs') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => qoF_resp H.C e _

/-! ## The domain and `𝒢` -/

/-- `s = 2w − 1/2`. -/
abbrev qns (w : Cx) : Cx := ofR (R.ofQ (mq 2)) * w + ofR (R.ofQ (-invSucc 1))

/-- `Dw = {1/4 + 1/(2j+2) ≤ Re w ≤ 5/8, ‖w‖ ≤ S}`. -/
abbrev qnD (j S : Nat) (w : Cx) : Prop :=
  R.Le (R.ofQ (invSucc 3 + invSucc (2 * j + 1))) w.re ∧ R.Le w.re (R.ofQ (mq 5 * invSucc 7)) ∧
    R.Le (norm w) (R.ofQ (mq S))

theorem qnD_resp {j S : Nat} {a b : Cx} (e : Eqv a b) (h : qnD j S a) : qnD j S b :=
  ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2.1,
    R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e))) h.2.2⟩

theorem qns_re (w : Cx) : R.Eqv (qns w).re (R.ofQ (mq 2) * w.re + R.ofQ (-invSucc 1)) :=
  RE.eqv [w.re, w.im] (e1 := .add (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const (-invSucc 1)))
    (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.const (-invSucc 1))) fun v => by qrc

theorem qn_dom1 {j S : Nat} {w : Cx} (hw : qnD j S w) : qeDom j (qns w) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.mul (.const (mq 2)) (.const (invSucc 3 + invSucc (2 * j + 1)))) (.const (-invSucc 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
      push_cast; iring))
    (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hw.1) (R.le_refl _))
      (R.le_of_eqv (R.eqv_symm (qns_re w))))

theorem qn_dom2 {j S : Nat} {w : Cx} (hw : qnD j S w) : qΦD (qns w) :=
  ⟨R.le_trans (R.ofQ_le (invSucc_nonneg j)) (qn_dom1 hw),
   R.le_trans (R.le_of_eqv (qns_re w)) (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hw.2.1)
    (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (mq 5 * invSucc 7))) (.const (-invSucc 1)))
      (e2 := .const (mq 3 * invSucc 3)) fun v => by simp only [RE.ev]; decide)))⟩

/-- The constant `−i·2πi·¼` (`= π/2`). -/
abbrev qnκ : Cx := -(cI * (c2pi * ofR (R.ofQ (invSucc 3))))

/-- **`𝒢(w) = ξ(w)·(sE(s) − C + sΦ(s)) + s·κ·ĝ(z(w))·ξ′(w)`**, `κ = −i·2πi·¼`. -/
abbrev qnG (H : QsH) (j S : Nat) (w : Cx) (hw : qnD j S w) : Cx :=
  Xi w * (qns w * qE H j (qns w) (qn_dom1 hw) + ofR (R.ofQ (-1)) * ofR H.C + qns w * qΦ H.hG (qns w) (qn_dom2 hw)) +
    qns w * (qnκ * (adW S0.adm w * Xid w))

theorem qns_resp {a b : Cx} (e : Eqv a b) : Eqv (qns a) (qns b) := add_respects (mul_respects (eqv_refl _) e) (eqv_refl _)

/-- **`𝒢` respects equality.** -/
theorem qnG_resp (H : QsH) (j S : Nat) : ∀ a b (ha : qnD j S a) (hb : qnD j S b), Eqv a b →
    Eqv (qnG H j S a ha) (qnG H j S b hb) := fun a b ha hb e =>
  add_respects (mul_respects (xiEnt.eF e) (add_respects (add_respects (mul_respects (qns_resp e) (qE_resp H j (qns_resp e) _ _))
    (eqv_refl _)) (mul_respects (qns_resp e) (qΦ_resp H.hG (qns_resp e) _ _ _ _ _ _))))
    (mul_respects (qns_resp e) (mul_respects (eqv_refl _) (mul_respects ((adWEnt S0.adm).eF e) (xiEnt.eF' e))))

theorem qnD_ball {j S : Nat} : ∀ z, qnD j S z → Ball S z := fun _ h => h.2.2

/-- **`𝒢` is holomorphic on `Dw`.** -/
theorem qnG_holo (H : QsH) (j S : Nat) : HoloOn (qnD j S) (fun w hw => qnG H j S w hw) := by
  have hs : HoloOn (qnD j S) (fun w _ => qns w) :=
    holo_add (holo_mul (holo_const _ (qy_nq _)) (holo_id qnD_ball)) (holo_const _ (qy_nq _))
  have hE : HoloOn (qnD j S) (fun w hw => qE H j (qns w) (qn_dom1 hw)) :=
    qn_comp (fun e h => R.le_trans h (R.le_of_eqv e.1)) (qE_holo H j) (fun a b ha hb e => qE_resp H j e ha hb)
      (ofR (R.ofQ (-invSucc 1))) (ofR (R.ofQ (mq 2))) (qy_nq _) (fun w hw => qn_dom1 hw)
  have hP : HoloOn (qnD j S) (fun w hw => qΦ H.hG (qns w) (qn_dom2 hw)) :=
    qn_comp (fun e h => ⟨R.le_trans h.1 (R.le_of_eqv e.1), R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) h.2⟩) (qΦ_holo H.hG)
      (fun a b ha hb e => qΦ_resp H.hG e _ _ _ _ _ _) (ofR (R.ofQ (-invSucc 1))) (ofR (R.ofQ (mq 2))) (qy_nq _)
      (fun w hw => qn_dom2 hw)
  exact holo_add (holo_mul (qn_ent xiEnt qnD_ball) (holo_add (holo_add (holo_mul hs hE) (holo_const _ (norm_le_cxM _)))
    (holo_mul hs hP))) (holo_mul hs (holo_mul (holo_const _ (norm_le_cxM _))
      (holo_mul (qn_ent (adWEnt S0.adm) qnD_ball) (qn_ent xidEnt qnD_ball))))

/-! ## `𝒢 = 0` at rational points near `1/2` -/

theorem qn_s_eq (x y : Q) : Eqv (qns (ctr x y)) (qks x y) :=
  ⟨RE.eqv [] (e1 := .add (.add (.mul (.const (mq 2)) (.const x)) (.neg (.mul (.const 0) (.const y)))) (.const (-invSucc 1)))
      (e2 := .const (x + x + -invSucc 1)) fun v => by simp only [RE.ev]; try qk_ring,
   RE.eqv [] (e1 := .add (.add (.mul (.const (mq 2)) (.const y)) (.mul (.const 0) (.const x))) (.const 0))
      (e2 := .const (y + y)) fun v => by simp only [RE.ev]; try qk_ring⟩

theorem qn_galg7 (X A s Ph κ0 Y k : Cx) :
    Eqv (X * (A + s * Ph) + s * (-κ0 * Y))
      (X * (A + s * (Ph + -(κ0 * (Y * k)))) + (s * (κ0 * Y)) * (X * k + -ofR (R.ofQ 1))) :=
  CE.eqv [X, A, s, Ph, κ0, Y, k]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.mul (.neg (.var 4)) (.var 5))))
    (e2 := .add (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.add (.var 3) (.neg (.mul (.var 4) (.mul (.var 5) (.var 6))))))))
      (.mul (.mul (.var 2) (.mul (.var 4) (.var 5))) (.add (.mul (.var 0) (.var 6)) (.neg (.const 1)))))
    (fun v => by cering) (fun v => by cering)

theorem qn_galg (X A s Ph a d κ k : Cx) (h0 : Eqv (A + s * (Ph + -(cI * (c2pi * (ofR (R.ofQ (invSucc 3)) * (a * (d * k)))))))
    (ofR (R.ofQ 0))) (hk : Eqv (X * k) (ofR (R.ofQ 1))) (hκ : Eqv κ (-(cI * (c2pi * ofR (R.ofQ (invSucc 3)))))) :
    Eqv (X * (A + s * Ph) + s * (κ * (a * d))) (ofR (R.ofQ 0)) := by
  have e4 : Eqv (cI * (c2pi * (ofR (R.ofQ (invSucc 3)) * (a * (d * k)))))
      ((cI * (c2pi * ofR (R.ofQ (invSucc 3)))) * ((a * d) * k)) :=
    CE.eqv [c2pi, a, d, k] (e1 := .mul .ci (.mul (.var 0) (.mul (.const (invSucc 3)) (.mul (.var 1) (.mul (.var 2) (.var 3))))))
      (e2 := .mul (.mul .ci (.mul (.var 0) (.const (invSucc 3)))) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
      (fun v => by cering) (fun v => by cering)
  have h0' := eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
    (neg_respects (eqv_symm e4))))) h0
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects hκ (eqv_refl _)))) ?_
  refine eqv_trans (qn_galg7 X A s Ph (cI * (c2pi * ofR (R.ofQ (invSucc 3)))) (a * d) k) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) h0') (mul_respects (eqv_refl _)
    (eqv_trans (add_respects hk (eqv_refl _)) (show Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) from
      ⟨RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩)))) ?_
  exact eqv_trans (add_respects (fc6 _) (fc6 _)) ⟨RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩

theorem qn_p_box {x y : Q} (hp : QkP x y) : qyR.In (ctr x y) :=
  ⟨⟨R.ofQ_le (Q.le_trans (by decide) hp.1), R.ofQ_le (Q.le_trans hp.2.1 (by decide))⟩,
   ⟨R.ofQ_le (Q.le_trans (by decide) hp.2.2.1), R.ofQ_le (Q.le_trans hp.2.2.2 (by decide))⟩⟩

/-- **`𝒢(p) = 0`** at a rational point `p` near `1/2`. -/
theorem qnG_rat (H : QsH) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {j S : Nat}
    {x y : Q} (hp : QkP x y) (hw : qnD j S (ctr x y)) : Eqv (qnG H j S (ctr x y) hw) (ofR (R.ofQ 0)) := by
  have es := qn_s_eq x y
  have hs' : qeDom j (qks x y) := R.le_trans (qn_dom1 hw) (R.le_of_eqv es.1)
  have hi := qq_ident H hl hp hs'
  have hk : Eqv (Xi (ctr x y) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (Xi (ctr x y))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (kern0_inv (Nat.le_refl _) (hl _ (qn_p_box hp)))) (mul_inv _ _)
  have eA : Eqv (qns (ctr x y) * qE H j (qns (ctr x y)) (qn_dom1 hw) + ofR (R.ofQ (-1)) * ofR H.C)
      (qks x y * qE H j (qks x y) hs' + ofR (R.ofQ (-1)) * ofR H.C) :=
    add_respects (mul_respects es (qE_resp H j es _ _)) (eqv_refl _)
  have eP : Eqv (qns (ctr x y) * qΦ H.hG (qns (ctr x y)) (qn_dom2 hw))
      (qks x y * qvPhi H.hG (qk_s0 hp) (qk_s1 hp) (qk_S hp)) :=
    mul_respects es (qΦ_resp H.hG es _ _ _ _ _ _)
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (add_respects eA eP)) (mul_respects es (eqv_refl _))) ?_
  exact qn_galg _ _ _ _ _ _ _ _ hi
    hk (eqv_refl _)

/-! ## Density -/

/-- **A holomorphic function vanishing at the rational approximants of `w` (from some index on) vanishes at `w`.** -/
theorem qn_dense {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F : (z : Cx) → D z → Cx}
    (hH : HoloOn D F) (hFe : ∀ a b (ha : D a) (hb : D b), Eqv a b → Eqv (F a ha) (F b hb)) {w : Cx} (hw : D w) {N0 : Nat}
    (hq : ∀ N, N0 ≤ N → ∃ hD : D (ctr (w.re.seq N) (w.im.seq N)), Eqv (F _ hD) (ofR (R.ofQ 0))) :
    Eqv (F w hw) (ofR (R.ofQ 0)) := by
  obtain ⟨G, ω, B, B', hd, _, hbG⟩ := hH
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := B' + 1) fun k => ?_)
  generalize hMk : ω k + k + N0 = Mk
  have hN0 : N0 ≤ 2 * Mk + 1 := by omega
  obtain ⟨hDq, h0⟩ := hq (2 * Mk + 1) hN0
  have hnear := hq_near w (2 * Mk + 1)
  have eh : Eqv (ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1)) + (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1)))) w :=
    CE.eqv [w, ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1))] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)
  have hh : R.Le (norm (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1)))) (R.ofQ (invSucc (ω k))) :=
    R.le_trans hnear (R.le_trans (R.ofQ_le (Q.le_of_eqv (invSucc_double _))) (R.ofQ_le (invSucc_anti (by omega))))
  have d := hd k _ _ hDq (hDe (eqv_symm eh) hw) hh
  have hk : R.Le (norm (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1)))) (R.ofQ (invSucc k)) :=
    R.le_trans hnear (R.le_trans (R.ofQ_le (Q.le_of_eqv (invSucc_double _))) (R.ofQ_le (invSucc_anti (by omega))))
  have e : Eqv (F w hw + -ofR (R.ofQ 0)) ((F _ (hDe (eqv_symm eh) hw) + -F _ hDq + -(G _ hDq * (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1))))) +
      (F _ hDq + G _ hDq * (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1))))) :=
    eqv_trans (CE.eqv [F w hw] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
      (eqv_trans (hFe _ _ _ _ (eqv_symm eh)) (CE.eqv [F _ (hDe (eqv_symm eh) hw), F _ hDq, G _ hDq * (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1)))]
        (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 1) (.var 2)))
        (fun v => by cering) (fun v => by cering)))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add d
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_zero_eqv h0))
      (norm_mul_le _ _)))) ?_))
  have hn := norm_nonneg (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1)))
  generalize norm (w + -ctr (w.re.seq (2 * Mk + 1)) (w.im.seq (2 * Mk + 1))) = x at hn hk ⊢
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hk)
    (R.add_le_add (R.le_refl _) (rmul_le2 (hbG _ _) hk (R.ofQ_le (ofInt_nonneg _)) hn))) (R.le_trans
      (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one k)) (R.ofQ_le (invSucc_nonneg k))) (R.le_refl _))
      (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const 1) (.const (invSucc k))) (.add (.const 0) (.mul (.const (mq B')) (.const (invSucc k)))))
    (e2 := .add (.const 0) (.const (ofInt ((B' + 1 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; push_cast; iring

/-! ## `𝒢 = 0` on a disk around `1/2` -/

theorem qn_rle {x a b : Q} (h : R.Le (R.ofQ x + -R.ofQ a) (R.ofQ b)) : Q.Le x (a + b) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const x)
    (e2 := .add (.add (.const x) (.neg (.const a))) (.const a)) fun v => by
      simp only [RE.ev]; generalize x = p; generalize a = q; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]
      push_cast; iring)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const b) (.const a))
        (e2 := .const (a + b)) fun v => by
          simp only [RE.ev]; generalize a = p; generalize b = q; unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring))))

theorem qn_rge {x a b : Q} (h : R.Le (-(R.ofQ x + -R.ofQ a)) (R.ofQ b)) : Q.Le (a + -b) x :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -b))
    (e2 := .add (.const a) (.neg (.const b))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const a) (.neg (.neg (.add (.const x) (.neg (.const a)))))) (e2 := .const x) fun v => by
        simp only [RE.ev]; generalize x = p; generalize a = q; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]
        push_cast; iring))))

/-- A rational point within `1/64` of `1/2` is admissible. -/
theorem qn_near_P {x y : Q} (h : R.Le (norm (ctr x y + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 63))) : QkP x y := by
  have hr0 := R.le_trans (Cx.abs_re_le (ctr x y + -ctr (invSucc 1) 0)) h
  have hi0 := R.le_trans (Cx.abs_im_le (ctr x y + -ctr (invSucc 1) 0)) h
  have hr : R.Le (R.abs (R.ofQ x + -R.ofQ (invSucc 1))) (R.ofQ (invSucc 63)) := hr0
  have hi : R.Le (R.abs (R.ofQ y + -R.ofQ 0)) (R.ofQ (invSucc 63)) := hi0
  exact ⟨Q.le_trans (by decide) (qn_rge (R.le_trans (R.neg_le_abs _) hr)),
    Q.le_trans (qn_rle (R.le_trans (R.le_abs_self' _) hr)) (by decide),
    Q.le_trans (by decide) (qn_rge (R.le_trans (R.neg_le_abs _) hi)),
    Q.le_trans (qn_rle (R.le_trans (R.le_abs_self' _) hi)) (by decide)⟩

theorem qn_near_D {x y : Q} {j S : Nat} (hj : 3 ≤ j) (hS1 : 1 ≤ S)
    (h : R.Le (norm (ctr x y + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 63))) : qnD j S (ctr x y) := by
  have hp := qn_near_P h
  refine ⟨R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti (by omega : 7 ≤ 2 * j + 1)))
    (Q.le_trans (by decide) hp.1)), R.ofQ_le (Q.le_trans hp.2.1 (by decide)), ?_⟩
  have e : Eqv (ctr x y) ((ctr x y + -ctr (invSucc 1) 0) + ctr (invSucc 1) 0) :=
    CE.eqv [ctr x y, ctr (invSucc 1) 0] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const (invSucc 1))) (.abs (.const 0))) (e2 := .const (invSucc 1))
      fun v => by simp only [RE.ev]; decide))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 63)) (.const (invSucc 1))) (e2 := .const (invSucc 63 + invSucc 1)) fun v => by
          simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)))))

/-- **`𝒢 = 0` on the disk `‖w − 1/2‖ ≤ 1/128`.** -/
theorem qnG_disk (H : QsH) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {j S : Nat}
    (hj : 3 ≤ j) (hS1 : 1 ≤ S) {w : Cx} (hw : qnD j S w)
    (hn : R.Le (norm (w + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 127))) : Eqv (qnG H j S w hw) (ofR (R.ofQ 0)) := by
  refine qn_dense (fun e h => qnD_resp e h) (qnG_holo H j S) (qnG_resp H j S) hw (N0 := 255) fun N hN => ?_
  have hq := hq_near w N
  have h2 : R.Le (norm (ctr (w.re.seq N) (w.im.seq N) + -w)) (R.ofQ (invSucc 127)) :=
    R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) (R.le_trans hq (R.ofQ_le (Q.le_trans
      (Q.add_le_add (invSucc_anti hN) (invSucc_anti hN)) (by decide))))
  have e : Eqv (ctr (w.re.seq N) (w.im.seq N) + -ctr (invSucc 1) 0)
      ((ctr (w.re.seq N) (w.im.seq N) + -w) + (w + -ctr (invSucc 1) 0)) :=
    CE.eqv [ctr (w.re.seq N) (w.im.seq N), w, ctr (invSucc 1) 0] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
  have hd : R.Le (norm (ctr (w.re.seq N) (w.im.seq N) + -ctr (invSucc 1) 0)) (R.ofQ (invSucc 63)) :=
    R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h2 hn)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 127)) (.const (invSucc 127))) (e2 := .const (invSucc 63))
        fun v => by simp only [RE.ev]; decide))))
  exact ⟨qn_near_D hj hS1 hd, qnG_rat H hl (qn_near_P hd) _⟩

end Cx

end TDLean.Constructive
