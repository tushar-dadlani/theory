/-
  TDLean.Constructive.CxXiFirst -- **the first moment of `ξ` on a rectangle symmetric about the critical line** (W615,
  Turing's bound TB5, part 2).

  * `ξ'(w̄) = conj ξ'(w)` (`Cx.cj_Xid`, through the conjugation of the derivative integral `I'`, `Cx.cj_Iwd`);
  * with `ξ'(½ − w) = −ξ'(w)` (`Cx.Xid_symm`): the winding integrand of `ξ` satisfies
    `ξ'/ξ (½ − w̄) = −conj (ξ'/ξ)(w)` (`Cx.wXi_refl`), so on the left side `x₁ = ½ − x₂` of a rectangle symmetric under
    `w ↦ ½ − w̄`, **`Re(ξ'/ξ)(x₁ + it) = −Re(ξ'/ξ)(x₂ + it)`** at the same height (`Cx.wXi_left_re`);
  * Littlewood's lemma in first-moment form (`Cx.wind1_re`) for `ξ` on such a rectangle: the two vertical sides combine,
    **`Re ∮ (w − c₀) ξ'/ξ dw = −∫ log|ξ(t+iy₁)| + ∫ log|ξ(t+iy₂)| − (y₁ − b) Im ∫_bottom ξ'/ξ + (y₂ − b) Im ∫_top ξ'/ξ
    − 2 ∫ (t − b) Re(ξ'/ξ)(x₂ + it) dt`** (`Cx.wind1_re_xi`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideVRe
import TDLean.Constructive.CxXiSym
import TDLean.Constructive.CxXiConj
import TDLean.Constructive.CxEFConj

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Conjugating `ξ'` -/

/-- `conj ∫ₐᵇ f = ∫ₐᵇ g` for `g = conj ∘ f`. -/
theorem cj_intI {f g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hf : UCI f M ω) (hg : UCI g M ω') {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hfg : ∀ u, Eqv (conj (f u)) (g u)) :
    Eqv (conj (intI f hf ha hb)) (intI g hg ha hb) :=
  eqv_symm (intI_of_spec hg ha hb (R.IsIntegralOn_congr (fun u => (hfg u).1) (R.integral_spec (reUCI hf) ha hb))
    (R.IsIntegralOn_congr (fun u => (hfg u).2) (R.IsIntegralOn_neg (R.integral_spec (imUCI hf) ha hb))))

theorem cj_gPd (v : Cx) (n : Nat) : Eqv (conj (gPd v n)) (gPd (conj v) n) := by
  have hfg : ∀ τ : R, Eqv (conj (ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * GV v (R.ofQ (mq n) + R.clampQ 0 1 τ)))
      (ofR (R.ofQ (mq n) + R.clampQ 0 1 τ) * GV (conj v) (R.ofQ (mq n) + R.clampQ 0 1 τ)) := fun τ =>
    eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (cj_Gv v _ _ _))
  have hU := uc_mul (ofR_uc _) (pc_uc (Gv_locuc v (norm_le_cxM v)) (argR_abs n))
    (fun t _ => ofR_arg_bd n t) (fun t _ => GV_bd0 v _ (argR_nonneg n t))
  have hU' := uc_mul (ofR_uc _) (pc_uc (Gv_locuc (conj v) (norm_le_cxM (conj v))) (argR_abs n))
    (fun t _ => ofR_arg_bd n t) (fun t _ => GV_bd0 (conj v) _ (argR_nonneg n t))
  unfold gPd
  exact cj_intI hU hU' q_abs0 q_abs1 hfg

/-- `conj I'(v) = I'(v̄)`. -/
theorem cj_Iwd (v : Cx) : Eqv (conj (Iw' v)) (Iw' (conj v)) := cj_dLim (fun n => cj_gPd v n) _ _

theorem cj_Lzd (w : Cx) : Eqv (conj (Lzd w)) (Lzd (conj w)) :=
  eqv_trans (cj_sub _ _) (add_respects (cj_Iwd w) (neg_respects (eqv_trans (cj_Iwd _) (Iw'_respects (cj_hfw w)))))

theorem cj_hf_sub (w : Cx) : Eqv (conj (w + -hf)) (conj w + -hf) :=
  eqv_trans (cj_sub _ _) (add_respects (eqv_refl _) (neg_respects (cj_ofR _)))

theorem cj_Pw (w : Cx) : Eqv (conj (Pw w)) (Pw (conj w)) :=
  eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_mul _ _) (mul_respects (eqv_refl _) (cj_hf_sub w))))

theorem cj_Pwd (w : Cx) : Eqv (conj (Pwd w)) (Pwd (conj w)) :=
  eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_add _ _) (add_respects (cj_hf_sub w) (eqv_refl _))))

/-- **`ξ'(w̄) = conj ξ'(w)`.** -/
theorem cj_Xid (w : Cx) : Eqv (conj (Xid w)) (Xid (conj w)) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_mul _ _) (mul_respects (cj_Pwd w) (cj_Lz w)))
    (eqv_trans (cj_mul _ _) (mul_respects (cj_Pw w) (cj_Lzd w))))

/-! ## Reflection in the critical line -/

theorem negcj_mul_alg (A B : Cx) : Eqv ((-conj A) * conj B) (-conj (A * B)) :=
  CE.eqv [A, B] (e1 := .mul (.neg (.conj (.var 0))) (.conj (.var 1))) (e2 := .neg (.conj (.mul (.var 0) (.var 1))))
    (fun v => by cering) (fun v => by cering)

/-- **`ξ'/ξ (½ − w̄) = −conj (ξ'/ξ)(w)`** (the total integrand). -/
theorem wXi_refl (m : Nat) (z : Cx) : Eqv (wF Xi Xid m (hf + -conj z)) (-conj (wF Xi Xid m z)) := by
  have h1 : Eqv (Xid (hf + -conj z)) (-conj (Xid z)) :=
    eqv_trans (Xid_symm _) (neg_respects (eqv_symm (cj_Xid z)))
  have h2 : Eqv (kern 0 0 m (Xi (hf + -conj z))) (conj (kern 0 0 m (Xi z))) :=
    eqv_trans (kern_respects 0 0 m (eqv_trans (Xi_symm _) (eqv_symm (cj_Xi z)))) (kern_conj 0 m _)
  exact eqv_trans (mul_respects h1 h2) (negcj_mul_alg _ _)

/-- The left point is the reflection of the right point. -/
theorem vp_left_refl {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1))) (t : R) :
    Eqv (vp r.x1 r.y1 r.y2 t) (hf + -conj (vp r.x2 r.y1 r.y2 t)) :=
  ⟨R.eqv_symm (refl_const (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_refl _)) (R.eqv_trans
      (RE.eqv [R.ofQ r.x1, R.ofQ r.x2] (e1 := .add (.var 1) (.var 0)) (e2 := .add (.var 0) (.var 1)) fun v => by qringc) hx))),
   RE.eqv [R.clampQ r.y1 r.y2 t] (e1 := .var 0) (e2 := .add (.const 0) (.neg (.neg (.var 0)))) fun v => by qringc⟩

/-- **`Re(ξ'/ξ)(x₁ + it) = −Re(ξ'/ξ)(x₂ + it)`** on a rectangle with `x₁ + x₂ = ½`. -/
theorem wXi_left_re {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1))) (m : Nat) (t : R) :
    R.Eqv (wF Xi Xid m (vp r.x1 r.y1 r.y2 t)).re (-(wF Xi Xid m (vp r.x2 r.y1 r.y2 t)).re) :=
  (eqv_trans (wXi_respects m (vp_left_refl hx t)) (wXi_refl m _)).1

/-! ## The first moment of `ξ` -/

/-- **Littlewood's lemma for `ξ` on a rectangle symmetric about the critical line**: the vertical sides combine. -/
theorem wind1_re_xi {r : Rct} {M : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) {c : Nat}
    (hlow : BdLowF r Xi c) {a b : Q} {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs a) (mq Ba)) (hb0 : Q.Le (Q.abs b) (mq Bb))
    (hc : R.Le (norm (ctr a b)) (R.ofQ (mq Bc)))
    {ωB ωT ωR ωL ωIB ωIT : Nat → Nat}
    (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT)
    (hWR : R.UCOn (fun t => (t + -R.ofQ b) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ b) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT) :
    R.Eqv (wind1 (xiHolo hM) (mK c) hM (ctr a b) hc).re
      (-R.integral hUB hM.x1 hM.x2 + R.integral hUT hM.x1 hM.x2 +
        -((R.ofQ r.y1 + -R.ofQ b) * (intI _ hIB hM.x1 hM.x2).im) + (R.ofQ r.y2 + -R.ofQ b) * (intI _ hIT hM.x1 hM.x2).im +
        -(R.integral hWR hM.y1 hM.y2 + R.integral hWR hM.y1 hM.y2)) := by
  have e := wind1_re (xiHolo hM) hlow hM ha0 hb0 hc hUB hUT hWR hWL hIB hIT
  have hxR : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1)) := R.eqv_trans R.ofQ_add (R.ofQ_eqv hx)
  have hL : R.Eqv (R.integral hWL hM.y1 hM.y2) (-R.integral hWR hM.y1 hM.y2) :=
    R.integral_unique (R.integral_spec hWL hM.y1 hM.y2) (R.IsIntegralOn_congr (fun t => R.eqv_trans
      (RE.eqv [t + -R.ofQ b, (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re] (e1 := .neg (.mul (.var 0) (.var 1)))
        (e2 := .mul (.var 0) (.neg (.var 1))) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (wXi_left_re hxR (mK c) t))))
      (R.IsIntegralOn_neg (R.integral_spec hWR hM.y1 hM.y2)))
  refine R.eqv_trans e (R.eqv_trans (R.add_respects (R.eqv_refl _) hL) ?_)
  exact RE.eqv [R.integral hUB hM.x1 hM.x2, R.integral hUT hM.x1 hM.x2,
      (R.ofQ r.y1 + -R.ofQ b) * (intI _ hIB hM.x1 hM.x2).im, (R.ofQ r.y2 + -R.ofQ b) * (intI _ hIT hM.x1 hM.x2).im,
      R.integral hWR hM.y1 hM.y2]
    (e1 := .add (.add (.add (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) (.var 3)) (.neg (.var 4))) (.neg (.var 4)))
    (e2 := .add (.add (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) (.var 3)) (.neg (.add (.var 4) (.var 4))))
    fun v => by qringc

end Cx

end TDLean.Constructive
