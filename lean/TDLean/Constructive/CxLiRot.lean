/-
  TDLean.Constructive.CxLiRot -- **W1058: the half-turn about `w = 1/4` on a symmetric rectangle**
  (move 14, L4, symmetrisation of the Li weight).

  For a rectangle `r` symmetric about `Re w = 1/4` and the real axis, the half-turn `w ↦ 1/2 − w` maps `∂r` onto
  itself preserving the orientation, so for every `F` (**`Cx.rint_rot`**)

      ∮_{∂r} F(1/2 − w) dw = −∮_{∂r} F(w) dw.

  Each side goes to the opposite side (`Cx.rot_h`, `Cx.rot_v`: `Cx.intI_refl` + `Cx.intI_endpoints`). With the
  oddness of `ξ′/ξ` (`Cx.wF_odd`: `ξ′·kern(ξ)` at `1/2 − w` is minus its value at `w`) this turns the Li weight
  `W_n(w)` into the symmetric weight `½(W_n(w) + W_n(1/2 − w))`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiFar

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`ξ′·kern(ξ)` is odd about `w = 1/4`.** -/
theorem wF_odd (m : Nat) (z : Cx) : Eqv (wF Xi Xid m (hf + -z)) (-wF Xi Xid m z) := by
  show Eqv (Xid (hf + -z) * kern 0 0 m (Xi (hf + -z))) (-(Xid z * kern 0 0 m (Xi z)))
  refine eqv_trans (mul_respects (Xid_symm z) (kern_respects 0 0 m (Xi_symm z))) ?_
  exact CE.eqv [Xid z, kern 0 0 m (Xi z)] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

section Rot
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  {r : Rct} (hxs : Q.Eqv (hfQ - r.x2) r.x1) (hxs' : Q.Eqv (hfQ - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
  (hys' : Q.Eqv (0 - r.y1) r.y2) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)

theorem rot_qeq (c q : Q) : R.Eqv (R.ofQ c + -R.ofQ q) (R.ofQ (c - q)) :=
  RE.eqv [] (e1 := .add (.const c) (.neg (.const q))) (e2 := .const (c - q)) fun v => by
    simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _

include hFe hxs hxs' in
/-- A horizontal side, turned: `∫ F(1/2 − (t + i y_a)) dt = ∫ F(t + i y_b) dt` for `y_b = −y_a`. -/
theorem rot_h {ya yb : Q} (hy : Q.Eqv (0 - ya) yb) (hb1 : Q.Le r.y1 yb) (hb2 : Q.Le yb r.y2) {ω' : Nat → Nat}
    (hU : UCI (fun t => F (hf + -hp ya r.x1 r.x2 t)) M ω') :
    Eqv (intI (fun t => F (hf + -hp ya r.x1 r.x2 t)) hU hM.x1 hM.x2)
      (intI (fun t => F (hp yb r.x1 r.x2 t)) (hp_uci hF hb1 hb2 M) hM.x1 hM.x2) := by
  have hxab : Q.Le r.x1 r.x2 := Q.le_of_lt r.hx
  have uB1 := hp_uci hF hb1 hb2 (M + 1)
  have uBr := uci_reflc hfQ hfQ_abs uB1
  have geB : ∀ x y : R, R.Eqv x y → Eqv (F (hp yb r.x1 r.x2 x)) (F (hp yb r.x1 r.x2 y)) :=
    fun x y h => hFe (hp_resp _ _ _ h)
  have a1 : Q.Le (Q.abs (hfQ - r.x2)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hxs))
    (Q.le_trans hM.x1 (mq_le_of (Nat.le_succ _)))
  have b1 : Q.Le (Q.abs (hfQ - r.x1)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hxs'))
    (Q.le_trans hM.x2 (mq_le_of (Nat.le_succ _)))
  have rT := intI_refl hfQ uB1 uBr geB hxab hM.x1 hM.x2 a1 b1
  have eT := intI_endpoints uB1 (hp_uci hF hb1 hb2 M) geB hxs hxs' a1 b1 hM.x1 hM.x2
  refine eqv_trans ?_ (eqv_trans rT eT)
  refine intI_congr_on hU uBr hM.x1 hM.x2 hM.x1 hM.x2 hxab fun q h0 h1 => ?_
  have hq' : Q.Le r.x1 (hfQ - q) ∧ Q.Le (hfQ - q) r.x2 :=
    ⟨Q.le_of_eqv_of_le hxs (wsub_le h1), Q.le_of_le_of_eqv (wsub_le h0) hxs'⟩
  have p1 : Eqv (hp ya r.x1 r.x2 (R.ofQ q)) ⟨R.ofQ q, R.ofQ ya⟩ := ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have p2 : Eqv (hp yb r.x1 r.x2 (R.ofQ hfQ + -R.ofQ q)) ⟨R.ofQ hfQ + -R.ofQ q, R.ofQ yb⟩ :=
    ⟨R.eqv_trans (R.clampQ_respects _ _ (rot_qeq hfQ q)) (R.eqv_trans (clamp_self hq'.1 hq'.2)
      (R.eqv_symm (rot_qeq hfQ q))), R.eqv_refl _⟩
  exact hFe (eqv_trans (add_respects (eqv_refl _) (neg_respects p1)) (eqv_trans (refl_pt q ya hy) (eqv_symm p2)))

include hFe hys hys' in
/-- A vertical side, turned: `∫ F(1/2 − (x_a + it))·i dt = ∫ F(x_b + it)·i dt` for `x_b = 1/2 − x_a`. -/
theorem rot_v {xa xb : Q} (hx : Q.Eqv (hfQ - xa) xb) (hb1 : Q.Le r.x1 xb) (hb2 : Q.Le xb r.x2) {ω' : Nat → Nat}
    (hU : UCI (fun t => F (hf + -vp xa r.y1 r.y2 t) * cI) M ω') :
    Eqv (intI (fun t => F (hf + -vp xa r.y1 r.y2 t) * cI) hU hM.y1 hM.y2)
      (intI (fun t => F (vp xb r.y1 r.y2 t) * cI) (vp_uci hF hb1 hb2 M) hM.y1 hM.y2) := by
  have hyab : Q.Le r.y1 r.y2 := Q.le_of_lt r.hy
  have uR1 := vp_uci hF hb1 hb2 (M + 1)
  have uRr := uci_reflc 0 (zero_abs_le 1) uR1
  have geR : ∀ x y : R, R.Eqv x y → Eqv (F (vp xb r.y1 r.y2 x) * cI) (F (vp xb r.y1 r.y2 y) * cI) :=
    fun x y h => mul_respects (hFe (vp_resp _ _ _ h)) (eqv_refl _)
  have a2 : Q.Le (Q.abs (0 - r.y2)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hys))
    (Q.le_trans hM.y1 (mq_le_of (Nat.le_succ _)))
  have b2 : Q.Le (Q.abs (0 - r.y1)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hys'))
    (Q.le_trans hM.y2 (mq_le_of (Nat.le_succ _)))
  have rL := intI_refl 0 uR1 uRr geR hyab hM.y1 hM.y2 a2 b2
  have eL := intI_endpoints uR1 (vp_uci hF hb1 hb2 M) geR hys hys' a2 b2 hM.y1 hM.y2
  refine eqv_trans ?_ (eqv_trans rL eL)
  refine intI_congr_on hU uRr hM.y1 hM.y2 hM.y1 hM.y2 hyab fun q h0 h1 => ?_
  have hq' : Q.Le r.y1 (0 - q) ∧ Q.Le (0 - q) r.y2 :=
    ⟨Q.le_of_eqv_of_le hys (wsub_le h1), Q.le_of_le_of_eqv (wsub_le h0) hys'⟩
  have p1 : Eqv (vp xa r.y1 r.y2 (R.ofQ q)) ⟨R.ofQ xa, R.ofQ q⟩ := ⟨R.eqv_refl _, clamp_self h0 h1⟩
  have p2 : Eqv (vp xb r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (hf + -(⟨R.ofQ xa, R.ofQ q⟩ : Cx)) := by
    refine ⟨?_, ?_⟩
    · show R.Eqv (R.ofQ xb) (R.ofQ hfQ + -R.ofQ xa)
      exact R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hx)) (R.eqv_symm (rot_qeq hfQ xa))
    · show R.Eqv (R.clampQ r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (R.ofQ 0 + -R.ofQ q)
      exact R.eqv_trans (R.clampQ_respects _ _ (rot_qeq 0 q)) (R.eqv_trans (clamp_self hq'.1 hq'.2)
        (R.eqv_symm (rot_qeq 0 q)))
  exact mul_respects (hFe (eqv_trans (add_respects (eqv_refl _) (neg_respects p1)) (eqv_symm p2))) (eqv_refl _)

theorem lirot_alg (B R T L : Cx) : Eqv (T + L + -B + -R) (-(B + R + -T + -L)) :=
  CE.eqv [B, R, T, L] (e1 := .add (.add (.add (.var 2) (.var 3)) (.neg (.var 0))) (.neg (.var 1)))
    (e2 := .neg (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))))
    (fun v => by cering) (fun v => by cering)

include hFe hxs hxs' hys hys' in
/-- **The half-turn**: `∮_{∂r} F(1/2 − w) dw = −∮_{∂r} F(w) dw` on a rectangle symmetric about `1/4` and `ℝ`. -/
theorem rint_rot {ω' : Nat → Nat} (hFr : UCS r.In (fun w => F (hf + -w)) ω') :
    Eqv (rint (fun w => F (hf + -w)) r hFr hM) (-rint F r hF hM) := by
  have hT := rot_h hFe hxs hxs' hF hM hys' (Q.le_of_lt r.hy) (Q.le_refl _)
    (hp_uci hFr (Q.le_refl _) (Q.le_of_lt r.hy) M)
  have hB := rot_h hFe hxs hxs' hF hM hys (Q.le_refl _) (Q.le_of_lt r.hy)
    (hp_uci hFr (Q.le_of_lt r.hy) (Q.le_refl _) M)
  have hL := rot_v hFe hys hys' hF hM hxs (Q.le_refl _) (Q.le_of_lt r.hx)
    (vp_uci hFr (Q.le_of_lt r.hx) (Q.le_refl _) M)
  have hR := rot_v hFe hys hys' hF hM hxs' (Q.le_of_lt r.hx) (Q.le_refl _)
    (vp_uci hFr (Q.le_refl _) (Q.le_of_lt r.hx) M)
  unfold rint
  exact eqv_trans (add_respects (add_respects (add_respects hT hL) (neg_respects hB)) (neg_respects hR))
    (lirot_alg _ _ _ _)

end Rot

end Cx

end TDLean.Constructive
