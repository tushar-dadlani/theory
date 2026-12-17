/-
  TDLean.Constructive.CxCauchyEst -- **W421: the Cauchy estimate on a rectangle**.

  For `F` holomorphic on a rectangle `r` and a rational point `p` at distance `≥ 1/(E₀+1)` from each side:
  **`|F(p)| ≤ C · 2(E₀+1) · (width + height)`** whenever `|F| ≤ C` on the boundary (`Cx.cauchy_est_holo`), from the
  Cauchy integral formula (`Cx.rect_cif`) and `|1/(z − p)| ≤ 2(E₀+1)` on `∂r`. Not the sharp maximum principle,
  but its constant is harmless wherever a power of `T` is being estimated.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHSides
import TDLean.Constructive.CxJensen
import TDLean.Constructive.CxNewmanIdent
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem in_pbox_gen {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) {px py : Q}
    (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) : PBox px py (M + M) z :=
  ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_re_abs hM hz) (abs_negq_le hpx))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (M + M))) fun v => by qr2))),
   R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_im_abs hM hz) (abs_negq_le hpy))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (M + M))) fun v => by qr2)))⟩

/-- `|kern| ≤ 2(E₀+1)` at distance `1/(E₀+1)` from the pole. -/
theorem kern_side {px py : Q} {E0 : Nat} {z : Cx} (hfar : Far px py E0 z) :
    R.Le (norm (kern px py (E0 + 1) z)) (R.ofQ (mq (2 * (E0 + 1)))) := by
  have hd : R.Le (R.ofQ (invSucc E0)) (norm (z + -ctr px py)) := by
    rcases hfar with h | h
    · exact R.le_trans h (nrm_ge_re z (px, py))
    · exact R.le_trans h (nrm_ge_im z (px, py))
  refine R.le_trans (kern_far_q (invSucc_num_pos _) hfar hd) (R.ofQ_le (Q.le_of_eqv ?_))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (inv_invSucc_eqv E0)) ?_
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **The Cauchy estimate**: `|F(p)| ≤ C · 2(E₀+1) · (width + height)` from `|F| ≤ C` on `∂r`. -/
theorem cauchy_est_holo {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r : Rct} {M : Nat}
    (hM : r.Bd M) (hM1 : 1 ≤ M) (hH : HoloOn r.In (fun z _ => F z)) {px py : Q} {E0 : Nat}
    (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {C : R} (hC : R.Le (R.ofQ 0) C)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) C ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) C ∧
      R.Le (norm (F (vp r.x1 r.y1 r.y2 t))) C ∧ R.Le (norm (F (vp r.x2 r.y1 r.y2 t))) C) :
    R.Le (norm (F (ctr px py)))
      ((C * R.ofQ (mq (2 * (E0 + 1)))) * (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1)))) := by
  obtain ⟨G, ωd, BF, BG, hd, hb1, hb2⟩ := hH
  have hDe : ∀ {a b : Cx}, Eqv a b → r.In a → r.In b := fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb2
  have hbox : ∀ z, r.In z → PBox px py (M + M) z := fun z hz => in_pbox_gen hM hz hpx hpy
  have hK := ucs_mul hF ((kern_ucs px py (E0 + 1) (M + M)).mono hbox) (fun z hz => hb1 z hz)
    (fun z hz => kern_bd_box (hbox z hz))
  have c := rect_cif hFe hF hd hb1 hb2 hM1 hpx hpy r (fun _ h => h) hM hbox hx1 hx2 hy1 hy2 hK
  have hC0 : R.Le (R.ofQ 0) (C * R.ofQ (mq (2 * (E0 + 1)))) := R.mul_nonneg hC (R.ofQ_le (ofInt_nonneg _))
  have pt : ∀ {z : Cx}, Far px py E0 z → R.Le (norm (F z)) C →
      R.Le (norm (F z * kern px py (E0 + 1) z)) (C * R.ofQ (mq (2 * (E0 + 1)))) := fun hf h =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 h (kern_side hf) hC (norm_nonneg _))
  have bd := rint_bound_bd hK hM hC0 fun t =>
    ⟨pt (Or.inr (farHi (Q.le_of_lt hy1) (x := (hp r.y1 r.x1 r.x2 t).im) (R.le_refl _))) (hb t).1,
     pt (Or.inr (farLo (show Q.Le (py + invSucc E0) r.y2 from Q.le_of_lt hy2) (x := (hp r.y2 r.x1 r.x2 t).im)
        (R.le_refl _))) (hb t).2.1,
     pt (Or.inl (farHi (Q.le_of_lt hx1) (x := (vp r.x1 r.y1 r.y2 t).re) (R.le_refl _))) (hb t).2.2.1,
     pt (Or.inl (farLo (show Q.Le (px + invSucc E0) r.x2 from Q.le_of_lt hx2) (x := (vp r.x2 r.y1 r.y2 t).re)
        (R.le_refl _))) (hb t).2.2.2⟩
  have h4 : R.Le (R.ofQ 4 * norm (F (ctr px py)))
      (R.ofQ 4 * ((C * R.ofQ (mq (2 * (E0 + 1)))) * (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) :=
    R.le_trans (norm_c2pi _) (R.le_of_eqv_of_le (norm_respects (eqv_symm c)) bd)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (F (ctr px py))] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 3)) (.mul (.const 4) (.var 0))) fun v => by qrp))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h4) (R.le_of_eqv ?_))
  exact RE.eqv [(C * R.ofQ (mq (2 * (E0 + 1)))) * (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1)))]
    (e1 := .mul (.const (invSucc 3)) (.mul (.const 4) (.var 0))) (e2 := .var 0) fun v => by qrp

end Cx

end TDLean.Constructive
