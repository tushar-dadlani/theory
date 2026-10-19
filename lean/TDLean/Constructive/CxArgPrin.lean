/-
  TDLean.Constructive.CxArgPrin -- **the argument principle for rectangles, integrality**:
  for `F` holomorphic on a rectangle with `|F|` bounded below, `∮_{∂r} F'/F = 2πin` for an
  integer `n` (`Cx.arg_int`): each side is a path `γ = F ∘ side`, `e^{∫ γ'/γ} = γ(end)/γ(start)`
  (`Cx.exp_logderiv`), the corner values telescope to `e^{∮ F'/F} = 1`, and `Cx.exp_one_int`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindInt

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {r : Rct} {F F' : Cx → Cx} {ω : Nat → Nat}
  (hF : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F' z) ω)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))

theorem norm_hstep (t t' : Q) :
    R.Eqv (norm (ofR (R.ofQ t' + -R.ofQ t))) (R.abs (R.ofQ t' + -R.ofQ t)) := norm_ofR _

include hF hFe in
/-- **A horizontal side** `t ↦ F(t + iy)` has the derivative `F'`. -/
theorem hp_derivI {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) :
    HasDerivI (fun t => F (hp y r.x1 r.x2 t)) (fun t => F' (hp y r.x1 r.x2 t)) r.x1 r.x2 ω := by
  intro k t t' hat htt htb hΔ
  have c1 := clamp_self hat (Q.le_trans htt htb)
  have c2 := clamp_self (Q.le_trans hat htt) htb
  have hz := hp_in r h1 h2 (R.ofQ t)
  have e : Eqv (hp y r.x1 r.x2 (R.ofQ t) + ofR (R.ofQ t' + -R.ofQ t)) (hp y r.x1 r.x2 (R.ofQ t')) :=
    ⟨R.eqv_trans (R.add_respects c1 (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.ofQ t, R.ofQ t']
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring) (R.eqv_symm c2)),
     RE.eqv [] (e1 := .add (.const y) (.const 0)) (e2 := .const y) fun v => by qr2⟩
  have hzh := r.In_respects (eqv_symm e) (hp_in r h1 h2 (R.ofQ t'))
  have hn : R.Le (norm (ofR (R.ofQ t' + -R.ofQ t))) (R.ofQ (invSucc (ω k))) :=
    R.le_of_eqv_of_le (norm_hstep t t') (R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm (ofQ_sub _ _))))
      (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (Q.sub_nonneg' htt)))) (R.ofQ_le hΔ)))
  have d := hF k _ _ hz hzh hn
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _))
    (eqv_refl _))) (R.le_trans d (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_hstep t t'))))


theorem vi_alg (D : Cx) (s : R) : Eqv (D * ⟨R.ofQ 0, s⟩) ((D * cI) * ofR s) :=
  ⟨RE.eqv [D.re, D.im, s]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.var 2)))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.const 0))))) fun v => by qringc,
    RE.eqv [D.re, D.im, s]
      (e1 := (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.const 0))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.const 0)) (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.var 2)))) fun v => by qringc⟩

include hF hFe in
/-- **A vertical side** `t ↦ F(x + it)` has the derivative `iF'`. -/
theorem vp_derivI {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) :
    HasDerivI (fun t => F (vp x r.y1 r.y2 t)) (fun t => F' (vp x r.y1 r.y2 t) * cI) r.y1 r.y2 ω := by
  intro k t t' hat htt htb hΔ
  have c1 := clamp_self hat (Q.le_trans htt htb)
  have c2 := clamp_self (Q.le_trans hat htt) htb
  have hz := vp_in r h1 h2 (R.ofQ t)
  have e : Eqv (vp x r.y1 r.y2 (R.ofQ t) + ⟨R.ofQ 0, R.ofQ t' + -R.ofQ t⟩) (vp x r.y1 r.y2 (R.ofQ t')) :=
    ⟨RE.eqv [] (e1 := .add (.const x) (.const 0)) (e2 := .const x) fun v => by qr2,
     R.eqv_trans (R.add_respects c1 (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.ofQ t, R.ofQ t']
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring) (R.eqv_symm c2))⟩
  have hzh := Rct.In_respects (eqv_symm e) (vp_in r h1 h2 (R.ofQ t'))
  have hnorm : R.Eqv (norm (⟨R.ofQ 0, R.ofQ t' + -R.ofQ t⟩ : Cx)) (R.abs (R.ofQ t' + -R.ofQ t)) :=
    R.eqv_trans (R.add_respects R.abs_zero_eqv (R.eqv_refl _)) (RE.eqv [R.abs (R.ofQ t' + -R.ofQ t)]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc)
  have hn : R.Le (norm (⟨R.ofQ 0, R.ofQ t' + -R.ofQ t⟩ : Cx)) (R.ofQ (invSucc (ω k))) :=
    R.le_of_eqv_of_le hnorm (R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm (ofQ_sub _ _))))
      (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (Q.sub_nonneg' htt)))) (R.ofQ_le hΔ)))
  have d := hF k _ _ hz hzh hn
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _))
    (neg_respects (eqv_symm (vi_alg _ _))))) (R.le_trans d (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hnorm)))

end

/-- **The corners telescope**: `e^{I_b + I_r − I_t − I_l} P = P`. -/
theorem tele4 {Ib Ir It Il P P2 P3 P4 : Cx} (hb : Eqv (exp Ib * P) P2) (hr : Eqv (exp Ir * P2) P3)
    (ht : Eqv (exp It * P4) P3) (hl : Eqv (exp Il * P) P4) :
    Eqv (exp (Ib + Ir + -It + -Il) * P) P := by
  have e1 : Eqv (exp (Ib + Ir + -It + -Il)) (exp (-Il) * (exp (-It) * (exp Ir * exp Ib))) :=
    eqv_trans (exp_add _ _) (eqv_trans (mul_respects (eqv_trans (exp_add _ _) (mul_respects
      (eqv_trans (exp_add _ _) (mul_comm' _ _)) (eqv_refl _))) (eqv_refl _)) (eqv_trans (mul_comm' _ _)
        (mul_respects (eqv_refl _) (mul_comm' _ _))))
  have a1 : Eqv ((exp Ir * exp Ib) * P) P3 :=
    eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) hb) hr)
  have a2 : Eqv (exp (-It) * P3) P4 :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm ht)) (expneg_cancel _ _)
  have a3 : Eqv (exp (-Il) * P4) P :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm hl)) (expneg_cancel _ _)
  refine eqv_trans (mul_respects e1 (eqv_refl _)) ?_
  refine eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_assoc _ _ _)) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) a1)) (eqv_trans
    (mul_respects (eqv_refl _) a2) a3)

theorem cancel_apart {E P : Cx} (a : Apart0 P) (h : Eqv (E * P) P) : Eqv E (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (mul_inv P a)))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects h (eqv_refl _)) (mul_inv P a))))

theorem vp_resp (x a b : Q) {s t : R} (h : R.Eqv s t) : Eqv (vp x a b s) (vp x a b t) :=
  ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩

theorem hp_resp (y a b : Q) {s t : R} (h : R.Eqv s t) : Eqv (hp y a b s) (hp y a b t) :=
  ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩

theorem ci_alg (D I : Cx) : Eqv ((D * I) * cI) ((D * cI) * I) :=
  ⟨RE.eqv [D.re, D.im, I.re, I.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.const 0)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.const 1)))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.var 3))))) fun v => by qringc,
    RE.eqv [D.re, D.im, I.re, I.im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.const 1)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.const 0))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.var 3)) (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.var 2)))) fun v => by qringc⟩

section
variable {r : Rct} {F F' : Cx → Cx} {ω ωG : Nat → Nat} {c B B' M : Nat}
  (hF : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F' z) ω)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hlow : ∀ z, R.Le (R.ofQ (invSucc c)) (norm (F z)))
  (hB : ∀ z, R.Le (norm (F z)) (R.ofQ (mq B))) (hB' : ∀ z, R.Le (norm (F' z)) (R.ofQ (mq B')))
  (hG : UCS r.In (fun z => F' z * inv (F z) ⟨c, hlow z⟩) ωG) (hM : r.Bd M) (hM1 : 1 ≤ M)

include hFe hF'e in
theorem G_resp {a b : Cx} (e : Eqv a b) :
    Eqv (F' a * inv (F a) ⟨c, hlow a⟩) (F' b * inv (F b) ⟨c, hlow b⟩) :=
  mul_respects (hF'e e) (inv_resp (hFe e) _ _)

include hF hFe hF'e hB hB' hM1 in
theorem aside_h {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) :
    Eqv (exp (intI (fun t => F' (hp y r.x1 r.x2 t) * inv (F (hp y r.x1 r.x2 t)) ⟨c, hlow _⟩)
      (hp_uci hG h1 h2 M) hM.x1 hM.x2) * F (hp y r.x1 r.x2 (R.ofQ r.x1)))
      (F (hp y r.x1 r.x2 (R.ofQ r.x2))) :=
  exp_logderiv (γ := fun t => F (hp y r.x1 r.x2 t)) (γ' := fun t => F' (hp y r.x1 r.x2 t)) (c := c)
    (B := B) (B' := B') (hp_derivI hF hFe h1 h2) (fun _ _ h => hFe ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩)
    (fun t => hlow _) (fun t => hB _) (fun t => hB' _) (hp_uci hG h1 h2 M)
    (fun _ _ h => G_resp hFe hF'e hlow ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩) r.hx hM.x1 hM.x2 hM1

include hF hFe hF'e hB hB' hM1 in
theorem aside_v {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) :
    Eqv (exp (intI (fun t => F' (vp x r.y1 r.y2 t) * inv (F (vp x r.y1 r.y2 t)) ⟨c, hlow _⟩ * cI)
      (vp_uci hG h1 h2 M) hM.y1 hM.y2) * F (vp x r.y1 r.y2 (R.ofQ r.y1)))
      (F (vp x r.y1 r.y2 (R.ofQ r.y2))) := by
  have hu := uci_congr (vp_uci hG h1 h2 M) fun t => ci_alg (F' (vp x r.y1 r.y2 t)) (inv (F (vp x r.y1 r.y2 t)) ⟨c, hlow _⟩)
  have hB'' : ∀ t, R.Le (norm (F' (vp x r.y1 r.y2 t) * cI)) (R.ofQ (mq B')) := fun t =>
    R.le_trans (norm_mul_cI _) (hB' _)
  have hd' : HasDerivI (fun t => F (vp x r.y1 r.y2 t)) (fun t => F' (vp x r.y1 r.y2 t) * cI) r.y1 r.y2 ω :=
    vp_derivI hF hFe h1 h2
  have hγe : ∀ a b : R, R.Eqv a b → Eqv (F (vp x r.y1 r.y2 a)) (F (vp x r.y1 r.y2 b)) := fun _ _ h =>
    hFe ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩
  have hl : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (vp x r.y1 r.y2 t))) := fun t => hlow _
  have hge : ∀ a b : R, R.Eqv a b → Eqv ((F' (vp x r.y1 r.y2 a) * cI) * inv (F (vp x r.y1 r.y2 a)) ⟨c, hl a⟩)
      ((F' (vp x r.y1 r.y2 b) * cI) * inv (F (vp x r.y1 r.y2 b)) ⟨c, hl b⟩) := fun a b h => by
    have e := vp_resp x r.y1 r.y2 h
    exact mul_respects (mul_respects (hF'e e) (eqv_refl cI)) (inv_resp (hFe e) _ _)
  have e := exp_logderiv hd' hγe hl (fun t => hB _) hB'' hu hge r.hy hM.y1 hM.y2 hM1
  exact eqv_trans (mul_respects (exp_respects (intI_congr _ _ _ _ _ _ fun t =>
    ci_alg (F' (vp x r.y1 r.y2 t)) (inv (F (vp x r.y1 r.y2 t)) ⟨c, hlow _⟩))) (eqv_refl _)) e


theorem corner (r : Rct) {x y : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) (hy1 : Q.Le r.y1 y)
    (hy2 : Q.Le y r.y2) : Eqv (hp y r.x1 r.x2 (R.ofQ x)) (vp x r.y1 r.y2 (R.ofQ y)) :=
  ⟨clamp_self hx1 hx2, R.eqv_symm (clamp_self hy1 hy2)⟩

include hF hFe hF'e hB hB' hM1 in
/-- **The argument principle, integrality**: `∮_{∂r} F'/F = 2πin` for an integer `n`. -/
theorem arg_int : ∃ n : Int, Eqv (rint (fun z => F' z * inv (F z) ⟨c, hlow z⟩) r hG hM)
    (c2pi * ofR (R.ofQ (ofInt n))) := by
  have lx := Q.le_of_lt r.hx
  have ly := Q.le_of_lt r.hy
  have Sb := aside_h hF hFe hF'e hlow hB hB' hG hM hM1 (Q.le_refl r.y1) ly
  have St := aside_h hF hFe hF'e hlow hB hB' hG hM hM1 ly (Q.le_refl r.y2)
  have Sr := aside_v hF hFe hF'e hlow hB hB' hG hM hM1 lx (Q.le_refl r.x2)
  have Sl := aside_v hF hFe hF'e hlow hB hB' hG hM hM1 (Q.le_refl r.x1) lx
  have c21 := hFe (corner r lx (Q.le_refl _) (Q.le_refl _) ly)
  have c22 := hFe (corner r lx (Q.le_refl _) ly (Q.le_refl _))
  have c11 := hFe (corner r (Q.le_refl _) lx (Q.le_refl _) ly)
  have c12 := hFe (corner r (Q.le_refl _) lx ly (Q.le_refl _))
  have T := tele4 Sb (eqv_trans (mul_respects (eqv_refl _) c21) Sr) (eqv_trans St c22)
    (eqv_trans (mul_respects (eqv_refl _) c11) (eqv_trans Sl (eqv_symm c12)))
  exact exp_one_int (cancel_apart ⟨c, hlow _⟩ T)


include hF hFe hF'e hB hB' hM1 in
/-- **No zeros, no winding**: if `F'` is differentiable on the rectangle too, `∮_{∂r} F'/F = 0`. -/
theorem arg_zero {F'' : Cx → Cx} {ω2 : Nat → Nat} {B'' : Nat}
    (hD2 : HasDerivOnD r.In (fun z _ => F' z) (fun z _ => F'' z) ω2)
    (hB'' : ∀ z, R.Le (norm (F'' z)) (R.ofQ (mq B''))) :
    Eqv (rint (fun z => F' z * inv (F z) ⟨c, hlow z⟩) r hG hM) (ofR (R.ofQ 0)) := by
  have hI := invD (D := r.In) hF (fun z _ => hB' z) (fun z _ => hlow z)
  have b1 : ∀ z (_ : r.In z), R.Le (norm (inv (F z) ⟨c, hlow z⟩)) (R.ofQ (mq (2 * (c + 1)))) :=
    fun z _ => norm_inv_le (F z) ⟨c, hlow z⟩
  have b2 : ∀ z (_ : r.In z), R.Le (norm (-(F' z * (inv (F z) ⟨c, hlow z⟩ * inv (F z) ⟨c, hlow z⟩))))
      (R.ofQ (mq (B' * (2 * (c + 1) * (2 * (c + 1)))))) := fun z _ =>
    bd_neg (bd_mul (hB' z) (bd_mul (norm_inv_le (F z) ⟨c, hlow z⟩) (norm_inv_le (F z) ⟨c, hlow z⟩)))
  have hP := mulD (BF := B') (BF' := B'') (BG := 2 * (c + 1)) (BG' := B' * (2 * (c + 1) * (2 * (c + 1))))
    hD2 hI (fun z _ => hB' z) (fun z _ => hB'' z) b1 b2
  exact eqv_trans (rint_congr _ _ _ _ fun _ _ => eqv_refl _)
    (rect_cauchy (F := fun z => F' z * inv (F z) ⟨c, hlow z⟩) (fun e => G_resp hFe hF'e hlow e) hG hP hM1 r
      (fun _ h => h) hM)

end

end Cx

end TDLean.Constructive
