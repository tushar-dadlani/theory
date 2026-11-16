/-
  TDLean.PureReal.CSideV308 -- **H304: the real part of the first moment along a vertical side, with no axioms at all** (the parts of `TDLean.Constructive.CxSideV` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave404.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideRe308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- `|F(x + it)|²` on the clamped vertical side. -/
abbrev sideKv (F : C → C) (r : Rct) (x : Q) (t : R) : R := normSq (F (vp x r.y1 r.y2 t))

/-- **`log |F(x + it)|`** on the clamped vertical side. -/
abbrev sideUv (F : C → C) (r : Rct) (x : Q) (c : Nat) (t : R) : R := R.ofQ C.qhalf * R.logC (c2i c) (sideKv F r x t)

theorem side_v_alg (ar ai fr fi I : R) :
    R.Eqv (R.ofQ C.qhalf * (I * (R.ofQ 2 * (ar * (fr * R.ofQ 0 + -(fi * R.ofQ 1)) + ai * (fr * R.ofQ 1 + fi * R.ofQ 0)))))
      (-(fr * -(ai * I) + fi * (ar * I))) :=
  RE.eqvQ [ar, ai, fr, fi, I]
      (e1 := .mul (.const C.qhalf) (.mul (.var 4) (.mul (.const 2) (.add
      (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 1)))))
      (.mul (.var 1) (.add (.mul (.var 2) (.const 1)) (.mul (.var 3) (.const 0))))))))
      (e2 := .neg (.add (.mul (.var 2) (.neg (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.mul (.var 0) (.var 4)))))
      (by decide +kernel)

theorem mul_inv_im (g a : C) (ap : Apart0 a) :
    R.Eqv ((g * invA a ap).im) (g.re * -(a.im * R.inv (normSq a) (normSqPB ap)) + g.im * (a.re * R.inv (normSq a) (normSqPB ap))) := by
  have e : (g * invA a ap).im = g.re * (a.re * R.ofQ 0 + -a.im * R.inv (normSq a) (normSqPB ap)) +
      g.im * (a.re * R.inv (normSq a) (normSqPB ap) + -(-a.im * R.ofQ 0)) := rfl
  rw [e]
  generalize R.inv (normSq a) (normSqPB ap) = I
  exact RE.eqvQ [g.re, g.im, a.re, a.im, I]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.neg (.var 3)) (.var 4))))
      (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.neg (.var 3)) (.const 0))))))
    (e2 := .add (.mul (.var 0) (.neg (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.mul (.var 2) (.var 4))))
    (by decide +kernel)

section Side
variable {r : Rct} {F F' : C → C} (hF : HoloR r F F') {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2)

include hx1 hx2 in
theorem sideKv_bd (t : R) : R.Le (R.abs (sideKv F r x t)) (R.ofQ (qn (hF.B * hF.B))) :=
  normSq_bd (hF.bF _ (vp_in r hx1 hx2 t))

include hF hx1 hx2 in
/-- **`log |F|` is uniformly continuous along the vertical side.** -/
theorem sideUv_ucOn {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (F (vp x r.y1 r.y2 t)))) (M : Nat) :
    R.UCOn (sideUv F r x c) M (fun k => hF.ωF (lgL hF.B c * (2 * hF.B) * (k + 1))) :=
  logAbsU_ucOn (g := fun t => F (vp x r.y1 r.y2 t)) hlow (fun t => hF.bF _ (vp_in r hx1 hx2 t))
    (fun k s s' h => hF.uF k _ _ (vp_in r hx1 hx2 s) (vp_in r hx1 hx2 s') (R.le_trans (n1_vp_sub _ _ _ s s') h)) M

include hF hx1 hx2 in
/-- **`(log |F(x + it)|)' = −Im(F'/F)`** at the rational points of `[y₁, y₂]`. -/
theorem sideUv_deriv {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (F (vp x r.y1 r.y2 t)))) :
    ∃ ω, R.HasDerivIQ (sideUv F r x c) (fun t => -(wF F F' (E' + 1) (vp x r.y1 r.y2 t)).im) r.y1 r.y2 ω := by
  have hd := vp_derivI hF.der hF.eF hx1 hx2
  have hcI : R.Le (n1 I) (R.ofQ (qn 1)) := norm_cI_le1
  have hK := normSq_derivIQ (B := hF.B) (B' := hF.B' * 1) hd (fun t _ _ => hF.bF _ (vp_in r hx1 hx2 _))
    (fun t _ _ => bd_mul (hF.bF' _ (vp_in r hx1 hx2 _)) hcI)
  have hlo : ∀ t, R.Le (R.ofQ (invSucc (c2i c))) (sideKv F r x t) := fun t => normSq_low (hlow t)
  have hGb : ∀ z, R.Le (R.abs z) (R.ofQ (qn (hF.B * hF.B + 1))) →
      R.Le (R.abs (R.invC (c2i c) z)) (R.ofQ (qn (c2i c + 1 + 2 * hF.B * (hF.B' * 1)))) := fun z _ =>
    R.le_trans (R.invC_bound _ z) (R.ofQ_le (diq_le_of (Nat.le_add_right _ _)))
  have hGK : ∀ t : Q, Q.Le r.y1 t → Q.Le t r.y2 →
      R.Le (R.abs (R.ofQ 2 * ((F (vp x r.y1 r.y2 (R.ofQ t))).re * (F' (vp x r.y1 r.y2 (R.ofQ t)) * I).re +
        (F (vp x r.y1 r.y2 (R.ofQ t))).im * (F' (vp x r.y1 r.y2 (R.ofQ t)) * I).im)))
        (R.ofQ (qn (c2i c + 1 + 2 * hF.B * (hF.B' * 1)))) := fun t _ _ => by
    have h02 : Q.Le 0 (2 : Q) := by unfold Q.Le; decide
    refine R.le_trans (R.abs_mul_le_of h02 (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le h02)))) ?_
    refine R.le_trans (R.mul_le_mul_ofQ h02 (R.le_trans (dot_le_B (hF.bF _ (vp_in r hx1 hx2 _)))
      (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (bd_mul (hF.bF' _ (vp_in r hx1 hx2 _)) hcI)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.mul (.const (qn hF.B)) (.const (qn (hF.B' * 1)))))
      (e2 := .const (qn (2 * hF.B * (hF.B' * 1)))) fun vv => by show Q.Eqv ((2) * ((qn hF.B) * (qn (hF.B' * 1)))) (qn (2 * hF.B * (hF.B' * 1))); generalize hF.B = B; generalize hF.B' * 1 = B'; pring)) (R.ofQ_le (diq_le_of (Nat.le_add_left _ _)))
  have hC := R.HasDerivIQ.comp_pos (R.log_hasDeriv (c2i c) (hF.B * hF.B + 1)) hK (fun a b h => R.logC_respects _ h)
    (fun t _ _ => hlo _) (fun t _ _ => R.le_trans (sideKv_bd hF hx1 hx2 _) (R.ofQ_le (diq_le_of (Nat.le_succ _)))) hGb hGK
    (Nat.le_add_left 1 _)
  refine ⟨_, R.HasDerivIQ.congr_fn hC.half fun t _ _ => ?_⟩
  have hI : R.Eqv (R.invC (c2i c) (normSq (F (vp x r.y1 r.y2 (R.ofQ t)))))
      (R.inv (normSq (F (vp x r.y1 r.y2 (R.ofQ t)))) (normSqPB (⟨c, hlow (R.ofQ t)⟩ : Apart0 (F (vp x r.y1 r.y2 (R.ofQ t)))))) :=
    R.inv_resp _ _ (R.clamp_eqv (hlo _))
  have hk := kern0_inv hE (hlow (R.ofQ t))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hI (R.eqv_refl _))) ?_
  refine R.eqv_trans (side_v_alg _ _ _ _ _) ?_
  refine R.eqv_trans (R.neg_respects (R.eqv_symm (mul_inv_im (F' (vp x r.y1 r.y2 (R.ofQ t))) (F (vp x r.y1 r.y2 (R.ofQ t)))
    ⟨c, hlow (R.ofQ t)⟩))) ?_
  have h2 : R.Eqv ((wF F F' (E' + 1) (vp x r.y1 r.y2 (R.ofQ t))).im)
      ((F' (vp x r.y1 r.y2 (R.ofQ t)) * invA (F (vp x r.y1 r.y2 (R.ofQ t))) ⟨c, hlow (R.ofQ t)⟩).im) :=
    (mul_respects (eqv_refl (F' (vp x r.y1 r.y2 (R.ofQ t)))) hk).2
  exact R.neg_respects (R.eqv_symm h2)

end Side

end C

end TDLean.PureReal
