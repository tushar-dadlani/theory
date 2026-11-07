/-
  TDLean.PureReal.CArgSide308 -- **H155: the sides of a rectangle as paths with derivatives, with no axioms at all**
  (the parts of `TDLean.Constructive.CxArgPrin` the height-308 chain uses, besides those in H152).

  For `F` with derivative `F'` on a rectangle: a horizontal side `t ↦ F(t + iy)` has the derivative `F'`
  (`C.hp_derivI`), and a vertical side `t ↦ F(x + it)` has the derivative `iF'` (`C.vp_derivI`), both in the sense of
  `C.HasDerivI` (H153), ready for `C.exp_logderiv`.

  Guards: `TDLean/Audit/PureRealWave195.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindPtInt308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

section
variable {r : Rct} {F F' : C → C} {ω : Nat → Nat}
  (hF : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F' z) ω)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))

theorem norm_hstep (t t' : Q) :
    R.Eqv (n1 (ofR (R.ofQ t' + -R.ofQ t))) (R.abs (R.ofQ t' + -R.ofQ t)) := n1_ofR _

theorem step_small {t t' : Q} {w : Nat} (htt : Q.Le t t') (hΔ : Q.Le (t' + -t) (invSucc w)) :
    R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (invSucc w)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .add (.const t') (.neg (.const t)))
    (e2 := .const (t' + -t)) fun _ => Q.eqv_refl' _))) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg'
      (R.ofQ_le (Q.le_of_le_of_eqv (Q.sub_nonneg_of_le htt) (Q.eqv_refl' _))))) (R.ofQ_le hΔ))

include hF hFe in
/-- **A horizontal side** `t ↦ F(t + iy)` has the derivative `F'`. -/
theorem hp_derivI {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) :
    HasDerivI (fun t => F (hp y r.x1 r.x2 t)) (fun t => F' (hp y r.x1 r.x2 t)) r.x1 r.x2 ω := by
  intro k t t' hat htt htb hΔ
  have c1 := clamp_self hat (Q.le_trans htt htb)
  have c2 := clamp_self (Q.le_trans hat htt) htb
  have hz := hp_in r h1 h2 (R.ofQ t)
  have e : Eqv (hp y r.x1 r.x2 (R.ofQ t) + ofR (R.ofQ t' + -R.ofQ t)) (hp y r.x1 r.x2 (R.ofQ t')) :=
    ⟨R.eqv_trans (R.add_respects c1 (R.eqv_refl _)) (R.eqv_trans (RE.eqvQ [R.ofQ t, R.ofQ t']
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) (by decide +kernel)) (R.eqv_symm c2)),
     RE.eqvQ [R.ofQ y] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel)⟩
  have hzh := Rct.In_respects (eqv_symm e) (hp_in r h1 h2 (R.ofQ t'))
  have hn : R.Le (n1 (ofR (R.ofQ t' + -R.ofQ t))) (R.ofQ (invSucc (ω k))) :=
    R.le_of_eqv_of_le (norm_hstep t t') (step_small htt hΔ)
  have d := hF k _ _ hz hzh hn
  exact R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _))
    (eqv_refl _))) (R.le_trans d (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_hstep t t'))))

theorem vi_alg (D : C) (s : R) : Eqv (D * ⟨R.ofQ 0, s⟩) ((D * I) * ofR s) :=
  ⟨RE.eqvQ [D.re, D.im, s]
      (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.var 2))
        (.neg (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.const 0)))) (by decide +kernel),
    RE.eqvQ [D.re, D.im, s]
      (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.const 0)))
      (e2 := .add (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.const 0))
        (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.var 2))) (by decide +kernel)⟩

include hF hFe in
/-- **A vertical side** `t ↦ F(x + it)` has the derivative `iF'`. -/
theorem vp_derivI {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) :
    HasDerivI (fun t => F (vp x r.y1 r.y2 t)) (fun t => F' (vp x r.y1 r.y2 t) * I) r.y1 r.y2 ω := by
  intro k t t' hat htt htb hΔ
  have c1 := clamp_self hat (Q.le_trans htt htb)
  have c2 := clamp_self (Q.le_trans hat htt) htb
  have hz := vp_in r h1 h2 (R.ofQ t)
  have e : Eqv (vp x r.y1 r.y2 (R.ofQ t) + ⟨R.ofQ 0, R.ofQ t' + -R.ofQ t⟩) (vp x r.y1 r.y2 (R.ofQ t')) :=
    ⟨RE.eqvQ [R.ofQ x] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel),
     R.eqv_trans (R.add_respects c1 (R.eqv_refl _)) (R.eqv_trans (RE.eqvQ [R.ofQ t, R.ofQ t']
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) (by decide +kernel)) (R.eqv_symm c2))⟩
  have hzh := Rct.In_respects (eqv_symm e) (vp_in r h1 h2 (R.ofQ t'))
  have hnorm : R.Eqv (n1 (⟨R.ofQ 0, R.ofQ t' + -R.ofQ t⟩ : C)) (R.abs (R.ofQ t' + -R.ofQ t)) :=
    R.eqv_trans (R.add_respects (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0)
      fun _ => (show Q.Eqv (Q.abs 0) 0 by decide)) (R.eqv_refl _))
      (RE.eqvQ [R.abs (R.ofQ t' + -R.ofQ t)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel))
  have hn : R.Le (n1 (⟨R.ofQ 0, R.ofQ t' + -R.ofQ t⟩ : C)) (R.ofQ (invSucc (ω k))) :=
    R.le_of_eqv_of_le hnorm (step_small htt hΔ)
  have d := hF k _ _ hz hzh hn
  exact R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _))
    (neg_respects (eqv_symm (vi_alg _ _))))) (R.le_trans d (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hnorm)))

end

end C

end TDLean.PureReal
