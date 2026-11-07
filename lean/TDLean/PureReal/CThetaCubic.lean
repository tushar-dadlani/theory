/-
  TDLean.PureReal.CThetaCubic -- **H119: the second-order exponential remainder and rational norm bounds, with no axioms
  at all** (the parts of `TDLean.Constructive.CxThetaCubic` the RH chain uses): `|e^w − 1 − w − w²/2| ≤ |w|³e^{|w|}/6`
  (`C.exp_rem2`) and its real form (`C.rexp_rem2`), and the rational bounds of `|z·w|`, `|z + w|`, `|−z|`
  (`C.normMulB`, `C.normAddB`, `C.normNegB`). The cubic remainder `Cx.cub_rem` itself is not on the RH chain.

  Guards: `TDLean/Audit/PureRealWave159.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaEval

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def ps2L : CE := .add (.add (.mul (.ofQ 1) (.ofQ 1)) (.mul (.ofQ 1) (.mul (.ofQ 1) (.var 0))))
  (.mul (.ofQ (invSucc 1)) (.mul (.mul (.ofQ 1) (.var 0)) (.var 0)))
def ps2R : CE := .add (.add (.ofQ 1) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.ofQ (invSucc 1)))

theorem ps2_alg (w : C) :
    Eqv ((ofR (R.ofQ 1) * ofR (R.ofQ 1) + ofR (R.ofQ 1) * (ofR (R.ofQ 1) * w)) +
        ofR (R.ofQ (invSucc 1)) * ((ofR (R.ofQ 1) * w) * w))
      (ofR (R.ofQ 1) + w + w * w * ofR (R.ofQ (invSucc 1))) := by
  have e : Eqv (ps2L.toC [w]) (ps2R.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem er2_alg (a b : Q) : Q.Eqv (1 * a * a * a * b) (a * a * a * b) := by pring

/-- `|e^w − 1 − w − w²/2| ≤ |w|³ e^{|w|}/6`. -/
theorem exp_rem2 (w : C) :
    R.Le (n1 (cexp w + -(ofR (R.ofQ 1) + w + w * w * ofR (R.ofQ (invSucc 1)))))
      (R.ofQ (invSucc 5) * (n1 w * n1 w * n1 w * R.exp (n1 w))) := by
  have h := exp_remKs w 2
  have c0 : Eqv (ecoef 0) (ofR (R.ofQ 1)) := ofR_respects' (R.ofQ_eqv (show Q.Eqv (tm (qn 1) 0) 1 by decide))
  have c1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := ofR_respects' (R.ofQ_eqv (show Q.Eqv (tm (qn 1) 1) 1 by decide))
  have c2 : Eqv (ecoef 2) (ofR (R.ofQ (invSucc 1))) :=
    ofR_respects' (R.ofQ_eqv (show Q.Eqv (tm (qn 1) 2) (invSucc 1) by decide))
  have e : Eqv (psumN ecoef w 2) (ofR (R.ofQ 1) + w + w * w * ofR (R.ofQ (invSucc 1))) := by
    show Eqv ((ecoef 0 * pow w 0 + ecoef 1 * (pow w 0 * w)) + ecoef 2 * ((pow w 0 * w) * w)) _
    exact eqv_trans (add_respects (add_respects (mul_respects c0 (eqv_refl _)) (mul_respects c1 (eqv_refl _)))
      (mul_respects c2 (eqv_refl _))) (ps2_alg w)
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans h ?_)
  refine R.le_of_eqv ?_
  show R.Eqv (R.ofQ (tm (qn 1) 3) * (R.ofQ 1 * n1 w * n1 w * n1 w * R.exp (n1 w))) _
  refine R.mul_respects (R.ofQ_eqv (show Q.Eqv (tm (qn 1) 3) (invSucc 5) by decide)) ?_
  exact RE.eqv [n1 w, R.exp (n1 w)]
    (e1 := .mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 1))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)) fun v => er2_alg (v 0) (v 1)

theorem rr2_re (E h : Q) :
    Q.Eqv (E + -(1 + h + ((h * h + -(0 * 0)) * invSucc 1 + -((h * 0 + 0 * h) * 0))))
      (E + -(1 + h + h * h * invSucc 1)) := by pring

theorem rr2_im (h : Q) :
    Q.Eqv (0 + -(0 + 0 + ((h * h + -(0 * 0)) * 0 + (h * 0 + 0 * h) * invSucc 1))) 0 := by pring

theorem ofR_sub2 (E h : R) :
    Eqv (ofR E + -(ofR (R.ofQ 1) + ofR h + ofR h * ofR h * ofR (R.ofQ (invSucc 1))))
      (ofR (E + -(R.ofQ 1 + h + h * h * R.ofQ (invSucc 1)))) :=
  ⟨RE.eqv [E, h]
      (e1 := .add (.var 0) (.neg (.add (.add (.const 1) (.var 1)) (.add (.mul (.add (.mul (.var 1) (.var 1))
        (.neg (.mul (.const 0) (.const 0)))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.var 1) (.const 0))
          (.mul (.const 0) (.var 1))) (.const 0)))))))
      (e2 := .add (.var 0) (.neg (.add (.add (.const 1) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.const (invSucc 1))))))
      fun v => rr2_re (v 0) (v 1),
    RE.eqv [E, h]
      (e1 := .add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.add (.mul (.add (.mul (.var 1) (.var 1))
        (.neg (.mul (.const 0) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))
          (.const (invSucc 1)))))))
      (e2 := .const 0) fun v => rr2_im (v 1)⟩

/-- Real form: `|e^h − 1 − h − h²/2| ≤ |h|³ e^{|h|}/6`. -/
theorem rexp_rem2 (h : R) :
    R.Le (R.abs (R.exp h + -(R.ofQ 1 + h + h * h * R.ofQ (invSucc 1))))
      (R.ofQ (invSucc 5) * (R.abs h * R.abs h * R.abs h * R.exp (R.abs h))) := by
  have r := exp_rem2 (ofR h)
  have e : Eqv (cexp (ofR h) + -(ofR (R.ofQ 1) + ofR h + ofR h * ofR h * ofR (R.ofQ (invSucc 1))))
      (ofR (R.exp h + -(R.ofQ 1 + h + h * h * R.ofQ (invSucc 1)))) :=
    eqv_trans (add_respects (cexp_ofR h) (eqv_refl _)) (ofR_sub2 _ _)
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (n1_respects e) (n1_ofR _))) (R.le_trans r (R.le_of_eqv ?_))
  have hn := n1_ofR h
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.mul_respects hn hn) hn) (R.exp_respects hn))

theorem normMulB {z w : C} {qz qw : Q} (hz : R.Le (n1 z) (R.ofQ qz)) (hw : R.Le (n1 w) (R.ofQ qw)) :
    R.Le (n1 (z * w)) (R.ofQ (qz * qw)) :=
  R.le_trans (n1_mul_le _ _) (prod_hi hz hw (n1_nonneg _) (n1_nonneg _))

theorem normAddB {z w : C} {qz qw : Q} (hz : R.Le (n1 z) (R.ofQ qz)) (hw : R.Le (n1 w) (R.ofQ qw)) :
    R.Le (n1 (z + w)) (R.ofQ (qz + qw)) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hz hw)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const qz) (.const qw)) (e2 := .const (qz + qw)) fun _ => Q.eqv_refl' _)))

theorem normNegB {z : C} {qz : Q} (hz : R.Le (n1 z) (R.ofQ qz)) : R.Le (n1 (-z)) (R.ofQ qz) :=
  R.le_of_eqv_of_le (n1_neg _) hz

end C

end TDLean.PureReal
