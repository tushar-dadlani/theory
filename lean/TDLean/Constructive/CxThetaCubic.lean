/-
  TDLean.Constructive.CxThetaCubic -- **W280 (part 2a): the cubic remainder of a theta term**, for a
  second-order midpoint rule. For `Φ(x) = e^{vx − Ce^x}`, `y = x − m`, `c = Ce^m`, `a = v − c`:

      |Φ(x) − Φ(m) − aΦ(m)·y − (a² − c)Φ(m)·y²/2| ≤ |Φ(m)|·(A³δ³e^{Aδ}/6 + c δ³e^δ/6 + c δ³e^δ(A + |v| + c)/4)

  for `|y| ≤ δ`, `A = |v| + c e^δ` (`Cx.cub_rem`), with every quantity bounded by rationals supplied by
  the caller. The proof writes `Φ(x) = Φ(m)e^Δ`, `Δ = vy − c(e^y − 1)`, and splits the remainder as
  `(e^Δ − 1 − Δ − Δ²/2) − c(e^y − 1 − y − y²/2) − c(e^y − 1 − y)(Δ + ay)/2` (`Cx.th_cub_alg`, an identity
  generated componentwise by `scripts/cxre.py`); each part is bounded by the factorial remainder of
  `exp` (`Cx.exp_rem2`, `Cx.rexp_rem2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaEval
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Ring normalisation of a reflected identity, `invSucc` unfolded. -/
macro "qrc" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try (push_cast; iring)))

theorem ps2_alg (w : Cx) :
    Eqv ((ofR (R.ofQ 1) * ofR (R.ofQ 1) + ofR (R.ofQ 1) * (ofR (R.ofQ 1) * w)) +
        ofR (R.ofQ (invSucc 1)) * ((ofR (R.ofQ 1) * w) * w))
      (ofR (R.ofQ 1) + w + w * w * ofR (R.ofQ (invSucc 1))) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.const 1) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))))) (.add (.mul (.const (invSucc 1)) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))))))
      (e2 := (.add (.add (.const 1) (.var 0)) (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.const 0))))))
      fun v => by qrc,
    RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.const 1) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))) (.add (.mul (.const (invSucc 1)) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0)))) (.mul (.const 0) (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))))))
      (e2 := (.add (.add (.const 0) (.var 1)) (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.const 0)) (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.const (invSucc 1))))))
      fun v => by qrc⟩

/-- `|e^w − 1 − w − w²/2| ≤ |w|³ e^{|w|}/6`. -/
theorem exp_rem2 (w : Cx) :
    R.Le (norm (exp w + -(ofR (R.ofQ 1) + w + w * w * ofR (R.ofQ (invSucc 1)))))
      (R.ofQ (invSucc 5) * (norm w * norm w * norm w * R.exp (norm w))) := by
  have h := exp_remKs w 2
  have c0 : Eqv (ecoef 0) (ofR (R.ofQ 1)) := ofR_respects' (R.ofQ_eqv (by decide))
  have c1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := ofR_respects' (R.ofQ_eqv (by decide))
  have c2 : Eqv (ecoef 2) (ofR (R.ofQ (invSucc 1))) := ofR_respects' (R.ofQ_eqv (by decide))
  have e : Eqv (psumN ecoef w 2) (ofR (R.ofQ 1) + w + w * w * ofR (R.ofQ (invSucc 1))) := by
    show Eqv ((ecoef 0 * pow w 0 + ecoef 1 * (pow w 0 * w)) + ecoef 2 * ((pow w 0 * w) * w)) _
    exact eqv_trans (add_respects (add_respects (mul_respects c0 (eqv_refl _)) (mul_respects c1 (eqv_refl _)))
      (mul_respects c2 (eqv_refl _))) (ps2_alg w)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans h ?_)
  refine R.le_of_eqv (R.mul_respects (R.ofQ_eqv (by decide)) ?_)
  exact RE.eqv [norm w, R.exp (norm w)]
    (e1 := .mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 1))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)) fun v => by qrc

/-- Real form: `|e^h − 1 − h − h²/2| ≤ |h|³ e^{|h|}/6`. -/
theorem rexp_rem2 (h : R) :
    R.Le (R.abs (R.exp h + -(R.ofQ 1 + h + h * h * R.ofQ (invSucc 1))))
      (R.ofQ (invSucc 5) * (R.abs h * R.abs h * R.abs h * R.exp (R.abs h))) := by
  have r := exp_rem2 (ofR h)
  have e : Eqv (exp (ofR h) + -(ofR (R.ofQ 1) + ofR h + ofR h * ofR h * ofR (R.ofQ (invSucc 1))))
      (ofR (R.exp h + -(R.ofQ 1 + h + h * h * R.ofQ (invSucc 1)))) :=
    eqv_trans (add_respects (exp_ofR h) (eqv_refl _)) (⟨RE.eqv [R.exp h, h]
      (e1 := (.add (.var 0) (.neg (.add (.add (.const 1) (.var 1)) (.add (.mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))) (.const 0))))))))
      (e2 := (.add (.var 0) (.neg (.add (.add (.const 1) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.const (invSucc 1)))))))
      fun v => by qrc,
    RE.eqv [R.exp h, h]
      (e1 := (.add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.add (.mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))) (.const (invSucc 1))))))))
      (e2 := (.const 0))
      fun v => by qrc⟩)
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects e) (norm_ofR _))) (R.le_trans r (R.le_of_eqv ?_))
  have hn := norm_ofR h
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.mul_respects hn hn) hn) (R.exp_respects hn))

/-- **The algebra of the cubic remainder.** -/
theorem th_cub_alg (P X V : Cx) (c E y : R) :
    Eqv (P * X + -P + -(((V + -ofR c) * P) * ofR y) +
        -((((V + -ofR c) * (V + -ofR c) + -ofR c) * P) * ofR (y * y * R.ofQ (invSucc 1))))
      (P * ((X + -(ofR (R.ofQ 1) + (V * ofR y + -(ofR c * (ofR E + -ofR (R.ofQ 1)))) +
          (V * ofR y + -(ofR c * (ofR E + -ofR (R.ofQ 1)))) * (V * ofR y + -(ofR c * (ofR E + -ofR (R.ofQ 1)))) *
            ofR (R.ofQ (invSucc 1)))) +
        -(ofR c * (ofR E + -(ofR (R.ofQ 1) + ofR y + ofR (y * y * R.ofQ (invSucc 1))))) +
        -(ofR c * (ofR E + -(ofR (R.ofQ 1) + ofR y)) * ((V * ofR y + -(ofR c * (ofR E + -ofR (R.ofQ 1)))) +
          (V + -ofR c) * ofR y) * ofR (R.ofQ (invSucc 1))))) :=
  ⟨RE.eqv [(P).re, (P).im, (X).re, (X).im, (V).re, (V).im, c, E, y]
      (e1 := (.add (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 0))) (.neg (.add (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 0)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.var 1)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 1)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 0))) (.const 0)))))) (.neg (.add (.mul (.add (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 5) (.neg (.const 0)))))) (.neg (.var 6))) (.var 0)) (.neg (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 5) (.neg (.const 0)))) (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 4) (.neg (.var 6))))) (.neg (.const 0))) (.var 1)))) (.mul (.mul (.var 8) (.var 8)) (.const (invSucc 1)))) (.neg (.mul (.add (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 5) (.neg (.const 0)))))) (.neg (.var 6))) (.var 1)) (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 5) (.neg (.const 0)))) (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 4) (.neg (.var 6))))) (.neg (.const 0))) (.var 0))) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.add (.var 2) (.neg (.add (.add (.const 1) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))) (.add (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))) (.neg (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))) (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))))) (.const 0))))))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.add (.const 1) (.var 8)) (.mul (.mul (.var 8) (.var 8)) (.const (invSucc 1))))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.const 0))))))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0)))))) (.neg (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))) (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0))))))) (.const 0))))))) (.neg (.mul (.var 1) (.add (.add (.add (.var 3) (.neg (.add (.add (.const 0) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))) (.add (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))) (.neg (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))))) (.const 0)) (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))) (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))))) (.const (invSucc 1))))))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.add (.const 1) (.var 8)) (.mul (.mul (.var 8) (.var 8)) (.const (invSucc 1)))))))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0)))))) (.neg (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))))) (.const 0)) (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))) (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0))))))) (.const (invSucc 1))))))))))
      fun v => by qrc,
    RE.eqv [(P).re, (P).im, (X).re, (X).im, (V).re, (V).im, c, E, y]
      (e1 := (.add (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1))) (.neg (.add (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 0)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.var 1)))) (.const 0)) (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 1)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 0))) (.var 8))))) (.neg (.add (.mul (.add (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 5) (.neg (.const 0)))))) (.neg (.var 6))) (.var 0)) (.neg (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 5) (.neg (.const 0)))) (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 4) (.neg (.var 6))))) (.neg (.const 0))) (.var 1)))) (.const 0)) (.mul (.add (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 5) (.neg (.const 0)))))) (.neg (.var 6))) (.var 1)) (.mul (.add (.add (.mul (.add (.var 4) (.neg (.var 6))) (.add (.var 5) (.neg (.const 0)))) (.mul (.add (.var 5) (.neg (.const 0))) (.add (.var 4) (.neg (.var 6))))) (.neg (.const 0))) (.var 0))) (.mul (.mul (.var 8) (.var 8)) (.const (invSucc 1))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.add (.var 3) (.neg (.add (.add (.const 0) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))) (.add (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))) (.neg (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))))) (.const 0)) (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))) (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))))) (.const (invSucc 1))))))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.add (.const 1) (.var 8)) (.mul (.mul (.var 8) (.var 8)) (.const (invSucc 1)))))))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0)))))) (.neg (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))))) (.const 0)) (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))) (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0))))))) (.const (invSucc 1))))))) (.mul (.var 1) (.add (.add (.add (.var 2) (.neg (.add (.add (.const 1) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))) (.add (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))) (.neg (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1)))))))) (.mul (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))))) (.const 0))))))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.add (.const 1) (.var 8)) (.mul (.mul (.var 8) (.var 8)) (.const (invSucc 1))))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.const 0))))))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0)))))) (.neg (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.add (.mul (.var 6) (.add (.var 7) (.neg (.add (.const 1) (.var 8))))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))))) (.add (.add (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 8))) (.neg (.add (.mul (.var 6) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 7) (.neg (.const 1))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.const 0)) (.mul (.add (.var 5) (.neg (.const 0))) (.var 8))))) (.mul (.add (.mul (.var 6) (.add (.const 0) (.neg (.add (.const 0) (.const 0))))) (.mul (.const 0) (.add (.var 7) (.neg (.add (.const 1) (.var 8)))))) (.add (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.const 0)))) (.neg (.add (.mul (.var 6) (.add (.var 7) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.const 0))) (.const 0))))))) (.const 0)))))))))
      fun v => by qrc⟩

/-! ## Bounds with rational data -/

theorem normMulB {z w : Cx} {qz qw : Q} (hz : R.Le (norm z) (R.ofQ qz)) (hw : R.Le (norm w) (R.ofQ qw)) :
    R.Le (norm (z * w)) (R.ofQ (qz * qw)) :=
  R.le_trans (norm_mul_le _ _) (prod_hi hz hw (norm_nonneg _) (norm_nonneg _))

theorem normAddB {z w : Cx} {qz qw : Q} (hz : R.Le (norm z) (R.ofQ qz)) (hw : R.Le (norm w) (R.ofQ qw)) :
    R.Le (norm (z + w)) (R.ofQ (qz + qw)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz hw)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const qz) (.const qw)) (e2 := .const (qz + qw)) fun _ => Q.eqv_refl _)))

theorem normNegB {z : Cx} {qz : Q} (hz : R.Le (norm z) (R.ofQ qz)) : R.Le (norm (-z)) (R.ofQ qz) :=
  R.le_of_eqv_of_le (norm_neg _) hz

theorem cube_le_of {a : R} {q : Q} (h0 : R.Le (R.ofQ 0) a) (h : R.Le a (R.ofQ q)) :
    R.Le (a * a * a) (R.ofQ (q * q * q)) :=
  prod_hi (sq_le_of h0 h) h (R.mul_nonneg h0 h0) h0

/-- The cubic remainder constant. -/
abbrev cubK (δ Nv Ce Fm eδ eA : Q) : Q :=
  Fm * (invSucc 5 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ)) * eA +
    Ce * (invSucc 5 * (δ * δ * δ) * eδ) +
    Ce * (invSucc 1 * (δ * δ) * eδ) * ((Nv + Ce * eδ) * δ + (Nv + Ce) * δ) * invSucc 1)

/-- **The cubic remainder of `Φ(x) = e^{vx − Ce^x}`** at `m`, with rational data. -/
theorem cub_rem {v : Cx} {C : R} (hC : R.Le (R.ofQ 0) C) {x m : R} {δ Nv Ce Fm eδ eA : Q}
    (hh : R.Le (R.abs (x + -m)) (R.ofQ δ)) (hv : R.Le (norm v) (R.ofQ Nv))
    (hCe : R.Le (C * R.exp m) (R.ofQ Ce)) (hF : R.Le (norm (thPhi v C m)) (R.ofQ Fm))
    (heδ : R.Le (R.exp (R.ofQ δ)) (R.ofQ eδ)) (heA : R.Le (R.exp (R.ofQ ((Nv + Ce * eδ) * δ))) (R.ofQ eA)) :
    R.Le (norm (thPhi v C x + -thPhi v C m + -(((v + -ofR (C * R.exp m)) * thPhi v C m) * ofR (x + -m)) +
        -((((v + -ofR (C * R.exp m)) * (v + -ofR (C * R.exp m)) + -ofR (C * R.exp m)) * thPhi v C m) *
          ofR ((x + -m) * (x + -m) * R.ofQ (invSucc 1)))))
      (R.ofQ (cubK δ Nv Ce Fm eδ eA)) := by
  have hex : R.Eqv (R.exp x) (R.exp m * R.exp (x + -m)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [x, m] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by qr2)) (R.exp_add _ _)
  have eb := eqv_trans (add_respects (eqv_refl (v * ofR x)) (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl C) hex))))
    (delta_eqv v C x m)
  have eΦ := eqv_trans (exp_respects eb) (exp_add _ _)
  have eL := eqv_trans (add_respects (add_respects (add_respects eΦ (eqv_refl _)) (eqv_refl _)) (eqv_refl _))
    (th_cub_alg (thPhi v C m) _ v (C * R.exp m) (R.exp (x + -m)) (x + -m))
  -- the data
  have hCm0 : R.Le (R.ofQ 0) (C * R.exp m) := R.mul_nonneg hC (R.exp_nonneg _)
  have hCabs : R.Le (R.abs (C * R.exp m)) (R.ofQ Ce) := R.le_of_eqv_of_le (R.abs_of_nonneg hCm0) hCe
  have hh0 := R.abs_nonneg (x + -m)
  have heh : R.Le (R.exp (R.abs (x + -m))) (R.ofQ eδ) := R.le_trans (R.exp_mono hh) heδ
  have hδ0 : Q.Le 0 δ := R.ofQ_le_reflect (R.le_trans hh0 hh)
  have heδ0 : Q.Le 0 eδ := R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) heδ)
  have hNv0 : Q.Le 0 Nv := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hv)
  have hCe0 : Q.Le 0 Ce := R.ofQ_le_reflect (R.le_trans hCm0 hCe)
  have hA0 : Q.Le 0 ((Nv + Ce * eδ) * δ) := Q.mul_nonneg (Q.add_nonneg hNv0 (Q.mul_nonneg hCe0 heδ0)) hδ0
  have hy : R.Le (norm (ofR (x + -m))) (R.ofQ δ) := R.le_of_eqv_of_le (norm_ofR _) hh
  have hc : R.Le (norm (ofR (C * R.exp m))) (R.ofQ Ce) := R.le_of_eqv_of_le (norm_ofR _) hCabs
  -- `|E − 1| ≤ δ e^δ`
  have hE1 : R.Le (norm (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1))) (R.ofQ (δ * eδ)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (ofR_sub0 _)) (norm_ofR _)) (R.le_trans (rexp_rem0 _)
      (prod_hi hh heh hh0 (R.exp_nonneg _)))
  -- `|Δ| ≤ (Nv + Ce eδ) δ`
  have hΔ : R.Le (norm (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))))
      (R.ofQ ((Nv + Ce * eδ) * δ)) :=
    R.le_trans (normAddB (normMulB hv hy) (normNegB (normMulB hc hE1))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (Nv * δ)) (.const (Ce * (δ * eδ)))) (e2 := .const ((Nv + Ce * eδ) * δ))
      fun v => by qrc))
  -- `|e^Δ − 1 − Δ − Δ²/2| ≤ (Aδ)³ eA / 6`
  have hB1 := R.le_trans (exp_rem2 (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 5))
      (prod_hi (cube_le_of (norm_nonneg _) hΔ) (R.le_trans (R.exp_mono hΔ) heA)
        (R.mul_nonneg (R.mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (R.exp_nonneg _)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 5))
        (.const (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA)))
        (e2 := .const (invSucc 5 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ)) * eA))
        fun v => by qrc)))
  -- `|E − 1 − y − y²/2| ≤ δ³ eδ / 6`
  have hR2 : R.Le (norm (ofR (R.exp (x + -m)) + -(ofR (R.ofQ 1) + ofR (x + -m) + ofR ((x + -m) * (x + -m) * R.ofQ (invSucc 1)))))
      (R.ofQ (invSucc 5 * (δ * δ * δ) * eδ)) := by
    have e : Eqv (ofR (R.exp (x + -m)) + -(ofR (R.ofQ 1) + ofR (x + -m) + ofR ((x + -m) * (x + -m) * R.ofQ (invSucc 1))))
        (ofR (R.exp (x + -m) + -(R.ofQ 1 + (x + -m) + (x + -m) * (x + -m) * R.ofQ (invSucc 1)))) :=
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.add (.add (.const 0) (.const 0)) (.const 0))))
        (e2 := .const 0) fun v => by qr2⟩
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_ofR _)) (R.le_trans (rexp_rem2 _) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 5))
      (prod_hi (cube_le_of hh0 hh) heh (R.mul_nonneg (R.mul_nonneg hh0 hh0) hh0) (R.exp_nonneg _))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc 5)) (.const (δ * δ * δ * eδ)))
      (e2 := .const (invSucc 5 * (δ * δ * δ) * eδ)) fun v => by qrc
  -- `|E − 1 − y| ≤ δ² eδ / 2`
  have hR1 : R.Le (norm (ofR (R.exp (x + -m)) + -(ofR (R.ofQ 1) + ofR (x + -m)))) (R.ofQ (invSucc 1 * (δ * δ) * eδ)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects (ofR_sub1 _ _)) (norm_ofR _)) (R.le_trans (rexp_rem1 _) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
      (prod_hi (sq_le_of hh0 hh) heh (R.mul_nonneg hh0 hh0) (R.exp_nonneg _))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (δ * δ * eδ)))
      (e2 := .const (invSucc 1 * (δ * δ) * eδ)) fun v => by qrc
  -- `|v − c| ≤ Nv + Ce`, `|Δ + (v − c)y| ≤ Aδ + (Nv + Ce)δ`
  have ha : R.Le (norm (v + -ofR (C * R.exp m))) (R.ofQ (Nv + Ce)) := normAddB hv (normNegB hc)
  have hD : R.Le (norm (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1))) +
      (v + -ofR (C * R.exp m)) * ofR (x + -m))) (R.ofQ ((Nv + Ce * eδ) * δ + (Nv + Ce) * δ)) :=
    normAddB hΔ (normMulB ha hy)
  have hhalf : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))) (R.le_refl _)
  have hB2 := normMulB hc hR2
  have hB3 := normMulB (normMulB (normMulB hc hR1) hD) hhalf
  -- assemble
  refine R.le_of_eqv_of_le (norm_respects eL) (R.le_trans (normMulB hF (normAddB (normAddB hB1 (normNegB hB2))
    (normNegB hB3))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (Fm * (invSucc 5 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ)) * eA +
      Ce * (invSucc 5 * (δ * δ * δ) * eδ) +
      Ce * (invSucc 1 * (δ * δ) * eδ) * ((Nv + Ce * eδ) * δ + (Nv + Ce) * δ) * invSucc 1)))
    (e2 := .const (cubK δ Nv Ce Fm eδ eA)) fun _ => Q.eqv_refl _

end Cx

end TDLean.Constructive
