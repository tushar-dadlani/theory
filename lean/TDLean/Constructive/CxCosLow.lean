/-
  TDLean.Constructive.CxCosLow -- **`cos y ≥ a/2` on `[−(π/2 − a), π/2 − a]`**.

  `cos y = sin(y + π/2)` and `sin ≥ a/2` on `[a, π − a]` (`R.sin_ge_mid`), with the certified `Cx.qpiL ≤ π/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFejerPrep
import TDLean.Constructive.CxPiCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

theorem R.cos_low {a : Q} (ha0 : Q.Le 0 a) (ha : Q.Le a qhalf) {y : R} (h1 : R.Le (R.ofQ (-(Cx.qpiL + -a))) y)
    (h2 : R.Le y (R.ofQ (Cx.qpiL + -a))) : R.Le (R.ofQ (a * qhalf)) (R.cos y) := by
  have pl := Cx.piHalf_ge_cert
  have hs : R.Eqv (R.sin (y + R.piHalf)) (R.cos y) :=
    R.eqv_trans (R.sin_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) R.cos_piHalf)
      (R.mul_respects (R.eqv_refl _) R.sin_piHalf)) (RE.eqv [R.sin y, R.cos y] (e1 := .add (.mul (.var 0) (.const 0))
        (.mul (.var 1) (.const 1))) (e2 := .var 1) fun v => by qr2))
  have t1 : R.Le (R.ofQ a) (y + R.piHalf) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const a) (e2 := .add (.const (-(Cx.qpiL + -a))) (.const Cx.qpiL)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.add_le_add h1 pl)
  have t2 : R.Le (y + R.piHalf) (R.pi + -R.ofQ a) := by
    refine R.le_trans (R.add_le_add h2 (R.le_refl _)) ?_
    show R.Le (R.ofQ (Cx.qpiL + -a) + R.piHalf) (R.piHalf + R.piHalf + -R.ofQ a)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .add (.const (Cx.qpiL + -a)) (.var 0))
      (e2 := .add (.add (.const Cx.qpiL) (.var 0)) (.neg (.const a))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.add_le_add (R.add_le_add pl (R.le_refl _)) (R.le_refl _))
  exact R.le_trans (R.sin_ge_mid ha0 ha t1 t2) (R.le_of_eqv hs)

end TDLean.Constructive
