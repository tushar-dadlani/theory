/-
  TDLean.Constructive.TrigId -- trigonometric identities from the addition formulas.

  * the double-angle formulas `sin 2x = 2 sin x cos x`, `cos 2x = cos² x − sin² x`, and, with
    `sin² + cos² = 1`, `cos 2x = 2cos² x − 1 = 1 − 2 sin² x`;
  * the subtraction formulas `cos (x − y) = cos x cos y + sin x sin y`,
    `sin (x − y) = sin x cos y − cos x sin y`, from `cos (−y) = cos y`, `sin (−y) = −sin y`.

  Each is `RE.eqv` (a ring identity checked on the readings) after the addition formula.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.MVI
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Double angles -/

/-- **`sin 2x = 2 sin x cos x`.** -/
theorem R.sin_two (x : R) : R.Eqv (R.sin (x + x)) (R.ofQ 2 * (R.sin x * R.cos x)) :=
  R.eqv_trans (R.sin_add x x) (RE.eqv [R.sin x, R.cos x]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
    (e2 := .mul (.const 2) (.mul (.var 0) (.var 1))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring)

/-- **`cos 2x = cos² x − sin² x`.** -/
theorem R.cos_two (x : R) :
    R.Eqv (R.cos (x + x)) (R.cos x * R.cos x + -(R.sin x * R.sin x)) :=
  R.cos_add x x

/-- **`cos 2x = 2 cos² x − 1`**, by `sin² x + cos² x = 1`. -/
theorem R.cos_two_cos (x : R) :
    R.Eqv (R.cos (x + x)) (R.ofQ 2 * (R.cos x * R.cos x) + -R.ofQ 1) := by
  refine R.eqv_trans (R.cos_two x) (R.eqv_trans (RE.eqv [R.sin x, R.cos x]
    (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
    (e2 := .add (.mul (.const 2) (.mul (.var 1) (.var 1)))
      (.neg (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring) ?_)
  exact R.add_respects (R.eqv_refl _) (R.neg_respects (R.pyth x))

/-- **`cos 2x = 1 − 2 sin² x`.** -/
theorem R.cos_two_sin (x : R) :
    R.Eqv (R.cos (x + x)) (R.ofQ 1 + -(R.ofQ 2 * (R.sin x * R.sin x))) := by
  refine R.eqv_trans (R.cos_two x) (R.eqv_trans (RE.eqv [R.sin x, R.cos x]
    (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.neg (.mul (.const 2) (.mul (.var 0) (.var 0))))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring) ?_)
  exact R.add_respects (R.pyth x) (R.eqv_refl _)

/-! ## Differences -/

/-- **`cos (x − y) = cos x cos y + sin x sin y`.** -/
theorem R.cos_sub (x y : R) :
    R.Eqv (R.cos (x + -y)) (R.cos x * R.cos y + R.sin x * R.sin y) := by
  refine R.eqv_trans (R.cos_add x (-y)) (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.cos_neg y))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.sin_neg y)))) ?_)
  exact RE.eqv [R.sin x, R.cos x, R.sin y, R.cos y]
    (e1 := .add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 0) (.neg (.var 2)))))
    (e2 := .add (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      Int.natCast_mul]; iring

/-- **`sin (x − y) = sin x cos y − cos x sin y`.** -/
theorem R.sin_sub (x y : R) :
    R.Eqv (R.sin (x + -y)) (R.sin x * R.cos y + -(R.cos x * R.sin y)) := by
  refine R.eqv_trans (R.sin_add x (-y)) (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.cos_neg y))
    (R.mul_respects (R.eqv_refl _) (R.sin_neg y))) ?_)
  exact RE.eqv [R.sin x, R.cos x, R.sin y, R.cos y]
    (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.neg (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2)))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      Int.natCast_mul]; iring

end TDLean.Constructive
