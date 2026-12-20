/-
  TDLean.PureReal.OneBridge -- **the three ones, threaded up the tower**.

  `TDLean.PureReal.One` has three versions of one: the axiom-free fraction `1`, the quotient point `QQ.one`
  (`Quot.sound`) and the proposition "is one" (`propext`). Through the R8 bridge (`TDLean.PureReal.Bridge`)
  each is carried to the constructive side:

  * **the fraction**: `toQ 1 ≈ 1`, then `toR (ofQ 1) ≈ R.ofQ 1` in the reals and `ofR (toR (ofQ 1)) ≈ 1` in `Cx`
    (`one_thread_R`, `one_thread_Cx`);
  * **the quotient point**: `QQ.toQQc : QQ → QQc` into the quotient of the constructive rationals sends
    `QQ.one` to the class of `1` and respects multiplication, so `2/2 = 1` and `1 · x = x` arrive as
    equalities there (`QQ.toQQc_one`, `QQ.toQQc_mul`, `QQ.two_halves_c`, `QQc.one_mul`);
  * **the proposition**: "`a` is one" on the axiom-free side *is* "`toQ a` is one" on the constructive side,
    for rationals and for reals (`isOne_thread`, `isOne_threadR`).

  The bridge itself brings `propext` (through `Int` lemmas), so here the guards pin each theorem's exact set
  within `{propext, Quot.sound}`; `Classical.choice` never appears.
-/
import TDLean.PureReal.One
import TDLean.PureReal.Bridge
import TDLean.Constructive.Complex

namespace TDLean.Constructive.PureBridge

/-! ### The fraction one -/

/-- **One in the reals**: the axiom-free real `1` goes to the constructive real `1`. -/
theorem one_thread_R : R.Eqv (toR (PureReal.R.ofQ 1)) (R.ofQ 1) :=
  R.eqv_trans (toR_ofQ 1) (R.ofQ_eqv toQ_one)

/-- **One in the complex numbers.** -/
theorem one_thread_Cx : Cx.Eqv (Cx.ofR (toR (PureReal.R.ofQ 1))) (Cx.ofR (R.ofQ 1)) :=
  ⟨one_thread_R, R.eqv_refl _⟩

/-! ### The quotient point -/

/-- The constructive rationals as a quotient. -/
def QQc : Type := Quot Q.Eqv

/-- The class of `1`. -/
def QQc.one : QQc := Quot.mk _ 1

/-- Multiplication on the constructive quotient. -/
def QQc.mul (x y : QQc) : QQc :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk Q.Eqv (a * b))
      (fun _ _ h => Quot.sound (Q.mul_respects (Q.eqv_refl a) h)) y)
    (fun a a' h => by
      induction y using Quot.ind
      exact Quot.sound (Q.mul_respects h (Q.eqv_refl _))) x

/-- **The bridge on the quotients**: well defined because `toQ` preserves `≈`. -/
def QQ.toQQc (x : PureReal.QQ) : QQc :=
  Quot.lift (fun a => Quot.mk Q.Eqv (toQ a)) (fun _ _ h => Quot.sound (qeqv_iff.mp h)) x

/-- **`QQ.one` goes to the class of `1`.** -/
theorem QQ.toQQc_one : QQ.toQQc PureReal.QQ.one = QQc.one := Quot.sound toQ_one

/-- **The bridge respects multiplication**, as an equality on the quotients. -/
theorem QQ.toQQc_mul (x y : PureReal.QQ) : QQ.toQQc (PureReal.QQ.mul x y) = QQc.mul (QQ.toQQc x) (QQ.toQQc y) := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound (toQ_mul _ _)

/-- **`2/2 = 1` arrives on the constructive side** as an equality. -/
theorem QQ.two_halves_c : QQ.toQQc (Quot.mk PureReal.Q.Eqv (PureReal.Q.frac 2 1)) = QQc.one := by
  rw [PureReal.QQ.two_halves]; exact QQ.toQQc_one

theorem cq_one_mul (a : Q) : Q.Eqv (1 * a) a := by
  unfold Q.Eqv; simp only [Q.mul_num, Q.mul_den]
  have h1 : Q.num 1 = 1 := rfl
  have h2 : Q.den 1 = 1 := rfl
  rw [h1, h2]; push_cast; iring

/-- **One is a left unit** on the constructive quotient. -/
theorem QQc.one_mul (x : QQc) : QQc.mul QQc.one x = x := by
  induction x using Quot.ind
  exact Quot.sound (cq_one_mul _)

/-- **The image of the unit law**: `1 · x = x` transported from `QQ` agrees with the law in `QQc`. -/
theorem QQ.one_mul_c (x : PureReal.QQ) : QQc.mul QQc.one (QQ.toQQc x) = QQ.toQQc x := by
  rw [← QQ.toQQc_one, ← QQ.toQQc_mul, PureReal.QQ.one_mul]

/-! ### The proposition "is one" -/

/-- **"is one" is the same proposition on both sides** (rationals). -/
theorem isOne_thread (a : PureReal.Q) : PureReal.Q.Eqv a 1 = Q.Eqv (toQ a) 1 :=
  propext ⟨fun h => Q.eqv_trans (qeqv_iff.mp h) toQ_one,
    fun h => qeqv_iff.mpr (Q.eqv_trans h (Q.eqv_symm toQ_one))⟩

/-- **"is one" is the same proposition on both sides** (reals). -/
theorem isOne_threadR (x : PureReal.R) : PureReal.R.Eqv x (PureReal.R.ofQ 1) = R.Eqv (toR x) (R.ofQ 1) :=
  propext ⟨fun h => R.eqv_trans (eqv_iffR.mp h) one_thread_R,
    fun h => eqv_iffR.mpr (R.eqv_trans h (R.eqv_symm one_thread_R))⟩

/-- **The three ones agree**: on the axiom-free side `1` is one (propositionally), and it threads to the
  constructive `1` in `Q`, `R`, `Cx` and the quotient. -/
theorem three_ones :
    Q.Eqv (toQ 1) 1 ∧ R.Eqv (toR (PureReal.R.ofQ 1)) (R.ofQ 1) ∧
      Cx.Eqv (Cx.ofR (toR (PureReal.R.ofQ 1))) (Cx.ofR (R.ofQ 1)) ∧ QQ.toQQc PureReal.QQ.one = QQc.one ∧
      (PureReal.Q.Eqv 1 1 = Q.Eqv (toQ 1) 1) :=
  ⟨toQ_one, one_thread_R, one_thread_Cx, QQ.toQQc_one, isOne_thread 1⟩

end TDLean.Constructive.PureBridge
