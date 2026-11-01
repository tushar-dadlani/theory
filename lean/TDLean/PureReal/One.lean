/-
  TDLean.PureReal.One -- **three definitions of one, each with an exact axiom set**.

  * **Axiom-free**: the fraction `1` of `TDLean.PureReal.Q`, with `Q.one_mul : 1 · a ≈ a` (no axioms).
  * **`Quot.sound` only**: `QQ.one`, the class of `1` in the quotient `QQ = Q/≈`. Here `2/2 = 1` and `1 · x = x`
    hold as genuine equalities `=` (`QQ.two_halves`, `QQ.one_mul`).
  * **`propext` only**: "being one" as a proposition. `Q.Eqv a 1` *is* the proposition `num = den`
    (`Q.isOne_eq`), and `a ≈ 1` is the same proposition as `1 ≈ a` (`Q.isOne_symm`).

  `TDLean/Audit/OneWave1.lean` pins each axiom set exactly (not just `⊆ {propext, Quot.sound}`).
  `TDLean.PureReal.OneBridge` threads all three to the constructive rationals, reals and complex numbers.
-/
import TDLean.PureReal.Rat

namespace TDLean.PureReal


/-! ## One with only `Quot.sound`: the rationals as a quotient -/

/-- The rationals as a quotient: two fractions are the same point when they cross-multiply. -/
def QQ : Type := Quot Q.Eqv

def QQ.one : QQ := Quot.mk _ 1

/-- Multiplication on the quotient (defined through `Quot.lift`, which is not an axiom). -/
def QQ.mul (x y : QQ) : QQ :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk Q.Eqv (a * b))
      (fun _ _ h => Quot.sound (Q.mul_respects (Q.eqv_refl' a) h)) y)
    (fun a a' h => by
      induction y using Quot.ind
      exact Quot.sound (Q.mul_respects h (Q.eqv_refl' _))) x

/-- **2/2 is one**, as a genuine equality `=` of points of the quotient. -/
theorem QQ.two_halves : (Quot.mk Q.Eqv (Q.frac 2 1) : QQ) = QQ.one := Quot.sound (by decide)

/-- **One is a left unit**, as an equality `=` on the quotient. -/
theorem QQ.one_mul (x : QQ) : QQ.mul QQ.one x = x := by
  induction x using Quot.ind
  exact Quot.sound (Q.one_mul _)

/-! ## One with only `propext`: "being one" as a proposition -/

/-- **"a is one" is the same proposition as "numerator = denominator"**, as an equality of `Prop`s. -/
theorem Q.isOne_eq (a : Q) : Q.Eqv a 1 = Z.Eqv a.num a.den :=
  propext ⟨fun h => Z.eqv_trans (show Z.Eqv a.num (a.num * 1) by pring)
      (Z.eqv_trans h (show Z.Eqv (1 * a.den) a.den by pring)),
    fun h => Z.eqv_trans (show Z.Eqv (a.num * 1) a.num by pring)
      (Z.eqv_trans h (show Z.Eqv a.den (1 * a.den) by pring))⟩

/-- **"a is one" and "one is a" are the same proposition.** -/
theorem Q.isOne_symm (a : Q) : Q.Eqv a 1 = Q.Eqv 1 a := propext ⟨Q.eqv_symm', Q.eqv_symm'⟩

end TDLean.PureReal
