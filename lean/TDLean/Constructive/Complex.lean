/-
  TDLean.Constructive.Complex -- complex numbers as pairs of reals.

  `Cx` is a pair `(re, im)` of Bishop reals, equal when both parts are; addition, negation and
  multiplication `(a + bi)(c + di) = (ac − bd) + (ad + bc)i` respect equality and satisfy the
  commutative-ring laws, with `i² = −1`, `|zw|² = |z|²|w|²` and `z z̄ = |z|²`. Then:

  * **`cis x = cos x + i sin x`**: `cis (x + y) = cis x · cis y` (the addition formulas),
    `|cis x|² = 1` (`sin² + cos² = 1`), `cis (−x) = conj (cis x)`, `cis (x + 2π) = cis x`;
  * **Euler's identity** `cis π + 1 = 0`;
  * **`exp (a + bi) = eᵃ cis b`**, with `exp (z + w) = exp z · exp w`, `exp (iπ) + 1 = 0`.

  Every identity is checked part by part with `RE.eqv`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Pi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- A ring identity on rational readings. -/
macro "qring" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, Int.natCast_mul]; iring))

/-! ## The pairs -/

/-- **A complex number**: a pair of reals. -/
structure Cx where
  re : R
  im : R

namespace Cx

/-- Equality: both parts equal. -/
def Eqv (z w : Cx) : Prop := R.Eqv z.re w.re ∧ R.Eqv z.im w.im

theorem eqv_refl (z : Cx) : Eqv z z := ⟨R.eqv_refl _, R.eqv_refl _⟩
theorem eqv_symm {z w : Cx} (h : Eqv z w) : Eqv w z := ⟨R.eqv_symm h.1, R.eqv_symm h.2⟩
theorem eqv_trans {z w u : Cx} (h₁ : Eqv z w) (h₂ : Eqv w u) : Eqv z u :=
  ⟨R.eqv_trans h₁.1 h₂.1, R.eqv_trans h₁.2 h₂.2⟩

/-- A real as a complex number. -/
def ofR (x : R) : Cx := ⟨x, R.ofQ 0⟩
/-- `i`. -/
def I : Cx := ⟨R.ofQ 0, R.ofQ 1⟩

instance : Add Cx := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg Cx := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul Cx := ⟨fun z w => ⟨z.re * w.re + -(z.im * w.im), z.re * w.im + z.im * w.re⟩⟩

/-- The conjugate. -/
def conj (z : Cx) : Cx := ⟨z.re, -z.im⟩
/-- `|z|² = re² + im²`. -/
def normSq (z : Cx) : R := z.re * z.re + z.im * z.im

theorem add_respects {z z' w w' : Cx} (hz : Eqv z z') (hw : Eqv w w') : Eqv (z + w) (z' + w') :=
  ⟨R.add_respects hz.1 hw.1, R.add_respects hz.2 hw.2⟩

theorem neg_respects {z z' : Cx} (hz : Eqv z z') : Eqv (-z) (-z') :=
  ⟨R.neg_respects hz.1, R.neg_respects hz.2⟩

theorem mul_respects {z z' w w' : Cx} (hz : Eqv z z') (hw : Eqv w w') : Eqv (z * w) (z' * w') :=
  ⟨R.add_respects (R.mul_respects hz.1 hw.1) (R.neg_respects (R.mul_respects hz.2 hw.2)),
    R.add_respects (R.mul_respects hz.1 hw.2) (R.mul_respects hz.2 hw.1)⟩

/-! ## The ring laws -/

theorem add_comm (z w : Cx) : Eqv (z + w) (w + z) :=
  ⟨RE.eqv [z.re, w.re] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0))
      fun v => by qring,
    RE.eqv [z.im, w.im] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0))
      fun v => by qring⟩

theorem add_assoc (z w u : Cx) : Eqv ((z + w) + u) (z + (w + u)) :=
  ⟨RE.eqv [z.re, w.re, u.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring,
    RE.eqv [z.im, w.im, u.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring⟩

theorem add_neg (z : Cx) : Eqv (z + -z) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring,
    RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

theorem mul_comm (z w : Cx) : Eqv (z * w) (w * z) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) fun v => by qring,
    RE.eqv [z.re, z.im, w.re, w.im]
      (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) fun v => by qring⟩

/-- The real and imaginary parts of a triple product, as expressions in `a, b, c, d, e, f`. -/
def reE (x y : RE × RE) : RE := .add (.mul x.1 y.1) (.neg (.mul x.2 y.2))
def imE (x y : RE × RE) : RE := .add (.mul x.1 y.2) (.mul x.2 y.1)

theorem mul_assoc (z w u : Cx) : Eqv ((z * w) * u) (z * (w * u)) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im, u.re, u.im]
      (e1 := reE (reE (.var 0, .var 1) (.var 2, .var 3), imE (.var 0, .var 1) (.var 2, .var 3))
        (.var 4, .var 5))
      (e2 := reE (.var 0, .var 1) (reE (.var 2, .var 3) (.var 4, .var 5),
        imE (.var 2, .var 3) (.var 4, .var 5))) fun v => by simp only [reE, imE]; qring,
    RE.eqv [z.re, z.im, w.re, w.im, u.re, u.im]
      (e1 := imE (reE (.var 0, .var 1) (.var 2, .var 3), imE (.var 0, .var 1) (.var 2, .var 3))
        (.var 4, .var 5))
      (e2 := imE (.var 0, .var 1) (reE (.var 2, .var 3) (.var 4, .var 5),
        imE (.var 2, .var 3) (.var 4, .var 5))) fun v => by simp only [reE, imE]; qring⟩

theorem mul_add (z w u : Cx) : Eqv (z * (w + u)) (z * w + z * u) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im, u.re, u.im]
      (e1 := reE (.var 0, .var 1) (.add (.var 2) (.var 4), .add (.var 3) (.var 5)))
      (e2 := .add (reE (.var 0, .var 1) (.var 2, .var 3)) (reE (.var 0, .var 1) (.var 4, .var 5)))
      fun v => by simp only [reE]; qring,
    RE.eqv [z.re, z.im, w.re, w.im, u.re, u.im]
      (e1 := imE (.var 0, .var 1) (.add (.var 2) (.var 4), .add (.var 3) (.var 5)))
      (e2 := .add (imE (.var 0, .var 1) (.var 2, .var 3)) (imE (.var 0, .var 1) (.var 4, .var 5)))
      fun v => by simp only [imE]; qring⟩

theorem mul_one (z : Cx) : Eqv (z * ofR (R.ofQ 1)) z :=
  ⟨RE.eqv [z.re, z.im] (e1 := reE (.var 0, .var 1) (.const 1, .const 0)) (e2 := .var 0)
      fun v => by
      simp only [reE, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
    RE.eqv [z.re, z.im] (e1 := imE (.var 0, .var 1) (.const 1, .const 0)) (e2 := .var 1)
      fun v => by
      simp only [imE, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`i² = −1`.** -/
theorem I_mul_I : Eqv (I * I) (-ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := reE (.const 0, .const 1) (.const 0, .const 1)) (e2 := .neg (.const 1))
      fun v => by simp only [reE, RE.ev]; unfold Q.Eqv; decide,
    RE.eqv [] (e1 := imE (.const 0, .const 1) (.const 0, .const 1)) (e2 := .neg (.const 0))
      fun v => by simp only [imE, RE.ev]; unfold Q.Eqv; decide⟩

/-- **`|zw|² = |z|² |w|²`.** -/
theorem normSq_mul (z w : Cx) : R.Eqv (normSq (z * w)) (normSq z * normSq w) :=
  RE.eqv [z.re, z.im, w.re, w.im]
    (e1 := .add (.mul (reE (.var 0, .var 1) (.var 2, .var 3))
        (reE (.var 0, .var 1) (.var 2, .var 3)))
      (.mul (imE (.var 0, .var 1) (.var 2, .var 3)) (imE (.var 0, .var 1) (.var 2, .var 3))))
    (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) fun v => by
    simp only [reE, imE]; qring

/-- **`z z̄ = |z|²`.** -/
theorem mul_conj (z : Cx) : Eqv (z * conj z) (ofR (normSq z)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := reE (.var 0, .var 1) (.var 0, .neg (.var 1)))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by
      simp only [reE]; qring,
    RE.eqv [z.re, z.im] (e1 := imE (.var 0, .var 1) (.var 0, .neg (.var 1)))
      (e2 := .const 0) fun v => by
      simp only [imE, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## `cis x = cos x + i sin x` -/

/-- **`cis x = cos x + i sin x`.** -/
def cis (x : R) : Cx := ⟨R.cos x, R.sin x⟩

theorem cis_respects {x x' : R} (h : R.Eqv x x') : Eqv (cis x) (cis x') :=
  ⟨R.cos_respects h, R.sin_respects h⟩

/-- **`cis (x + y) = cis x · cis y`**: the addition formulas. -/
theorem cis_add (x y : R) : Eqv (cis (x + y)) (cis x * cis y) :=
  ⟨R.cos_add x y, R.eqv_trans (R.sin_add x y) (RE.eqv [R.sin x, R.cos x, R.sin y, R.cos y]
    (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) fun v => by qring)⟩

/-- **`|cis x|² = 1`.** -/
theorem normSq_cis (x : R) : R.Eqv (normSq (cis x)) (R.ofQ 1) :=
  R.eqv_trans (RE.eqv [R.sin x, R.cos x]
    (e1 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring) (R.pyth x)

/-- **`cis (−x) = conj (cis x)`.** -/
theorem cis_neg (x : R) : Eqv (cis (-x)) (conj (cis x)) := ⟨R.cos_neg x, R.sin_neg x⟩

/-- **`cis` has period `2π`.** -/
theorem cis_periodic (x : R) : Eqv (cis (x + (R.pi + R.pi))) (cis x) :=
  ⟨R.cos_periodic x, R.sin_periodic x⟩

/-- **Euler's identity**: `cis π + 1 = 0`. -/
theorem cis_pi_add_one : Eqv (cis R.pi + ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  ⟨R.eqv_trans (R.add_respects R.cos_pi (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.neg (.const 1)) (.const 1)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide),
    R.eqv_trans (R.add_respects R.sin_pi (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)⟩

/-- `cis (π/2) = i`. -/
theorem cis_piHalf_re : R.Eqv (cis R.piHalf).re (R.ofQ 0) := R.cos_piHalf

/-! ## The complex exponential -/

/-- **`exp (a + bi) = eᵃ (cos b + i sin b)`.** -/
def exp (z : Cx) : Cx := ⟨R.exp z.re * R.cos z.im, R.exp z.re * R.sin z.im⟩

theorem exp_respects {z z' : Cx} (h : Eqv z z') : Eqv (exp z) (exp z') :=
  ⟨R.mul_respects (R.exp_respects h.1) (R.cos_respects h.2),
    R.mul_respects (R.exp_respects h.1) (R.sin_respects h.2)⟩

/-- **`exp (z + w) = exp z · exp w`**: `exp_add` on the real parts, the addition formulas on the
  imaginary parts. -/
theorem exp_add (z w : Cx) : Eqv (exp (z + w)) (exp z * exp w) :=
  ⟨R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.cos_add _ _))
      (RE.eqv [R.exp z.re, R.exp w.re, R.sin z.im, R.cos z.im, R.sin w.im, R.cos w.im]
        (e1 := .mul (.mul (.var 0) (.var 1))
          (.add (.mul (.var 3) (.var 5)) (.neg (.mul (.var 2) (.var 4)))))
        (e2 := reE (.mul (.var 0) (.var 3), .mul (.var 0) (.var 2))
          (.mul (.var 1) (.var 5), .mul (.var 1) (.var 4))) fun v => by simp only [reE]; qring),
    R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.sin_add _ _))
      (RE.eqv [R.exp z.re, R.exp w.re, R.sin z.im, R.cos z.im, R.sin w.im, R.cos w.im]
        (e1 := .mul (.mul (.var 0) (.var 1))
          (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
        (e2 := imE (.mul (.var 0) (.var 3), .mul (.var 0) (.var 2))
          (.mul (.var 1) (.var 5), .mul (.var 1) (.var 4))) fun v => by simp only [imE]; qring)⟩

/-- On the imaginary axis `exp (ix) = cis x`. -/
theorem exp_I_mul (x : R) : Eqv (exp ⟨R.ofQ 0, x⟩) (cis x) :=
  ⟨R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_refl _)) (RE.eqv [R.cos x]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact one_mul' _),
    R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_refl _)) (RE.eqv [R.sin x]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact one_mul' _)⟩

/-- **`exp (iπ) + 1 = 0`.** -/
theorem exp_I_pi_add_one : Eqv (exp ⟨R.ofQ 0, R.pi⟩ + ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects (exp_I_mul R.pi) (eqv_refl _)) cis_pi_add_one

/-- On the real axis `exp` is the real exponential. -/
theorem exp_ofR (x : R) : Eqv (exp (ofR x)) (ofR (R.exp x)) :=
  ⟨R.eqv_trans (R.mul_respects (R.eqv_refl _) R.cos_zero) (RE.eqv [R.exp x]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _)),
    R.eqv_trans (R.mul_respects (R.eqv_refl _) R.sin_zero) (RE.eqv [R.exp x]
      (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, Int.mul_zero, Int.zero_mul])⟩

end Cx

end TDLean.Constructive
