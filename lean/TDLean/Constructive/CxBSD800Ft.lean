/-
  TDLean.Constructive.CxBSD800Ft -- **BSD-800: the theta transformation of `y² = x³ − 25x`** (Cremona 800,
  the χ₅-twist of 32a2), choice-free (step 5).

  UNCONDITIONAL. With `F₈₀₀ = P800/2` (`Cx.F800`, `CxBSD800Th`) at `y = e^t`, `1/(800y) = e^{−t − log 800}`:
  * the five products of `P800` at `1/(800y)` (`Cx.trP1`, `Cx.trPd1`, `Cx.trP1d`, `Cx.trPdd`, `Cx.trPxx`) are
    `800y²` times the products of `Q800` at `y`, up to the factors `25·(5·), 1, 1, 1/5·, −1` — the last sign is
    `χ₅(2) = −1`, from `θ^χ_A(1/v) = −2√(v/5) O^χ(v/100)` and `Ψ₂₀(1/(400x)) = (20x)^{3/2}Ψ₂₀(x)`;
  * with `Cx.tw800` (`Q800 = P800`): **`Cx.F800_transform`**: `F₈₀₀(1/(800y)) = −800 y² F₈₀₀(y)`;
  * **`Cx.Phi800_feq`**: `Φ₈₀₀(u) = F₈₀₀(eᵘ/√800)` (`Cx.Phi800`) satisfies `Φ₈₀₀(−u) = −e^{2u} Φ₈₀₀(u)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD800Th
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Logarithms in terms of `log 2` and `log 5` -/

theorem argE {a b a' b' : R} (h1 : R.Eqv a a') (h2 : R.Eqv b b') (h : R.Eqv a' b') : R.Eqv a b :=
  R.eqv_trans h1 (R.eqv_trans h (R.eqv_symm h2))

theorem e8L3 : R.Eqv (R.lnat 3) (R.ofQ (mq 2) * R.lnat 1) := l3_eq
theorem e8L7 : R.Eqv (R.lnat 7) (R.ofQ (mq 3) * R.lnat 1) := l7_eq
theorem e8L31 : R.Eqv (R.lnat 31) (R.ofQ (mq 5) * R.lnat 1) := l31_eq

theorem e8one (x : R) : R.Eqv x (R.ofQ (mq 1) * x) :=
  RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrz

theorem e8L24 : R.Eqv (R.lnat 24) (R.ofQ (mq 2) * R.lnat 4) :=
  R.eqv_trans (R.eqv_symm (lnat_add 4 4))
    (RE.eqv [R.lnat 4] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrz)

theorem e8L19 : R.Eqv (R.lnat 19) (R.ofQ (mq 2) * R.lnat 1 + R.ofQ (mq 1) * R.lnat 4) :=
  R.eqv_trans (R.eqv_symm (lnat_add 3 4)) (R.add_respects l3_eq (e8one _))

theorem e8L49 : R.Eqv (R.lnat 49) (R.ofQ (mq 1) * R.lnat 1 + R.ofQ (mq 2) * R.lnat 4) :=
  R.eqv_trans (R.eqv_symm (lnat_add 1 24)) (R.add_respects (e8one _) e8L24)

theorem e8L99 : R.Eqv (R.lnat 99) (R.ofQ (mq 2) * R.lnat 1 + R.ofQ (mq 2) * R.lnat 4) :=
  R.eqv_trans (R.eqv_symm (lnat_add 3 24)) (R.add_respects l3_eq e8L24)

theorem e8L199 : R.Eqv (R.lnat 199) (R.ofQ (mq 3) * R.lnat 1 + R.ofQ (mq 2) * R.lnat 4) :=
  R.eqv_trans (R.eqv_symm (lnat_add 7 24)) (R.add_respects l7_eq e8L24)

theorem e8L799 : R.Eqv (R.lnat 799) (R.ofQ (mq 5) * R.lnat 1 + R.ofQ (mq 2) * R.lnat 4) :=
  R.eqv_trans (R.eqv_symm (lnat_add 31 24)) (R.add_respects l31_eq e8L24)

theorem e8a1 (t : R) : R.Eqv (((-t) + (-R.lnat 799)) + R.lnat 7) (-(t + R.lnat 99)) :=
  argE (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) e8L7) (R.neg_respects (R.add_respects (R.eqv_refl _) e8L99)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.mul (.const (mq 3)) (.var 1))))
    (e2 := (.neg (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))))) fun v => by qrz)

theorem e8a2 (t : R) : R.Eqv ((t + R.lnat 99) + (-R.lnat 3)) (t + R.lnat 24) :=
  argE (R.add_respects (R.add_respects (R.eqv_refl _) e8L99) (R.neg_respects e8L3)) (R.add_respects (R.eqv_refl _) e8L24) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))) (.neg (.mul (.const (mq 2)) (.var 1)))))
    (e2 := (.add (.var 0) (.mul (.const (mq 2)) (.var 2)))) fun v => by qrz)

theorem e8a3 (t : R) : R.Eqv (((-t) + (-R.lnat 799)) + R.lnat 1) ((-(t + R.lnat 99)) + (-R.lnat 3)) :=
  argE (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) (R.eqv_refl _)) (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) e8L99)) (R.neg_respects e8L3)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.var 1)))
    (e2 := (.add (.neg (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.neg (.mul (.const (mq 2)) (.var 1))))) fun v => by qrz)

theorem e8a4 (t : R) : R.Eqv (((-t) + (-R.lnat 799)) + R.lnat 49) ((-(t + R.lnat 3)) + (-R.lnat 3)) :=
  argE (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) e8L49) (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) e8L3)) (R.neg_respects e8L3)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.add (.mul (.const (mq 1)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))))
    (e2 := (.add (.neg (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))) (.neg (.mul (.const (mq 2)) (.var 1))))) fun v => by qrz)

theorem e8a5 (t : R) : R.Eqv ((t + R.lnat 3) + (-R.lnat 3)) t :=
  argE (R.add_respects (R.add_respects (R.eqv_refl _) e8L3) (R.neg_respects e8L3)) (R.eqv_refl _) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.var 0) (.mul (.const (mq 2)) (.var 1))) (.neg (.mul (.const (mq 2)) (.var 1)))))
    (e2 := (.var 0)) fun v => by qrz)

theorem e8a6 (t : R) : R.Eqv (((-t) + (-R.lnat 799)) + R.lnat 199) (-(t + R.lnat 3)) :=
  argE (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) e8L199) (R.neg_respects (R.add_respects (R.eqv_refl _) e8L3)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.add (.mul (.const (mq 3)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))))
    (e2 := (.neg (.add (.var 0) (.mul (.const (mq 2)) (.var 1))))) fun v => by qrz)

theorem e8a7 (t : R) : R.Eqv (((-t) + (-R.lnat 799)) + R.lnat 7) ((-(t + R.lnat 19)) + (-R.lnat 4)) :=
  argE (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) e8L7) (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) e8L19)) (R.neg_respects (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.mul (.const (mq 3)) (.var 1))))
    (e2 := (.add (.neg (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2))))) (.neg (.var 2)))) fun v => by qrz)

theorem e8a8 (t : R) : R.Eqv ((t + R.lnat 19) + (-R.lnat 4)) (t + R.lnat 3) :=
  argE (R.add_respects (R.add_respects (R.eqv_refl _) e8L19) (R.neg_respects (R.eqv_refl _))) (R.add_respects (R.eqv_refl _) e8L3) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2)))) (.neg (.var 2))))
    (e2 := (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))) fun v => by qrz)

theorem e8a9 (t : R) : R.Eqv ((((-t) + (-R.lnat 799)) + R.lnat 7) + R.lnat 3) ((-(t + R.lnat 4)) + (-R.lnat 4)) :=
  argE (R.add_respects (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) e8L7) e8L3) (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) (R.eqv_refl _))) (R.neg_respects (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.mul (.const (mq 3)) (.var 1))) (.mul (.const (mq 2)) (.var 1))))
    (e2 := (.add (.neg (.add (.var 0) (.var 2))) (.neg (.var 2)))) fun v => by qrz)

theorem e8a10 (t : R) : R.Eqv ((t + R.lnat 4) + (-R.lnat 4)) t :=
  argE (R.add_respects (R.add_respects (R.eqv_refl _) (R.eqv_refl _)) (R.neg_respects (R.eqv_refl _))) (R.eqv_refl _) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2))))
    (e2 := (.var 0)) fun v => by qrz)

theorem e8a11 (t : R) : R.Eqv (((-t) + (-R.lnat 799)) + R.lnat 1) ((-(t + R.lnat 19)) + (-R.lnat 19)) :=
  argE (R.add_respects (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects e8L799)) (R.eqv_refl _)) (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) e8L19)) (R.neg_respects e8L19)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.var 1)))
    (e2 := (.add (.neg (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2))))) (.neg (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2)))))) fun v => by qrz)

theorem e8a12 (t : R) : R.Eqv ((t + R.lnat 19) + (-R.lnat 19)) t :=
  argE (R.add_respects (R.add_respects (R.eqv_refl _) e8L19) (R.neg_respects e8L19)) (R.eqv_refl _) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2)))) (.neg (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2))))))
    (e2 := (.var 0)) fun v => by qrz)

theorem e8x1 (t : R) : R.Eqv ((R.ofQ (invSucc 1) * (t + R.lnat 99)) + (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 99))) (((R.ofQ (mq 4) * R.lnat 1) + (R.ofQ (mq 4) * R.lnat 4)) + (R.ofQ (mq 2) * t)) :=
  argE (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L99)) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L99))) (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))))))
    (e2 := (.add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 4)) (.var 2))) (.mul (.const (mq 2)) (.var 0)))) fun v => by qrz)

theorem e8x2 (t : R) : R.Eqv ((R.ofQ (invSucc 1) * (t + R.lnat 99)) + (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3))) (((R.ofQ (mq 4) * R.lnat 1) + (R.ofQ (mq 1) * R.lnat 4)) + (R.ofQ (mq 2) * t)) :=
  argE (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L99)) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L3))) (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2))))) (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.mul (.const (mq 2)) (.var 1))))))
    (e2 := (.add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 1)) (.var 2))) (.mul (.const (mq 2)) (.var 0)))) fun v => by qrz)

theorem e8x3 (t : R) : R.Eqv ((R.ofQ (invSucc 1) * (t + R.lnat 3)) + (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 99))) (((R.ofQ (mq 4) * R.lnat 1) + (R.ofQ (mq 3) * R.lnat 4)) + (R.ofQ (mq 2) * t)) :=
  argE (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L3)) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L99))) (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))) (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))))))
    (e2 := (.add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 3)) (.var 2))) (.mul (.const (mq 2)) (.var 0)))) fun v => by qrz)

theorem e8x4 (t : R) : R.Eqv ((R.ofQ (invSucc 1) * (t + R.lnat 3)) + (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3))) (((R.ofQ (mq 4) * R.lnat 1) + (R.ofQ (mq 0) * R.lnat 4)) + (R.ofQ (mq 2) * t)) :=
  argE (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L3)) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L3))) (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))) (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.mul (.const (mq 2)) (.var 1))))))
    (e2 := (.add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 0)) (.var 2))) (.mul (.const (mq 2)) (.var 0)))) fun v => by qrz)

theorem e8x5 (t : R) : R.Eqv ((R.ofQ (invSucc 1) * (t + R.lnat 4)) + (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 19))) (((R.ofQ (mq 3) * R.lnat 1) + (R.ofQ (mq 2) * R.lnat 4)) + (R.ofQ (mq 2) * t)) :=
  argE (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L19))) (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2))) (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2)))))))
    (e2 := (.add (.add (.mul (.const (mq 3)) (.var 1)) (.mul (.const (mq 2)) (.var 2))) (.mul (.const (mq 2)) (.var 0)))) fun v => by qrz)

theorem e8x6 (t : R) : R.Eqv (R.ofQ (invSucc 1) * (t + R.lnat 19)) ((R.ofQ (invSucc 1) * (t + R.lnat 4)) + R.lnat 1) :=
  argE (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) e8L19)) (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.eqv_refl _))) (R.eqv_refl _)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.mul (.const (invSucc 1)) (.add (.var 0) (.add (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq 1)) (.var 2))))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2))) (.var 1))) fun v => by qrz)

theorem e8g1 (t : R) : R.Eqv ((-t) + (-((R.ofQ (mq 5 * invSucc 1) * R.lnat 1) + R.lnat 4))) ((-(t + (-((R.ofQ (mq 5 * invSucc 1) * R.lnat 1) + R.lnat 4)))) + (-R.lnat 799)) :=
  argE (R.add_respects (R.neg_respects (R.eqv_refl _)) (R.neg_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.eqv_refl _)))) (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.eqv_refl _))))) (R.neg_respects e8L799)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.neg (.var 0)) (.neg (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.var 2)))))
    (e2 := (.add (.neg (.add (.var 0) (.neg (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.var 2))))) (.neg (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2)))))) fun v => by qrz)

theorem e8g2 (t : R) : R.Eqv (R.lnat 799 + (R.ofQ (mq 2) * (t + (-((R.ofQ (mq 5 * invSucc 1) * R.lnat 1) + R.lnat 4))))) (R.ofQ (mq 2) * t) :=
  argE (R.add_respects e8L799 (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (R.eqv_refl _)))))) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (RE.eqv [t, R.lnat 1, R.lnat 4] (e1 := (.add (.add (.mul (.const (mq 5)) (.var 1)) (.mul (.const (mq 2)) (.var 2))) (.mul (.const (mq 2)) (.add (.var 0) (.neg (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.var 2)))))))
    (e2 := (.mul (.const (mq 2)) (.var 0))) fun v => by qrz)


/-! ## Exponential factors -/

theorem e8two : Eqv (ofZ 2) (ofR (R.ofQ 2)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt 2)) (e2 := .const 2) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide, R.eqv_refl _⟩

theorem e8expC (t α1 α2 : R) (m n c : Nat)
    (h : R.Eqv (α1 + α2) (R.ofQ (mq m) * R.lnat 1 + R.ofQ (mq n) * R.lnat 4 + R.ofQ (mq 2) * t))
    (hc : 2 ^ m * 5 ^ n = c) :
    Eqv (ofR (R.exp α1) * ofR (R.exp α2)) (ofR (R.ofQ (mq c)) * ofR (R.exp (R.ofQ (mq 2) * t))) := by
  have hk : R.Eqv (R.ofQ (mq ((1 + 1) ^ m)) * R.ofQ (mq ((4 + 1) ^ n))) (R.ofQ (mq c)) := by
    subst hc
    exact RE.eqv [] (e1 := .mul (.const (mq ((1 + 1) ^ m))) (.const (mq ((4 + 1) ^ n))))
      (e2 := .const (mq (2 ^ m * 5 ^ n))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (eqv_trans (ofR_respects' ?_) (ofR_mul' _ _))
  exact R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects h) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_mul_lnat 1 m)
      (R.exp_mul_lnat 4 n)) hk)) (R.eqv_refl _))))

theorem e8rA (x1 x2 O P : Cx) :
    Eqv ((x1 * (ofR (R.ofQ 2) * O)) * (x2 * P)) (ofR (R.ofQ 2) * (x1 * x2) * (O * P)) :=
  CE.eqv [x1, x2, O, P] (e1 := .mul (.mul (.var 0) (.mul (.const 2) (.var 2))) (.mul (.var 1) (.var 3)))
    (e2 := .mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem e8rA5 (x1 x2 O P : Cx) :
    Eqv ((x1 * (ofR (R.ofQ 2) * O)) * (ofZ 5 * (x2 * P))) (ofR (R.ofQ 2) * ofZ 5 * (x1 * x2) * (O * P)) :=
  CE.eqv [x1, x2, O, P, ofZ 5] (e1 := .mul (.mul (.var 0) (.mul (.const 2) (.var 2))) (.mul (.var 4)
      (.mul (.var 1) (.var 3))))
    (e2 := .mul (.mul (.mul (.const 2) (.var 4)) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem e8cK (a b : Nat) (E Y : Cx) (h : 2 * a = b) :
    Eqv (ofR (R.ofQ 2) * (ofR (R.ofQ (mq a)) * E) * Y) (ofR (R.ofQ (mq b)) * (E * Y)) := by
  subst h
  exact eqv_trans (CE.eqv [E, Y, ofR (R.ofQ (mq a))] (e1 := .mul (.mul (.const 2) (.mul (.var 2) (.var 0))) (.var 1))
    (e2 := .mul (.add (.var 2) (.var 2)) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))
    (mul_respects (show Eqv (ofR (R.ofQ (mq a)) + ofR (R.ofQ (mq a))) (ofR (R.ofQ (mq (2 * a)))) from
      eqv_trans (ofZ_add _ _) (by rw [show ((a : Int) + (a : Int)) = ((2 * a : Nat) : Int) by push_cast; iring]; exact eqv_refl _))
      (eqv_refl _))

theorem e8cK5 (a b : Nat) (E Y : Cx) (h : 10 * a = b) :
    Eqv (ofR (R.ofQ 2) * ofZ 5 * (ofR (R.ofQ (mq a)) * E) * Y) (ofR (R.ofQ (mq b)) * (E * Y)) := by
  subst h
  have e10 : Eqv (ofR (R.ofQ 2) * ofZ 5 * ofR (R.ofQ (mq a))) (ofR (R.ofQ (mq (10 * a)))) := by
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (show Eqv (ofR (R.ofQ 2)) (ofZ 2) from
      eqv_symm e8two) (eqv_refl _)) (eqv_symm (ofZ_mul 2 5))) (show Eqv (ofR (R.ofQ (mq a))) (ofZ (a : Int)) from
        eqv_refl _)) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
    rw [show (2 * 5 * (a : Int)) = ((10 * a : Nat) : Int) by push_cast; iring]; exact eqv_refl _
  refine eqv_trans (CE.eqv [E, Y, ofR (R.ofQ 2), ofZ 5, ofR (R.ofQ (mq a))]
    (e1 := .mul (.mul (.mul (.var 2) (.var 3)) (.mul (.var 4) (.var 0))) (.var 1))
    (e2 := .mul (.mul (.mul (.var 2) (.var 3)) (.var 4)) (.mul (.var 0) (.var 1))) (fun v => by cering)
    (fun v => by cering)) (mul_respects e10 (eqv_refl _))

/-! ## The five products at `1/(800y)` -/

section Tr

variable (t : R)

theorem trA99 : Eqv (thAt (-t + -R.lnat 799 + R.lnat 7))
    (ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 99))) * (ofR (R.ofQ 2) * oddT (t + R.lnat 24))) :=
  eqv_trans (thAt_respects (e8a1 t)) (eqv_trans (thA_transform _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (oddT_respects (e8a2 t)))))

theorem trA3 : Eqv (thAt (-t + -R.lnat 799 + R.lnat 199))
    (ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 3))) * (ofR (R.ofQ 2) * oddT t)) :=
  eqv_trans (thAt_respects (e8a6 t)) (eqv_trans (thA_transform _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (oddT_respects (e8a5 t)))))

theorem trS99 : Eqv (psiC4 (-t + -R.lnat 799 + R.lnat 1))
    (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 99))) * psiC4 (t + R.lnat 24)) :=
  eqv_trans (psiC4_respects (e8a3 t)) (eqv_trans (psi1_transform _) (mul_respects (eqv_refl _)
    (psiC4_respects (e8a2 t))))

theorem trS3 : Eqv (psiC4 (-t + -R.lnat 799 + R.lnat 49))
    (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3))) * psiC4 t) :=
  eqv_trans (psiC4_respects (e8a4 t)) (eqv_trans (psi1_transform _) (mul_respects (eqv_refl _)
    (psiC4_respects (e8a5 t))))

theorem trP1 : Eqv (thAt (-t + -R.lnat 799 + R.lnat 7) * psiC4 (-t + -R.lnat 799 + R.lnat 1))
    (ofR (R.ofQ (mq 20000)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * (oddT (t + R.lnat 24) * psiC4 (t + R.lnat 24)))) :=
  eqv_trans (mul_respects (trA99 t) (trS99 t)) (eqv_trans (e8rA _ _ _ _) (eqv_trans (mul_respects (mul_respects
    (eqv_refl _) (e8expC t _ _ 4 4 10000 (e8x1 t) (by decide))) (eqv_refl _)) (e8cK 10000 20000 _ _ (by decide))))

theorem trPd1 : Eqv (thAt (-t + -R.lnat 799 + R.lnat 7) * (ofZ 5 * psiC4 (-t + -R.lnat 799 + R.lnat 49)))
    (ofR (R.ofQ (mq 800)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * (oddT (t + R.lnat 24) * psiC4 t))) :=
  eqv_trans (mul_respects (trA99 t) (mul_respects (eqv_refl _) (trS3 t))) (eqv_trans (e8rA5 _ _ _ _)
    (eqv_trans (mul_respects (mul_respects (eqv_refl _) (e8expC t _ _ 4 1 80 (e8x2 t) (by decide))) (eqv_refl _))
      (e8cK5 80 800 _ _ (by decide))))

theorem trP1d : Eqv (thAt (-t + -R.lnat 799 + R.lnat 199) * psiC4 (-t + -R.lnat 799 + R.lnat 1))
    (ofR (R.ofQ (mq 4000)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * (oddT t * psiC4 (t + R.lnat 24)))) :=
  eqv_trans (mul_respects (trA3 t) (trS99 t)) (eqv_trans (e8rA _ _ _ _) (eqv_trans (mul_respects (mul_respects
    (eqv_refl _) (e8expC t _ _ 4 3 2000 (e8x3 t) (by decide))) (eqv_refl _)) (e8cK 2000 4000 _ _ (by decide))))

theorem trPdd : Eqv (thAt (-t + -R.lnat 799 + R.lnat 199) * (ofZ 5 * psiC4 (-t + -R.lnat 799 + R.lnat 49)))
    (ofR (R.ofQ (mq 160)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * (oddT t * psiC4 t))) :=
  eqv_trans (mul_respects (trA3 t) (mul_respects (eqv_refl _) (trS3 t))) (eqv_trans (e8rA5 _ _ _ _)
    (eqv_trans (mul_respects (mul_respects (eqv_refl _) (e8expC t _ _ 4 0 16 (e8x4 t) (by decide))) (eqv_refl _))
      (e8cK5 16 160 _ _ (by decide))))

/-- `e^{(t + log 20)/2} = 2 e^{(t + log 5)/2}`. -/
theorem half19 : Eqv (ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 19))))
    (ofR (R.ofQ 2) * ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 4)))) :=
  eqv_trans (ofR_respects' (R.eqv_trans (R.exp_respects (e8x6 t)) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1))))) (eqv_trans (ofR_mul' _ _) (mul_comm _ _))

theorem pxx_alg (b c X0 X3 C0 : Cx) :
    Eqv ((ofR (R.ofQ 2) * -((ofR (R.ofQ 2) * b * X3 + b * X0) + b * X0)) * (c * C0))
      (-((ofR (R.ofQ 2) * ofR (R.ofQ 2)) * (b * c) * ((X0 + X3) * C0))) :=
  CE.eqv [b, c, X0, X3, C0]
    (e1 := .mul (.mul (.const 2) (.neg (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 3)) (.mul (.var 0) (.var 2)))
      (.mul (.var 0) (.var 2))))) (.mul (.var 1) (.var 4)))
    (e2 := .neg (.mul (.mul (.mul (.const 2) (.const 2)) (.mul (.var 0) (.var 1))) (.mul (.add (.var 2) (.var 3)) (.var 4))))
    (fun v => by cering) (fun v => by cering)

theorem pxx_cst (E Y : Cx) :
    Eqv (-((ofR (R.ofQ 2) * ofR (R.ofQ 2)) * (ofR (R.ofQ (mq 200)) * E) * Y)) (-(ofR (R.ofQ (mq 800)) * (E * Y))) := by
  refine neg_respects (eqv_trans (CE.eqv [E, Y, ofR (R.ofQ (mq 200))]
    (e1 := .mul (.mul (.mul (.const 2) (.const 2)) (.mul (.var 2) (.var 0))) (.var 1))
    (e2 := .mul (.add (.add (.var 2) (.var 2)) (.add (.var 2) (.var 2))) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (mul_respects ?_ (eqv_refl _)))
  exact eqv_trans (add_respects (ofZ_add _ _) (ofZ_add _ _)) (ofZ_add _ _)

theorem trPxx : Eqv (thAX (-t + -R.lnat 799 + R.lnat 7) * psiC20 (-t + -R.lnat 799 + R.lnat 1))
    (-(ofR (R.ofQ (mq 800)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * (OX t * psiC20 t)))) := by
  have hx : Eqv (psiX5 (-t + -R.lnat 799 + R.lnat 7))
      (ofR (R.ofQ 2) * ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 4))) * psiX5 (t + R.lnat 3)) :=
    eqv_trans (psiX5_respects (e8a7 t)) (eqv_trans (psi5_transform _) (mul_respects (half19 t)
      (psiX5_respects (e8a8 t))))
  have hx3 : Eqv (psiX5 (-t + -R.lnat 799 + R.lnat 7 + R.lnat 3))
      (ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 4))) * psiX5 t) :=
    eqv_trans (psiX5_respects (e8a9 t)) (eqv_trans (psi5_transform _) (mul_respects (eqv_refl _)
      (psiX5_respects (e8a10 t))))
  have hc : Eqv (psiC20 (-t + -R.lnat 799 + R.lnat 1))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 19))) * psiC20 t) :=
    eqv_trans (psiC20_respects (e8a11 t)) (eqv_trans (psi20_transform _) (mul_respects (eqv_refl _)
      (psiC20_respects (e8a12 t))))
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (neg_respects (add_respects (add_respects hx hx3) hx3)))
    hc) (eqv_trans (pxx_alg _ _ _ _ _) (eqv_trans (neg_respects (mul_respects (mul_respects (eqv_refl _)
      (e8expC t _ _ 3 2 200 (e8x5 t) (by decide))) (eqv_refl _))) (pxx_cst _ _)))

end Tr

/-! ## The functional equation -/

theorem P800_respects {t t' : R} (h : R.Eqv t t') : Eqv (P800 t) (P800 t') := by
  have r : ∀ K, R.Eqv (t + R.lnat K) (t' + R.lnat K) := fun K => R.add_respects h (R.eqv_refl _)
  have r3 : R.Eqv (t + R.lnat 7 + R.lnat 3) (t' + R.lnat 7 + R.lnat 3) := R.add_respects (r 7) (R.eqv_refl _)
  unfold P800
  exact add5_respects (mul_respects (eqv_refl _) (mul_respects (thAt_respects (r 7)) (psiC4_respects (r 1))))
    (mul_respects (eqv_refl _) (mul_respects (thAt_respects (r 7)) (mul_respects (eqv_refl _) (psiC4_respects (r 49)))))
    (mul_respects (eqv_refl _) (mul_respects (thAt_respects (r 199)) (psiC4_respects (r 1))))
    (mul_respects (eqv_refl _) (mul_respects (thAt_respects (r 199)) (mul_respects (eqv_refl _) (psiC4_respects (r 49)))))
    (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _) (neg_respects (add_respects (add_respects
      (psiX5_respects (r 7)) (psiX5_respects r3)) (psiX5_respects r3)))) (psiC20_respects (r 1))))

theorem F800_respects {t t' : R} (h : R.Eqv t t') : Eqv (F800 t) (F800 t') :=
  mul_respects (eqv_refl _) (P800_respects h)

theorem e8zprod (a b c : Nat) (h : a = b * c) : Eqv (ofR (R.ofQ (mq a))) (ofR (R.ofQ (mq b)) * ofZ (c : Int)) := by
  subst h
  exact eqv_trans (show Eqv (ofR (R.ofQ (mq (b * c)))) (ofZ ((b * c : Nat) : Int)) from eqv_refl _)
    (by rw [show ((b * c : Nat) : Int) = (b : Int) * (c : Int) by push_cast; iring]; exact ofZ_mul _ _)

theorem e8T1 (W z5 E A B : Cx) (hW : Eqv (ofR (R.ofQ (mq 20000))) (W * (z5 * z5))) :
    Eqv (ofZ (-1) * (ofR (R.ofQ (mq 20000)) * (E * (A * B)))) (-(W * (E * (z5 * (A * (z5 * B)))))) := by
  refine eqv_trans (mul_respects (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)) (mul_respects hW (eqv_refl _))) ?_
  exact CE.eqv [W, z5, E, A, B]
    (e1 := .mul (.neg (.const 1)) (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.mul (.var 3) (.mul (.var 1) (.var 4)))))))
    (fun v => by cering) (fun v => by cering)

theorem e8T2 (z3 zm3 W E A B : Cx) (h : Eqv zm3 (-z3)) :
    Eqv (z3 * (W * (E * (A * B)))) (-(W * (E * (zm3 * (A * B))))) := by
  refine eqv_trans ?_ (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_symm h) (eqv_refl _)))))
  exact CE.eqv [z3, W, E, A, B] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
    (e2 := .neg (.mul (.var 1) (.mul (.var 2) (.mul (.neg (.var 0)) (.mul (.var 3) (.var 4))))))
    (fun v => by cering) (fun v => by cering)

theorem e8T3 (z3 zm3 W z5 E A B : Cx) (h : Eqv zm3 (-z3)) (hW : Eqv (ofR (R.ofQ (mq 4000))) (W * z5)) :
    Eqv (z3 * (ofR (R.ofQ (mq 4000)) * (E * (A * B)))) (-(W * (E * (zm3 * (A * (z5 * B)))))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hW (eqv_refl _))) (eqv_trans ?_
    (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_symm h) (eqv_refl _))))))
  exact CE.eqv [z3, W, z5, E, A, B]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.mul (.var 4) (.var 5)))))
    (e2 := .neg (.mul (.var 1) (.mul (.var 3) (.mul (.neg (.var 0)) (.mul (.var 4) (.mul (.var 2) (.var 5)))))))
    (fun v => by cering) (fun v => by cering)

theorem e8T4 (W z1 E A B : Cx) (h5 : Eqv (ofZ (-5) * ofR (R.ofQ (mq 160))) (-(W * z1))) :
    Eqv (ofZ (-5) * (ofR (R.ofQ (mq 160)) * (E * (A * B)))) (-(W * (E * (z1 * (A * B))))) := by
  refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects h5 (eqv_refl _)) ?_)
  exact CE.eqv [W, z1, E, A, B] (e1 := .mul (.neg (.mul (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 3) (.var 4))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.mul (.var 3) (.var 4))))))
    (fun v => by cering) (fun v => by cering)

theorem e8T5 (z1 W E X : Cx) : Eqv (z1 * -(W * (E * X))) (-(W * (E * (z1 * X)))) :=
  CE.eqv [z1, W, E, X] (e1 := .mul (.var 0) (.neg (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (e2 := .neg (.mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3))))) (fun v => by cering) (fun v => by cering)

theorem e8perm (W E r1 r2 r3 r4 r5 : Cx) :
    Eqv (-(W * (E * r4)) + -(W * (E * r2)) + -(W * (E * r3)) + -(W * (E * r1)) + -(W * (E * r5)))
      (-(W * (E * (r1 + r2 + r3 + r4 + r5)))) :=
  CE.eqv [W, E, r1, r2, r3, r4, r5]
    (e1 := .add (.add (.add (.add (.neg (.mul (.var 0) (.mul (.var 1) (.var 5)))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 3)))))
      (.neg (.mul (.var 0) (.mul (.var 1) (.var 4))))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 2)))))
      (.neg (.mul (.var 0) (.mul (.var 1) (.var 6)))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.add (.add (.add (.add (.var 2) (.var 3)) (.var 4)) (.var 5)) (.var 6)))))
    (fun v => by cering) (fun v => by cering)

theorem e8h5 : Eqv (ofZ (-5) * ofR (R.ofQ (mq 160))) (-(ofR (R.ofQ (mq 800)) * ofZ 1)) := by
  refine eqv_trans (mul_respects (ofZ_negE 5) (eqv_refl _)) (eqv_trans (CE.eqv [ofZ 5, ofR (R.ofQ (mq 160))]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 1) (.var 0))) (fun v => by cering)
    (fun v => by cering)) (neg_respects ?_))
  exact eqv_trans (eqv_symm (e8zprod 800 160 5 (by decide))) (e8zprod 800 800 1 (by decide))

/-- **`P800(1/(800y)) = −800 y² Q800(y)`**. -/
theorem P800_transform (t : R) :
    Eqv (P800 (-t + -R.lnat 799)) (-(ofR (R.ofQ (mq 800)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * Q800 t))) := by
  have em3 : Eqv (ofZ (-3)) (-ofZ 3) := ofZ_negE 3
  unfold P800 Q800
  refine eqv_trans (add5_respects (mul_respects (eqv_refl _) (trP1 t)) (mul_respects (eqv_refl _) (trPd1 t))
    (mul_respects (eqv_refl _) (trP1d t)) (mul_respects (eqv_refl _) (trPdd t)) (mul_respects (eqv_refl _) (trPxx t)))
    ?_
  exact eqv_trans (add5_respects
    (e8T1 _ _ _ _ _ (eqv_trans (e8zprod 20000 800 25 (by decide)) (mul_respects (eqv_refl _) (ofZ_mul 5 5))))
    (e8T2 _ _ _ _ _ _ em3) (e8T3 _ _ _ _ _ _ _ em3 (e8zprod 4000 800 5 (by decide))) (e8T4 _ _ _ _ _ e8h5)
    (e8T5 _ _ _ _)) (e8perm _ _ _ _ _ _ _)

/-- **The theta transformation of `y² = x³ − 25x`**: `F₈₀₀(1/(800y)) = −800 y² F₈₀₀(y)` at `y = e^t`. -/
theorem F800_transform (t : R) :
    Eqv (F800 (-t + -R.lnat 799)) (-(ofR (R.ofQ (mq 800)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * F800 t))) := by
  unfold F800
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (P800_transform t) (neg_respects (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (tw800 t)))))) ?_
  exact CE.eqv [ofR (R.exp (R.ofQ (mq 2) * t)), P800 t, ofR (R.ofQ (mq 800))]
    (e1 := .mul (.const (invSucc 1)) (.neg (.mul (.var 2) (.mul (.var 0) (.var 1)))))
    (e2 := .neg (.mul (.var 2) (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1)))))
    (fun v => by cering) (fun v => by cering)

/-- **`Φ₈₀₀(u) = F₈₀₀(eᵘ/√800)`** (`√800 = e^{(5/2) log 2 + log 5}`). -/
def Phi800 (u : R) : Cx := F800 (u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1 + R.lnat 4))

/-- **The theta functional equation of `y² = x³ − 25x`**: `Φ₈₀₀(−u) = −e^{2u} Φ₈₀₀(u)` for every real `u`
(root number `−1`). -/
theorem Phi800_feq (u : R) : Eqv (Phi800 (-u)) (-(ofR (R.exp (R.ofQ (mq 2) * u)) * Phi800 u)) := by
  unfold Phi800
  refine eqv_trans (F800_respects (e8g1 u)) (eqv_trans (F800_transform _) (neg_respects ?_))
  have e : Eqv (ofR (R.ofQ (mq 800)) * ofR (R.exp (R.ofQ (mq 2) * (u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1 + R.lnat 4)))))
      (ofR (R.exp (R.ofQ (mq 2) * u))) := by
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)
    exact R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat 799)) (R.eqv_refl _)) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (e8g2 u)))
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects e (eqv_refl _))

end Cx

end TDLean.Constructive
