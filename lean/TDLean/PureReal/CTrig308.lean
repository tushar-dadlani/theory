/-
  TDLean.PureReal.CTrig308 -- **H146: `sin` and `cos` shifted by `π`, their period `2π`, and `cis`, with no axioms
  at all** (the parts of `TDLean.Constructive.Pi` and `Complex` the height-308 chain uses).

  * `sin (x + π) = −sin x`, `cos (x + π) = −cos x` (`R.sin_add_pi`, `R.cos_add_pi`) from the addition laws and
    `cos π = −1`, `sin π = 0`; hence period `2π` (`R.sin_periodic`, `R.cos_periodic`).
  * `cis x = cos x + i sin x` (`C.cis`), Euler's identity `cis π + 1 = 0` (`C.cis_pi_add_one`), and
    `e^{ix} = cis x` for the tower's `C.cexp` (`C.cexp_I_mul`).

  Guards: `TDLean/Audit/PureRealWave186.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTaylor
import TDLean.PureReal.QPoly
import TDLean.PureReal.CLineFull
import TDLean.PureReal.PiDef

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **`sin (x + π) = −sin x`.** -/
theorem R.sin_add_pi (x : R) : R.Eqv (R.sin (x + R.pi)) (-R.sin x) :=
  R.eqv_trans (R.sin_add x R.pi) (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) R.cos_pi) (R.mul_respects (R.eqv_refl _) R.sin_pi))
    (RE.eqvQ [R.sin x, R.cos x] (e1 := .add (.mul (.var 0) (.neg (.const 1)))
      (.mul (.var 1) (.const 0))) (e2 := .neg (.var 0)) (by decide +kernel)))

/-- **`cos (x + π) = −cos x`.** -/
theorem R.cos_add_pi (x : R) : R.Eqv (R.cos (x + R.pi)) (-R.cos x) :=
  R.eqv_trans (R.cos_add x R.pi) (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) R.cos_pi)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) R.sin_pi)))
    (RE.eqvQ [R.sin x, R.cos x] (e1 := .add (.mul (.var 1) (.neg (.const 1)))
      (.neg (.mul (.var 0) (.const 0)))) (e2 := .neg (.var 1)) (by decide +kernel)))

theorem R.add_assoc_eqv (x a : R) : R.Eqv (x + (a + a)) ((x + a) + a) :=
  RE.eqvQ [x, a] (e1 := .add (.var 0) (.add (.var 1) (.var 1)))
    (e2 := .add (.add (.var 0) (.var 1)) (.var 1)) (by decide +kernel)

/-- **`sin` has period `2π`.** -/
theorem R.sin_periodic (x : R) : R.Eqv (R.sin (x + (R.pi + R.pi))) (R.sin x) :=
  R.eqv_trans (R.sin_respects (R.add_assoc_eqv x R.pi)) (R.eqv_trans (R.sin_add_pi _)
    (R.eqv_trans (R.neg_respects (R.sin_add_pi x)) (C.R.neg_neg_eqv _)))

/-- **`cos` has period `2π`.** -/
theorem R.cos_periodic (x : R) : R.Eqv (R.cos (x + (R.pi + R.pi))) (R.cos x) :=
  R.eqv_trans (R.cos_respects (R.add_assoc_eqv x R.pi)) (R.eqv_trans (R.cos_add_pi _)
    (R.eqv_trans (R.neg_respects (R.cos_add_pi x)) (C.R.neg_neg_eqv _)))

namespace C

/-- **`cis x = cos x + i sin x`.** -/
def cis (x : R) : C := ⟨R.cos x, R.sin x⟩

/-- **Euler's identity**: `cis π + 1 = 0`. -/
theorem cis_pi_add_one : Eqv (cis R.pi + ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  ⟨R.eqv_trans (R.add_respects R.cos_pi (R.eqv_refl _)) (RE.eqvQ []
      (e1 := .add (.neg (.const 1)) (.const 1)) (e2 := .const 0) (by decide +kernel)),
    R.eqv_trans (R.add_respects R.sin_pi (R.eqv_refl _)) (RE.eqvQ []
      (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel))⟩

/-- **On the imaginary axis `e^{ix} = cis x`.** -/
theorem cexp_I_mul (x : R) : Eqv (cexp ⟨R.ofQ 0, x⟩) (cis x) :=
  ⟨R.eqv_trans (R.add_respects (R.mul_respects R.exp_zero (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))))
      (RE.eqvQ [R.cos x, R.sin x] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (e2 := .var 0) (by decide +kernel)),
    R.eqv_trans (R.add_respects (R.mul_respects R.exp_zero (R.eqv_refl _))
      (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)))
      (RE.eqvQ [R.cos x, R.sin x] (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
        (e2 := .var 1) (by decide +kernel))⟩

end C

end TDLean.PureReal
