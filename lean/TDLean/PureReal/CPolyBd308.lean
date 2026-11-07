/-
  TDLean.PureReal.CPolyBd308 -- **H167: the coefficient sum under the Taylor shift, with no axioms at all** (the
  parts of `TDLean.Constructive.CxPolyBd` the height-308 chain uses that `TDLean.PureReal.CPoly` does not already
  have): `S(p) = Σ ‖a_j‖` bounds every coefficient (`C.pcoef_le_S`), is subadditive and scales (`C.pS_padd`,
  `C.pS_pscale`, `C.pS_pmulLin`), and grows under the Taylor shift by at most `(‖c‖+1)^{len p}` (`C.pS_pshift`).
  The value and Lipschitz bounds `C.peval_bound`, `C.peval_lip` are those of `CPoly`.

  Guards: `TDLean/Audit/PureRealWave207.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CKneser308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem pcoef_le_S : ∀ (p : List C) (j : Nat), R.Le (n1 (pcoef p j)) (pS p)
  | [], _ => R.le_of_eqv (n1_zero_eqv (eqv_refl _))
  | a :: p, 0 => R.le_trans (R.le_of_eqv (RE.eqvQ [n1 a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)))
      (R.add_le_add (R.le_refl _) (pS_nonneg p))
  | a :: p, j + 1 => R.le_trans (pcoef_le_S p j) (R.le_trans (R.le_of_eqv (RE.eqvQ [pS p] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) (by decide +kernel))) (R.add_le_add (n1_nonneg a) (R.le_refl _)))

theorem pS_padd : ∀ (p q : List C), R.Le (pS (padd p q)) (pS p + pS q)
  | [], q => R.le_of_eqv (RE.eqvQ [pS q] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (by decide +kernel))
  | a :: p, [] => R.le_of_eqv (RE.eqvQ [pS (a :: p)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel))
  | a :: p, b :: q => R.le_trans (R.add_le_add (n1_add_le a b) (pS_padd p q)) (R.le_of_eqv (RE.eqv
      [n1 a, n1 b, pS p, pS q] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by
        show Q.Eqv (v 0 + v 1 + (v 2 + v 3)) (v 0 + v 2 + (v 1 + v 3))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring))

theorem pS_pscale (c : C) : ∀ (p : List C), R.Le (pS (pscale c p)) (n1 c * pS p)
  | [] => R.le_of_eqv (RE.eqvQ [n1 c] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) (by decide +kernel))
  | a :: p => R.le_trans (R.add_le_add (n1_mul_le c a) (pS_pscale c p)) (R.le_of_eqv (RE.eqvQ [n1 c, n1 a, pS p]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (by decide +kernel)))

theorem pS_pmulLin (c : C) (p : List C) : R.Le (pS (pmulLin c p)) ((n1 c + R.ofQ 1) * pS p) := by
  refine R.le_trans (pS_padd _ _) (R.le_trans (R.add_le_add (pS_pscale c p) (R.le_of_eqv (R.eqv_trans (R.add_respects
    (n1_zero_eqv (eqv_refl _)) (R.eqv_refl _)) (RE.eqvQ [pS p] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      (by decide +kernel))))) (R.le_of_eqv ?_))
  exact RE.eqvQ [n1 c, pS p] (e1 := .add (.mul (.var 0) (.var 1)) (.var 1)) (e2 := .mul (.add (.var 0) (.const 1)) (.var 1))
    (by decide +kernel)

/-- **The Taylor shift grows the coefficient sum by at most `(‖c‖+1)^{len p}`.** -/
theorem pS_pshift (c : C) : ∀ (p : List C), R.Le (pS (pshift p c)) (pS p * R.pw (n1 c + R.ofQ 1) p.length)
  | [] => R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .mul (.const 0) (.const 1)) (by decide +kernel))
  | a :: p => by
    have hc1 : R.Le (R.ofQ 1) (n1 c + R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) (by decide +kernel))) (R.add_le_add (n1_nonneg c) (R.le_refl _))
    have hc0 : R.Le (R.ofQ 0) (n1 c + R.ofQ 1) := R.le_trans (R.ofQ_le (by decide)) hc1
    have ih := pS_pshift c p
    have hP1 := R.pw_ge_one hc1 (p.length + 1)
    refine R.le_trans (pS_padd _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqvQ [n1 a] (e1 := .add (.var 0) (.const 0))
      (e2 := .var 0) (by decide +kernel))) (R.le_trans (pS_pmulLin c _) (R.mul_le_mul_left hc0 ih))) ?_)
    show R.Le _ ((n1 a + pS p) * (R.pw (n1 c + R.ofQ 1) p.length * (n1 c + R.ofQ 1)))
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqvQ [n1 a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      (by decide +kernel))) (R.mul_le_mul_left (n1_nonneg a) hP1)) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqvQ [n1 a, pS p, R.pw (n1 c + R.ofQ 1) p.length, n1 c + R.ofQ 1]
      (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 3) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (by decide +kernel)

end C

end TDLean.PureReal
