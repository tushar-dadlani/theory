/-
  TDLean.PureReal.CTuringCert308 -- **H330: Turing's completeness criterion, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringCert` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave430.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringPartial308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem pi_nonneg' : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by decide)) R.two_le_piM

/-- `Nf < N` gives `Nf + 1 ≤ N`. -/
theorem tc_succ_le {a b : Z} (h : Z.Lt a b) : Z.Le (a + 1) b :=
  show (a.p + 1) + b.n ≤ b.p + (a.n + 0) from (Nat.succ_add a.p b.n).symm ▸ h

/-- **The integer step**: `L − 2I − h(P − Nπ) ≤ E` and `E + 2I + hP − L < (N_f + 1) hπ` give `N ≤ N_f`. -/
theorem turing_cert_alg {L I h E P : R} {N Nf : Z}
    (hlo : R.Le (L + -(I + I) + -(h * (P + -(R.ofQ (Q.ofZ N) * R.pi)))) E) (hh : R.Le (R.ofQ 0) h)
    (hcrit : R.Lt (E + (I + I) + h * P + -L) (R.ofQ (Q.ofZ (Nf + 1)) * (h * R.pi))) : Z.Le N Nf := by
  cases Z.decLe N Nf with
  | isTrue h1 => exact h1
  | isFalse h1 =>
    exfalso
    have hhp : R.Le (R.ofQ 0) (h * R.pi) := R.mul_nonneg hh pi_nonneg'
    have a1 : R.Le (R.ofQ (Q.ofZ (Nf + 1)) * (h * R.pi)) (R.ofQ (Q.ofZ N) * (h * R.pi)) :=
      R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (tc_succ_le (Z.lt_of_not_le h1)))) hhp
    have e1 : R.Eqv (R.ofQ (Q.ofZ N) * (h * R.pi))
        (L + -(I + I) + -(h * (P + -(R.ofQ (Q.ofZ N) * R.pi))) + (E + (I + I) + h * P + -L) + -E) :=
      RE.eqvQ [L, I, h, E, P, R.pi, R.ofQ (Q.ofZ N)]
        (e1 := .mul (.var 6) (.mul (.var 2) (.var 5)))
        (e2 := .add (.add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 1))))
            (.neg (.mul (.var 2) (.add (.var 4) (.neg (.mul (.var 6) (.var 5)))))))
          (.add (.add (.add (.var 3) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 4))) (.neg (.var 0)))) (.neg (.var 3)))
        (by decide +kernel)
    have e2 : R.Eqv (E + (E + (I + I) + h * P + -L) + -E) (E + (I + I) + h * P + -L) :=
      RE.eqvQ [L, I, h, E, P]
        (e1 := .add (.add (.var 3) (.add (.add (.add (.var 3) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 4))) (.neg (.var 0))))
          (.neg (.var 3)))
        (e2 := .add (.add (.add (.var 3) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 4))) (.neg (.var 0)))
        (by decide +kernel)
    have a2 : R.Le (R.ofQ (Q.ofZ N) * (h * R.pi)) (E + (I + I) + h * P + -L) :=
      R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.add_le_add hlo (R.le_refl _)) (R.le_refl (-E)))
        (R.le_of_eqv e2))
    exact R.not_lt_of_le (R.le_trans a1 a2) hcrit

end C

end TDLean.PureReal
