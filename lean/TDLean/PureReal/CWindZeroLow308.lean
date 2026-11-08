/-
  TDLean.PureReal.CWindZeroLow308 -- **H198: the model at a fixed precision near a side, with no axioms at all** (the
  parts of `TDLean.Constructive.CxWindZeroLow` the height-308 chain uses): the triangle inequality
  `n1 b ≤ n1 a + n1 (a − b)` (`C.ntri2`) and the monic model of `C.scl_approx` at precision `1/(e+1)`
  (`C.herr_e`).

  Guards: `TDLean/Audit/PureRealWave238.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindNonneg308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def ntri2L : CE := .var 1
def ntri2R : CE := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))

/-- The triangle inequality in the form used below. -/
theorem ntri2 (a b : C) : R.Le (n1 b) (n1 a + n1 (a + -b)) := by
  have e : Eqv (ntri2L.toC [a, b]) (ntri2R.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_add_le _ _)
    (R.add_le_add (R.le_refl _) (R.le_of_eqv (n1_neg _))))

section Main
variable {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat)
  (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)

/-- **The model at precision `1/(e+1)`.** -/
theorem herr_e (e : Nat) {z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) :
    R.Le (n1 (F z + -(sclK L' (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1) *
      peval (sclP hB z0 L' hsub (2 * e + 1) (128 * hB.B * (2 * e + 1 + 1) + 1)) z))) (R.ofQ (invSucc e)) := by
  have hN : 128 * hB.B * (2 * e + 1 + 1) ≤ 128 * hB.B * (2 * e + 1 + 1) + 1 + 1 :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  exact R.le_trans (scl_approx hB z0 L' hsub _ _ hz) (R.le_trans (R.add_le_add
    (R.ofQ_le (Q.le_trans (cRw_le _ _) (fracW_le hN))) (R.le_refl _))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double e)))))

end Main

end C

end TDLean.PureReal
