/-
  TDLean.PureReal.CTuringPartial308 -- **H329: Turing's bound with a partial list of zeros, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringPartial` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave429.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMomPartial308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem tp_lo {X L A B E : R} (hL : R.Le L X) (h : R.Le (R.abs (X + -A + -B)) E) : R.Le (L + -A + -B) E :=
  R.le_trans (R.add_le_add (R.add_le_add hL (R.le_refl _)) (R.le_refl _)) (R.le_trans (R.le_abs_self' _) h)

theorem tp_hi {X U A B E : R} (hU : R.Le X U) (h : R.Le (R.abs (X + -A + -B)) E) : R.Le (-E) (U + -A + -B) := by
  refine R.le_trans (R.neg_le_neg h) (R.le_trans ?_ (R.add_le_add (R.add_le_add hU (R.le_refl _)) (R.le_refl _)))
  refine R.le_trans (R.neg_le_neg (R.neg_le_abs _)) (R.le_of_eqv ?_)
  exact RE.eqvQ [X + -A + -B] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (by decide +kernel)

end C

end TDLean.PureReal
