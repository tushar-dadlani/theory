/-
  TDLean.PureReal.CTuringDom308 -- **H332: the Stirling domains of Turing's rectangle, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringDom` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave432.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringUC308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- Points of the right half are in the strip domain. -/
theorem rHalf_FD {r : Rct} {M : Nat} (hM : r.Bd M) (h4M : Q.Le (Q.abs (invSucc 3)) (qn M))
    (hx2 : Q.Lt (invSucc 3) r.x2) {k : Nat} (hk : Q.Le (invSucc k) r.y1) {w : C} (hw : (rHalf r hx2).In w) :
    FD (2 * 1 + 1) (M + M) k w := by
  refine ⟨hw.1.1, in_norm_le (rHalf_bd hM h4M hx2) hw, ?_⟩
  have him : R.Eqv (w + -hf).im w.im := RE.eqvQ [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    (by decide +kernel)
  exact R.le_trans (R.ofQ_le hk) (R.le_trans hw.2.1 (R.le_trans (R.le_of_eqv (R.eqv_symm him)) (im_le_norm _)))

end C

end TDLean.PureReal
