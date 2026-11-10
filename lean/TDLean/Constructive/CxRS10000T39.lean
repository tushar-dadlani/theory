/-
  TDLean.Constructive.CxRS10000T39 -- **the inverse checks of term `39` by ranges**: `invsR`, the check of `invsOK` on `[a, a + m)`, and `invsOK t iw (a + m) = invsOK t iw a && invsR t iw a m` (`invsOK_add`).

  Split out of `CxRS10000` so that no Lean process needs more than about 5 GB of resident memory (the single
  module of 374 kernel calls reached 8 GB). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRS10000D

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The checks of `invsOK` for the indices `a, …, a + m − 1`. -/
def invsR (t : Q) (iw : List CQ) (a : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => invsR t iw a m && decide (Q.Eqv (qcMul (iw.getD (a + m) qc0) (wkq t (a + m))).1 1) &&
      decide (Q.Eqv (qcMul (iw.getD (a + m) qc0) (wkq t (a + m))).2 0)

theorem invsOK_add (t : Q) (iw : List CQ) (a : Nat) : ∀ m, invsOK t iw (a + m) = (invsOK t iw a && invsR t iw a m)
  | 0 => by simp [invsR]
  | m + 1 => by
    show (invsOK t iw (a + m) && decide (Q.Eqv (qcMul (iw.getD (a + m) qc0) (wkq t (a + m))).1 1) &&
        decide (Q.Eqv (qcMul (iw.getD (a + m) qc0) (wkq t (a + m))).2 0)) =
      (invsOK t iw a && (invsR t iw a m && decide (Q.Eqv (qcMul (iw.getD (a + m) qc0) (wkq t (a + m))).1 1) &&
        decide (Q.Eqv (qcMul (iw.getD (a + m) qc0) (wkq t (a + m))).2 0)))
    rw [invsOK_add t iw a m]; simp only [Bool.and_assoc]

end Cx

end TDLean.Constructive
