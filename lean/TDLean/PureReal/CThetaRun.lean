/-
  TDLean.PureReal.CThetaRun -- **H122: runs of certified theta pieces, with no axioms at all** (the parts of
  `TDLean.Constructive.CxThetaRun` the RH chain uses): a run is a list of stored pieces `(j, G₀, G₁, G₂)` with
  consecutive `j` from `a`, each passing `C.chkP` (`C.runP`); runs concatenate (`C.runP_append`). The centres
  `1/4 + ib` with `b = 15/8, 45/8, 75/8, 101/8` (`C.bC0` … `C.bC3`).
  Not ported: `runP_get` and `pd0` (off the RH chain; `List.getD` carries `propext`).

  Guards: `TDLean/Audit/PureRealWave162.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaBall

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The centres `w₀ = 1/4 + ib`: `b = 15/8, 45/8, 75/8, 101/8`. -/
def bC0 : Q := Q.frac 15 7
def bC1 : Q := Q.frac 45 7
def bC2 : Q := Q.frac 75 7
def bC3 : Q := Q.frac 101 7

/-- **A run**: consecutive pieces `a, a+1, …`, each checked. -/
noncomputable def runP (b : Q) (ps : List PD) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && chkP b p && ih (a + 1)) ps

theorem runP_nil (b : Q) (a : Nat) : runP b [] a = true := rfl

theorem runP_cons {b : Q} {p : PD} {ps : List PD} {a : Nat} (h1 : p.1 = a) (h2 : chkP b p = true)
    (h3 : runP b ps (a + 1) = true) : runP b (p :: ps) a = true := by
  show (decide (p.1 = a) && chkP b p && runP b ps (a + 1)) = true
  rw [h2, h3, decide_eq_true h1]
  rfl

theorem runP_append (b : Q) (l1 l2 : List PD) : ∀ a, runP b l1 a = true → runP b l2 (a + l1.length) = true →
    runP b (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; exact h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && chkP b p && runP b ps (a + 1)) = true := h1
    have b1 := xe_band h1'
    have b2 := xe_band b1.1
    refine runP_cons (of_decide_eq_true b2.1) b2.2 (ih (a + 1) b1.2 ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by
      rw [Nat.add_assoc, Nat.add_comm 1]; rfl
    rw [e]; exact h2

end C

end TDLean.PureReal
