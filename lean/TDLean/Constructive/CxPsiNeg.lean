/-
  TDLean.Constructive.CxPsiNeg -- **W903: enclosures of `e^{−y}` at rationals (local copy)** (Move 10, digamma
  identity, stage D, part 4).

  The evaluator of CxXiEval (`expLo`, `expHi`, `negLo`, `negHi`) cannot be imported next to CxEulerVal (both chains
  define `Cx.wQ`), so this module repeats it from CxExpFix under the prefix `pn`, without the cut-off at `y = 40`:
  * `Cx.pnEnc_spec`: `pnExpLo x K ≤ e^x ≤ pnExpHi x K` under `pnExpOK x K`;
  * **`Cx.pnLo_spec`**, **`Cx.pnHi_spec`**: `pnLo y ≤ e^{−y} ≤ pnHi y` under the Boolean checks `pnLoOK y`, `pnHiOK y`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExpFix

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The working precision `2^{−80}`. -/
abbrev pnP : Nat := 80

abbrev pnExpLo (x : Q) (K : Nat) : Q := rdn pnP ((stepLo pnP x K).2 + -(tm (mq (R.bound (R.ofQ x))) K))
abbrev pnExpHi (x : Q) (K : Nat) : Q := rup pnP ((stepHi pnP x K).2 + tm (mq (R.bound (R.ofQ x))) K)

def pnExpOK (x : Q) (K : Nat) : Bool := decide (Q.Le 0 x) && decide (2 * R.bound (R.ofQ x) ≤ K)

theorem pnEnc_spec {x : Q} {K : Nat} (h : pnExpOK x K = true) :
    R.Le (R.ofQ (pnExpLo x K)) (R.exp (R.ofQ x)) ∧ R.Le (R.exp (R.ofQ x)) (R.ofQ (pnExpHi x K)) := by
  simp only [pnExpOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le (rdn_le pnP _)) (exp_lo_step h.1 pnP h.2),
    R.le_trans (exp_hi_step h.1 pnP h.2) (R.ofQ_le (rup_ge pnP _))⟩

/-- Series length. -/
abbrev pnK (y : Q) : Nat := 2 * R.bound (R.ofQ y) + 30

/-- `1/h` for `h > 0` (else `0`). -/
def pnInv (h : Q) : Q := if hp : 0 < h.num then ⟨(h.den : Int), h.num.toNat, by omega⟩ else 0

def pnLo (y : Q) : Q := rdn pnP (pnInv (pnExpHi y (pnK y)))
def pnHi (y : Q) : Q := rup pnP (pnInv (pnExpLo y (pnK y)))

def pnLoOK (y : Q) : Bool :=
  pnExpOK y (pnK y) && decide (Q.Le (pnLo y * pnExpHi y (pnK y)) 1) && decide (Q.Le 0 (pnLo y))
def pnHiOK (y : Q) : Bool :=
  pnExpOK y (pnK y) && decide (Q.Le 1 (pnHi y * pnExpLo y (pnK y))) && decide (Q.Le 0 (pnHi y))

theorem pnLo_spec {y : Q} (h : pnLoOK y = true) : R.Le (R.ofQ (pnLo y)) (R.exp (-R.ofQ y)) := by
  simp only [pnLoOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact exp_neg_lo (pnEnc_spec h1).2 h2 h3

theorem pnHi_spec {y : Q} (h : pnHiOK y = true) : R.Le (R.exp (-R.ofQ y)) (R.ofQ (pnHi y)) := by
  simp only [pnHiOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact exp_neg_hi (pnEnc_spec h1).1 h2 h3

end Cx

end TDLean.Constructive
