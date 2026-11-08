/-
  TDLean.PureReal.CZetaLine308 -- **H189: the one-step Lipschitz bound of `ζ` away from the pole, with no axioms at
  all** (the parts of `TDLean.Constructive.CxZetaLine` the height-308 chain uses).

  The remainder `n1 (ζ(s+h) − ζ(s) − ζ'(s)h) ≤ zpC (n1 h)²` for `n1 h ≤ 1/(4j+4)` (`C.zetaC_rem`), hence
  `n1 (ζ(s+h) − ζ(s)) ≤ zLip · n1 h` with `zLip = (2(k+1))² + etaDB + zpC` (`C.zetaC_lip`).

  Guards: `TDLean/Audit/PureRealWave229.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaMisc

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **The remainder of `ζ`** away from the pole: `≤ zpC (n1 h)²` for `n1 h ≤ 1/(4j+4)`. -/
theorem zetaC_rem {j S k : Nat} {s h : C} (hs : CDom j S k s) (hsh : CDom j S k (s + h))
    (hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (n1 (zetaC j S (s + h) hsh.1.1 hsh.1.2 ⟨k, hsh.2⟩ + -zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩ +
      -(zetaCD j S k s hs * h))) (R.ofQ (qn (zpC j S k)) * (n1 h * n1 h)) := by
  have r1 := inv_rem hs.2 hsh.2
  have r2 := eta_rem hs.1.1 hs.1.2 hsh.1.1 hsh.1.2 hh
  refine R.le_of_eqv_of_le (n1_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans
    (n1_add_le _ _) (R.le_trans (R.add_le_add r1 r2) (R.le_of_eqv ?_)))
  generalize n1 h * n1 h = H
  exact RE.eqv [H] (e1 := .add (.mul (.const (qn (pC k))) (.var 0)) (.mul (.const (qn (eC j S))) (.var 0)))
    (e2 := .mul (.const (qn (zpC j S k))) (.var 0)) fun v => by
      show Q.Eqv (qn (pC k) * v 0 + qn (eC j S) * v 0) (qn (pC k + eC j S) * v 0)
      generalize pC k = A; generalize eC j S = B; generalize v 0 = x; pring

/-- The Lipschitz constant `(2(k+1))² + etaDB + zpC`. -/
def zLip (j S k : Nat) : Nat := 2 * (k + 1) * (2 * (k + 1)) + etaDB j S + zpC j S k

def lip_algL : CE := .add (.var 0) (.neg (.var 1))
def lip_algR : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3))

theorem lip_alg (F1 F0 G h : C) : Eqv (F1 + -F0) ((F1 + -F0 + -(G * h)) + G * h) := by
  have e : Eqv (lip_algL.toC [F1, F0, G, h]) (lip_algR.toC [F1, F0, G, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem zlip_q (j S k : Nat) (x : Q) :
    Q.Eqv (qn (zpC j S k) * (1 * x) + qn (2 * (k + 1) * (2 * (k + 1)) + etaDB j S) * x) (qn (zLip j S k) * x) := by
  unfold zLip
  generalize zpC j S k = A; generalize 2 * (k + 1) * (2 * (k + 1)) + etaDB j S = B; pring

/-- **One-step Lipschitz bound**: `n1 (ζ(s+h) − ζ(s)) ≤ zLip · n1 h` away from the pole, `n1 h ≤ 1/(4j+4)`. -/
theorem zetaC_lip {j S k : Nat} {s h : C} (hs : CDom j S k s) (hsh : CDom j S k (s + h))
    (hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (n1 (zetaC j S (s + h) hsh.1.1 hsh.1.2 ⟨k, hsh.2⟩ + -zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩))
      (R.ofQ (qn (zLip j S k)) * n1 h) := by
  have hh0 := n1_nonneg h
  have hh1 : R.Le (n1 h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (Q.invSucc_le_one _))
  refine R.le_of_eqv_of_le (n1_respects (lip_alg _ _ (zetaCD j S k s hs) h)) (R.le_trans
    (n1_add_le _ _) (R.le_trans (R.add_le_add (zetaC_rem hs hsh hh) (R.le_trans (n1_mul_le _ _)
      (R.mul_le_mul_right_r (zetaCD_n1_le hs) hh0))) ?_))
  have hsq : R.Le (n1 h * n1 h) (R.ofQ 1 * n1 h) := R.mul_le_mul_right_r hh1 hh0
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hsq) (R.le_refl _)) ?_
  generalize n1 h = η
  refine R.le_of_eqv (RE.eqv [η] (e1 := .add (.mul (.const (qn (zpC j S k))) (.mul (.const 1)
    (.var 0))) (.mul (.const (qn (2 * (k + 1) * (2 * (k + 1)) + etaDB j S))) (.var 0)))
    (e2 := .mul (.const (qn (zLip j S k))) (.var 0)) fun v => ?_)
  show Q.Eqv (qn (zpC j S k) * (1 * v 0) + qn (2 * (k + 1) * (2 * (k + 1)) + etaDB j S) * v 0) (qn (zLip j S k) * v 0)
  exact zlip_q j S k (v 0)

end C

end TDLean.PureReal
