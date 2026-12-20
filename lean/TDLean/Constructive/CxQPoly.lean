/-
  TDLean.Constructive.CxQPoly -- **polynomial identities over `RE` with rational coefficients**.

  The `RE.eqv` route reads every variable as a rational `v i = num/den` and clears the
  denominators, so an identity in many variables of moderate degree (the real and imaginary parts
  of a complex identity) becomes an enormous integer identity. Here the variables stay atoms and
  only the coefficients are rationals, as in `PureReal.QPoly`:

  * `QP.Poly`: `(coefficient, monomial)` pairs, the monomials (`TDLean.IR.Mon`, sorted lists of
    variable indices) sorted by `IR.Mon.cmp`, like terms merged, zero coefficients dropped;
  * the normal form `QP.qnf : RE → Poly` of an expression without `|·|`, sound up to `Q.Eqv`
    (`QP.evalP_qnf`);
  * **`QP.qcheck e₁ e₂`**: the normal form of `e₁ − e₂` is empty, a Boolean the kernel computes
    (`by decide`); it gives `e₁ = e₂` at every rational point (`QP.qcheck_sound`), hence for reals
    (`RE.eqvQ`).

  No Mathlib.
-/
import TDLean.Constructive.RAlg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace QP

open TDLean.IR (Mon)

/-- Small identities in `Q`, by clearing denominators. -/
local macro "qe" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))

/-! ### Monomials -/

/-- `∏ v i` over the indices listed. -/
def qmon (v : Nat → Q) : Mon → Q
  | [] => 1
  | i :: m => v i * qmon v m

theorem qmon_ins (v : Nat → Q) (i : Nat) : ∀ m, Eqv (qmon v (IR.Mon.ins i m)) (v i * qmon v m)
  | [] => eqv_refl _
  | w :: m => by
    unfold IR.Mon.ins
    cases Nat.ble i w with
    | true => exact eqv_refl _
    | false =>
      show Eqv (v w * qmon v (IR.Mon.ins i m)) (v i * (v w * qmon v m))
      refine eqv_trans (mul_respects (eqv_refl _) (qmon_ins v i m)) ?_
      generalize v w = a; generalize v i = b; generalize qmon v m = c; qe

theorem qmon_mul (v : Nat → Q) (m₂ : Mon) : ∀ m₁, Eqv (qmon v (IR.Mon.mul m₁ m₂)) (qmon v m₁ * qmon v m₂)
  | [] => by show Eqv (qmon v m₂) (1 * qmon v m₂); generalize qmon v m₂ = a; qe
  | i :: m => by
    show Eqv (qmon v (IR.Mon.ins i (IR.Mon.mul m m₂))) (v i * qmon v m * qmon v m₂)
    refine eqv_trans (qmon_ins v i _) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (qmon_mul v m₂ m)) ?_
    generalize v i = a; generalize qmon v m = b; generalize qmon v m₂ = c; qe

/-! ### Polynomials -/

abbrev Poly := List (Q × Mon)

def evalP (v : Nat → Q) : Poly → Q
  | [] => 0
  | (c, m) :: p => c * qmon v m + evalP v p

/-- A zero coefficient. -/
def qz (c : Q) : Bool := c.num == 0

theorem eqv_zero_of_qz {c : Q} (h : qz c = true) : Eqv c 0 := by
  have h' : c.num = 0 := of_decide_eq_true (by unfold qz at h; exact h)
  show c.num * 1 = 0 * c.den
  rw [h', Int.zero_mul, Int.zero_mul]

/-- `((c, m) :: p) + q`, by merging; `ap` is `padd p`, so that both recursions are structural. -/
def addAux (c : Q) (m : Mon) (p : Poly) (ap : Poly → Poly) : Poly → Poly
  | [] => (c, m) :: p
  | (d, n) :: q =>
    match IR.Mon.cmp m n with
    | .lt => (c, m) :: ap ((d, n) :: q)
    | .gt => (d, n) :: addAux c m p ap q
    | .eq => if qz (c + d) then ap q else (c + d, m) :: ap q

def padd : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: p, q => addAux c m p (padd p) q

def pneg : Poly → Poly
  | [] => []
  | (c, m) :: p => (-c, m) :: pneg p

def pmulT (c : Q) (m : Mon) : Poly → Poly
  | [] => []
  | (d, n) :: p => (c * d, IR.Mon.mul m n) :: pmulT c m p

def pmul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => padd (pmulT c m q) (pmul p q)

def pconst (c : Q) : Poly := if qz c then [] else [(c, [])]

theorem evalP_addAux (v : Nat → Q) (c : Q) (m : Mon) (p : Poly) (ap : Poly → Poly)
    (hap : ∀ r, Eqv (evalP v (ap r)) (evalP v p + evalP v r)) :
    ∀ q, Eqv (evalP v (addAux c m p ap q)) (c * qmon v m + evalP v p + evalP v q)
  | [] => by
    show Eqv (c * qmon v m + evalP v p) (c * qmon v m + evalP v p + 0)
    generalize c * qmon v m = a; generalize evalP v p = b; qe
  | (d, n) :: q => by
    unfold addAux
    cases hc : IR.Mon.cmp m n with
    | lt =>
      show Eqv (c * qmon v m + evalP v (ap ((d, n) :: q))) _
      refine eqv_trans (add_respects (eqv_refl _) (hap _)) ?_
      generalize c * qmon v m = a; generalize evalP v p = b; generalize evalP v ((d, n) :: q) = e; qe
    | gt =>
      show Eqv (d * qmon v n + evalP v (addAux c m p ap q))
        (c * qmon v m + evalP v p + (d * qmon v n + evalP v q))
      refine eqv_trans (add_respects (eqv_refl _) (evalP_addAux v c m p ap hap q)) ?_
      generalize c * qmon v m = a; generalize evalP v p = b; generalize d * qmon v n = e
      generalize evalP v q = f; qe
    | eq =>
      have hmn := IR.Mon.eq_of_cmp hc
      subst hmn
      show Eqv (evalP v (if qz (c + d) then ap q else (c + d, m) :: ap q))
        (c * qmon v m + evalP v p + (d * qmon v m + evalP v q))
      have key : Eqv (c * qmon v m + evalP v p + (d * qmon v m + evalP v q))
          ((c + d) * qmon v m + (evalP v p + evalP v q)) := by
        generalize qmon v m = a; generalize evalP v p = b; generalize evalP v q = e; qe
      refine eqv_trans ?_ (eqv_symm key)
      cases hz : qz (c + d) with
      | true =>
        show Eqv (evalP v (ap q)) _
        refine eqv_trans (hap q) ?_
        have h0 := eqv_zero_of_qz hz
        refine eqv_trans ?_ (add_respects (mul_respects (eqv_symm h0) (eqv_refl _)) (eqv_refl _))
        generalize qmon v m = a; generalize evalP v p + evalP v q = b; qe
      | false =>
        show Eqv ((c + d) * qmon v m + evalP v (ap q)) _
        exact add_respects (eqv_refl _) (hap q)

theorem evalP_padd (v : Nat → Q) : ∀ p q, Eqv (evalP v (padd p q)) (evalP v p + evalP v q)
  | [], q => by show Eqv (evalP v q) (0 + evalP v q); generalize evalP v q = a; qe
  | (c, m) :: p, q => by
    refine eqv_trans (evalP_addAux v c m p (padd p) (evalP_padd v p) q) ?_
    show Eqv _ (c * qmon v m + evalP v p + evalP v q)
    exact eqv_refl _

theorem evalP_pneg (v : Nat → Q) : ∀ p, Eqv (evalP v (pneg p)) (-evalP v p)
  | [] => by show Eqv (0 : Q) (-0); decide
  | (c, m) :: p => by
    show Eqv (-c * qmon v m + evalP v (pneg p)) (-(c * qmon v m + evalP v p))
    refine eqv_trans (add_respects (eqv_refl _) (evalP_pneg v p)) ?_
    generalize qmon v m = a; generalize evalP v p = b; qe

theorem evalP_pmulT (v : Nat → Q) (c : Q) (m : Mon) :
    ∀ p, Eqv (evalP v (pmulT c m p)) (c * qmon v m * evalP v p)
  | [] => by show Eqv (0 : Q) (c * qmon v m * 0); generalize qmon v m = a; qe
  | (d, n) :: p => by
    show Eqv (c * d * qmon v (IR.Mon.mul m n) + evalP v (pmulT c m p))
      (c * qmon v m * (d * qmon v n + evalP v p))
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) (qmon_mul v n m)) (evalP_pmulT v c m p)) ?_
    generalize qmon v m = a; generalize qmon v n = b; generalize evalP v p = e; qe

theorem evalP_pmul (v : Nat → Q) (q : Poly) : ∀ p, Eqv (evalP v (pmul p q)) (evalP v p * evalP v q)
  | [] => by show Eqv (0 : Q) (0 * evalP v q); generalize evalP v q = a; qe
  | (c, m) :: p => by
    show Eqv (evalP v (padd (pmulT c m q) (pmul p q))) ((c * qmon v m + evalP v p) * evalP v q)
    refine eqv_trans (evalP_padd v _ _) ?_
    refine eqv_trans (add_respects (evalP_pmulT v c m q) (evalP_pmul v q p)) ?_
    generalize qmon v m = a; generalize evalP v p = b; generalize evalP v q = e; qe

theorem evalP_pconst (v : Nat → Q) (c : Q) : Eqv (evalP v (pconst c)) c := by
  unfold pconst
  cases hz : qz c with
  | true => exact eqv_symm (eqv_zero_of_qz hz)
  | false => show Eqv (c * 1 + 0) c; qe

/-! ### The normal form -/

/-- No `|·|`. -/
def noAbs : RE → Bool
  | .var _ => true
  | .const _ => true
  | .add a b => noAbs a && noAbs b
  | .neg a => noAbs a
  | .mul a b => noAbs a && noAbs b
  | .abs _ => false

def qnf : RE → Poly
  | .var i => [(1, [i])]
  | .const c => pconst c
  | .add a b => padd (qnf a) (qnf b)
  | .neg a => pneg (qnf a)
  | .mul a b => pmul (qnf a) (qnf b)
  | .abs _ => []

theorem evalP_qnf (v : Nat → Q) : ∀ e : RE, noAbs e = true → Eqv (evalP v (qnf e)) (e.ev v)
  | .var i, _ => by show Eqv (1 * (v i * 1) + 0) (v i); generalize v i = a; qe
  | .const c, _ => evalP_pconst v c
  | .add a b, h => by
    have h' : noAbs a = true ∧ noAbs b = true := by
      simp only [noAbs, Bool.and_eq_true] at h; exact h
    exact eqv_trans (evalP_padd v _ _) (add_respects (evalP_qnf v a h'.1) (evalP_qnf v b h'.2))
  | .neg a, h => eqv_trans (evalP_pneg v _) (neg_respects (evalP_qnf v a h))
  | .mul a b, h => by
    have h' : noAbs a = true ∧ noAbs b = true := by
      simp only [noAbs, Bool.and_eq_true] at h; exact h
    exact eqv_trans (evalP_pmul v _ _) (mul_respects (evalP_qnf v a h'.1) (evalP_qnf v b h'.2))
  | .abs _, h => by simp only [noAbs] at h; exact Bool.noConfusion h

def isNil : Poly → Bool
  | [] => true
  | _ :: _ => false

/-- **The check**: no `|·|`, and `e₁ − e₂` normalises to `0`. -/
def qcheck (e1 e2 : RE) : Bool := noAbs e1 && noAbs e2 && isNil (qnf (.add e1 (.neg e2)))

theorem qcheck_sound {e1 e2 : RE} (h : qcheck e1 e2 = true) (v : Nat → Q) :
    Eqv (e1.ev v) (e2.ev v) := by
  have h' : (noAbs e1 = true ∧ noAbs e2 = true) ∧ isNil (qnf (.add e1 (.neg e2))) = true := by
    simp only [qcheck, Bool.and_eq_true] at h; exact h
  have hn : noAbs (.add e1 (.neg e2)) = true := by
    simp only [noAbs, Bool.and_eq_true]; exact ⟨h'.1.1, h'.1.2⟩
  have hd := evalP_qnf v _ hn
  have h0 : Eqv (evalP v (qnf (.add e1 (.neg e2)))) 0 := by
    revert h'; cases qnf (.add e1 (.neg e2)) with
    | nil => intro _; exact eqv_refl _
    | cons _ _ => intro h'; exact Bool.noConfusion h'.2
  have hz : Eqv (e1.ev v + -(e2.ev v)) 0 := eqv_trans (eqv_symm hd) h0
  have : Eqv (e1.ev v) (e1.ev v + -(e2.ev v) + e2.ev v) := by
    generalize e1.ev v = a; generalize e2.ev v = b; qe
  refine eqv_trans this (eqv_trans (add_respects hz (eqv_refl _)) ?_)
  generalize e2.ev v = b; qe

end QP

/-- **An identity of reals by rational normal forms**: `RE.eqv` with the check `QP.qcheck`. -/
theorem RE.eqvQ (l : List R) {e1 e2 : RE} (h : QP.qcheck e1 e2 = true) :
    R.Eqv (e1.toR (RE.env l)) (e2.toR (RE.env l)) :=
  RE.eqv l fun v => QP.qcheck_sound h v

end TDLean.Constructive
