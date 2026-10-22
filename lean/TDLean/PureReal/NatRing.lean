/-
  TDLean.PureReal.NatRing -- **`nring`: commutative-semiring identities on `Nat`, decided with no
  axioms** (the R2 core; a replacement for `ring`, whose proofs use `propext`).

  * `NE`: expressions with variables, constants, `+`, `×`; `NE.eval ρ`;
  * the normal form `nf e`: a list of `(monomial, coefficient)`, monomials being the axiom-free
    exponent vectors of `TDLean.Factor.Pure`, inserted in sorted order with like terms merged;
  * **soundness** `evalP_nf : evalP ρ (nf e) = e.eval ρ`, proved once;
  * **`nring_sound`**: if the normal forms agree (a Boolean the kernel computes), the two
    expressions agree at every `ρ`;
  * the `nring` tactic reifies a goal `lhs = rhs` in `Nat` (atoms, numerals, `+`, `*`, `^` by a
    numeral, `succ`) and closes it with `nring_sound`. The tactic is meta-code: only the proof
    term it builds -- `nring_sound … rfl ρ` -- reaches the kernel.

  Guards: `TDLean/Audit/PureRealWave2.lean` (every headline: "does not depend on any axioms").
-/
import Lean
import TDLean.Factor.PureUnique

namespace TDLean.PureReal

open TDLean.Factor.Pure (Vec get mul single norm Eqv eqv_head eqv_tail eqv_nil_cons eqv_norm eqv_symm
  pow_add' mul_mul_mul_comm' add_mul')
open TDLean.Factor.EuclidLoop (mul_assoc')

/-! ### Expressions -/

/-- **A semiring expression** over `Nat`-valued variables. -/
inductive NE
  | var : Nat → NE
  | const : Nat → NE
  | add : NE → NE → NE
  | mul : NE → NE → NE

def NE.eval (ρ : Nat → Nat) : NE → Nat
  | .var i => ρ i
  | .const c => c
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Variables from a list (`0` past the end). -/
def listEnv : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => listEnv l i

/-! ### Monomials -/

/-- `∏ ρ(i+j)^{m j}`. -/
def emono (ρ : Nat → Nat) : Nat → Vec → Nat
  | _, [] => 1
  | i, a :: m => ρ i ^ a * emono ρ (i + 1) m

theorem emono_mul (ρ : Nat → Nat) : ∀ i (v w : Vec), emono ρ i (mul v w) = emono ρ i v * emono ρ i w
  | _, [], _ => (Nat.one_mul _).symm
  | _, _ :: _, [] => (Nat.mul_one _).symm
  | i, a :: v, b :: w => by
    show ρ i ^ (a + b) * emono ρ (i + 1) (mul v w) = ρ i ^ a * emono ρ (i + 1) v * (ρ i ^ b * emono ρ (i + 1) w)
    rw [pow_add', emono_mul ρ (i + 1) v w, mul_mul_mul_comm']

theorem emono_nil_eqv (ρ : Nat → Nat) : ∀ i {w : Vec}, Eqv [] w → emono ρ i w = 1
  | _, [], _ => rfl
  | i, b :: w, h => by
    have ⟨hb, hw⟩ := eqv_nil_cons h
    show ρ i ^ b * emono ρ (i + 1) w = 1
    rw [hb, emono_nil_eqv ρ (i + 1) hw, Nat.pow_zero]

theorem emono_respects (ρ : Nat → Nat) : ∀ i {v w : Vec}, Eqv v w → emono ρ i v = emono ρ i w
  | i, [], _, h => (emono_nil_eqv ρ i h).symm
  | i, _ :: _, [], h => emono_nil_eqv ρ i (eqv_symm h)
  | i, a :: v, b :: w, h => by
    show ρ i ^ a * emono ρ (i + 1) v = ρ i ^ b * emono ρ (i + 1) w
    rw [eqv_head h, emono_respects ρ (i + 1) (eqv_tail h)]

theorem emono_single (ρ : Nat → Nat) : ∀ i j, emono ρ j (single i 1) = ρ (j + i)
  | 0, j => by
    show ρ j ^ 1 * 1 = ρ (j + 0)
    rw [Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rfl
  | i + 1, j => by
    show ρ j ^ 0 * emono ρ (j + 1) (single i 1) = ρ (j + (i + 1))
    rw [emono_single ρ i (j + 1), Nat.pow_zero, Nat.one_mul, Nat.succ_add, Nat.add_succ]

/-! ### Polynomials in normal form -/

abbrev Poly := List (Vec × Nat)

def evalP (ρ : Nat → Nat) : Poly → Nat
  | [] => 0
  | t :: P => t.2 * emono ρ 0 t.1 + evalP ρ P

/-- Lexicographic order on exponent vectors. -/
def vlt : Vec → Vec → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: v, b :: w => Nat.blt a b || (Nat.beq a b && vlt v w)

/-- Equality of exponent vectors, as a Boolean. -/
def vbeq : Vec → Vec → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: v, b :: w => Nat.beq a b && vbeq v w

theorem and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem vbeq_eq : ∀ {v w : Vec}, vbeq v w = true → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: v, b :: w, h => by
    rw [Nat.eq_of_beq_eq_true (and_true_left h), vbeq_eq (and_true_right h)]

/-- Insert a term, merging a like term, keeping the order. -/
def ins (t : Vec × Nat) : Poly → Poly
  | [] => [t]
  | s :: P =>
    match vbeq t.1 s.1 with
    | true => (s.1, t.2 + s.2) :: P
    | false =>
      match vlt t.1 s.1 with
      | true => t :: s :: P
      | false => s :: ins t P

theorem evalP_ins (ρ : Nat → Nat) (t : Vec × Nat) :
    ∀ P : Poly, evalP ρ (ins t P) = t.2 * emono ρ 0 t.1 + evalP ρ P
  | [] => rfl
  | s :: P => by
    show evalP ρ (match vbeq t.1 s.1 with
      | true => (s.1, t.2 + s.2) :: P
      | false =>
        match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: ins t P) = _
    cases h : vbeq t.1 s.1 with
    | true =>
      show (t.2 + s.2) * emono ρ 0 s.1 + evalP ρ P = t.2 * emono ρ 0 t.1 + (s.2 * emono ρ 0 s.1 + evalP ρ P)
      rw [vbeq_eq h, add_mul', Nat.add_assoc]
    | false =>
      show evalP ρ (match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: ins t P) = _
      cases vlt t.1 s.1 with
      | true => rfl
      | false =>
        show s.2 * emono ρ 0 s.1 + evalP ρ (ins t P) = _
        rw [evalP_ins ρ t P, Nat.add_left_comm]
        rfl

/-- Insert, skipping zero coefficients. -/
def insZ (t : Vec × Nat) (P : Poly) : Poly :=
  match t.2 with
  | 0 => P
  | _ + 1 => ins t P

theorem evalP_insZ (ρ : Nat → Nat) (t : Vec × Nat) (P : Poly) :
    evalP ρ (insZ t P) = t.2 * emono ρ 0 t.1 + evalP ρ P := by
  unfold insZ
  cases h : t.2 with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ c => rw [evalP_ins, h]

def padd : Poly → Poly → Poly
  | [], Q => Q
  | t :: P, Q => insZ t (padd P Q)

theorem evalP_padd (ρ : Nat → Nat) : ∀ P Q : Poly, evalP ρ (padd P Q) = evalP ρ P + evalP ρ Q
  | [], Q => (Nat.zero_add _).symm
  | t :: P, Q => by
    show evalP ρ (insZ t (padd P Q)) = t.2 * emono ρ 0 t.1 + evalP ρ P + evalP ρ Q
    rw [evalP_insZ, evalP_padd ρ P Q, Nat.add_assoc]

/-- A term times a polynomial. -/
def pmulT (t : Vec × Nat) : Poly → Poly
  | [] => []
  | s :: P => insZ (norm (mul t.1 s.1), t.2 * s.2) (pmulT t P)

theorem evalP_pmulT (ρ : Nat → Nat) (t : Vec × Nat) :
    ∀ P : Poly, evalP ρ (pmulT t P) = t.2 * emono ρ 0 t.1 * evalP ρ P
  | [] => (Nat.mul_zero _).symm
  | s :: P => by
    show evalP ρ (insZ (norm (mul t.1 s.1), t.2 * s.2) (pmulT t P)) =
      t.2 * emono ρ 0 t.1 * (s.2 * emono ρ 0 s.1 + evalP ρ P)
    rw [evalP_insZ, evalP_pmulT ρ t P, Nat.mul_add]
    show t.2 * s.2 * emono ρ 0 (norm (mul t.1 s.1)) + _ = _
    rw [emono_respects ρ 0 (eqv_norm _), emono_mul, mul_mul_mul_comm']

def pmul : Poly → Poly → Poly
  | [], _ => []
  | t :: P, Q => padd (pmulT t Q) (pmul P Q)

theorem evalP_pmul (ρ : Nat → Nat) : ∀ P Q : Poly, evalP ρ (pmul P Q) = evalP ρ P * evalP ρ Q
  | [], Q => (Nat.zero_mul _).symm
  | t :: P, Q => by
    show evalP ρ (padd (pmulT t Q) (pmul P Q)) = (t.2 * emono ρ 0 t.1 + evalP ρ P) * evalP ρ Q
    rw [evalP_padd, evalP_pmulT, evalP_pmul ρ P Q, add_mul']

/-- **The normal form.** -/
def nf : NE → Poly
  | .var i => [(single i 1, 1)]
  | .const c => insZ ([], c) []
  | .add a b => padd (nf a) (nf b)
  | .mul a b => pmul (nf a) (nf b)

/-- **Soundness of the normal form.** -/
theorem evalP_nf (ρ : Nat → Nat) : ∀ e : NE, evalP ρ (nf e) = e.eval ρ
  | .var i => by
    show 1 * emono ρ 0 (single i 1) + 0 = ρ i
    rw [Nat.one_mul, Nat.add_zero, emono_single, Nat.zero_add]
  | .const c => by
    show evalP ρ (insZ ([], c) []) = c
    rw [evalP_insZ]
    show c * 1 + 0 = c
    rw [Nat.mul_one, Nat.add_zero]
  | .add a b => by
    show evalP ρ (padd (nf a) (nf b)) = a.eval ρ + b.eval ρ
    rw [evalP_padd, evalP_nf ρ a, evalP_nf ρ b]
  | .mul a b => by
    show evalP ρ (pmul (nf a) (nf b)) = a.eval ρ * b.eval ρ
    rw [evalP_pmul, evalP_nf ρ a, evalP_nf ρ b]

/-- Equality of normal forms, as a Boolean. -/
def pbeq : Poly → Poly → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | s :: P, t :: Q => vbeq s.1 t.1 && Nat.beq s.2 t.2 && pbeq P Q

theorem pbeq_eq : ∀ {P Q : Poly}, pbeq P Q = true → P = Q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | s :: P, t :: Q, h => by
    have h1 := and_true_left h
    have e1 := vbeq_eq (and_true_left h1)
    have e2 := Nat.eq_of_beq_eq_true (and_true_right h1)
    have e3 := pbeq_eq (and_true_right h)
    cases s
    cases t
    simp only at e1 e2
    rw [e1, e2, e3]

/-- **`nring`'s certificate**: equal normal forms, equal values everywhere. -/
theorem nring_sound (e1 e2 : NE) (h : pbeq (nf e1) (nf e2) = true) (ρ : Nat → Nat) :
    e1.eval ρ = e2.eval ρ := by
  rw [← evalP_nf ρ e1, ← evalP_nf ρ e2, pbeq_eq h]

/-! ### The tactic -/

section Meta
open Lean Meta Elab Tactic

/-- Reify a `Nat` term into an `NE`, collecting atoms. -/
partial def reifyNat (e : Expr) : StateT (Array Expr) MetaM Expr := do
  if let some n ← (Meta.evalNat e).run then
    return mkApp (mkConst ``NE.const) (mkRawNatLit n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    return mkApp2 (mkConst ``NE.add) (← reifyNat a) (← reifyNat b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    return mkApp2 (mkConst ``NE.mul) (← reifyNat a) (← reifyNat b)
  | (``Nat.succ, #[a]) =>
    return mkApp2 (mkConst ``NE.add) (← reifyNat a) (mkApp (mkConst ``NE.const) (mkRawNatLit 1))
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
    match ← (Meta.evalNat k).run with
    | some n =>
      let ra ← reifyNat a
      let mut r := mkApp (mkConst ``NE.const) (mkRawNatLit 1)
      for _ in [0:n] do
        r := mkApp2 (mkConst ``NE.mul) r ra
      return r
    | none => atom e
  | _ => atom e
where
  atom (e : Expr) : StateT (Array Expr) MetaM Expr := do
    let atoms ← get
    for h : i in [0:atoms.size] do
      if ← withNewMCtxDepth (isDefEq atoms[i] e) then
        return mkApp (mkConst ``NE.var) (mkRawNatLit i)
    set (atoms.push e)
    return mkApp (mkConst ``NE.var) (mkRawNatLit atoms.size)

/-- **`nring`**: close a goal `lhs = rhs` in `Nat` by normal forms, with no axioms. -/
elab "nring" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "nring: goal is not an equation"
  let ((e1, e2), atoms) ← (do
      let e1 ← reifyNat lhs
      let e2 ← reifyNat rhs
      return (e1, e2) : StateT (Array Expr) MetaM (Expr × Expr)).run #[]
  let ρ := mkApp (mkConst ``listEnv) (← mkListLit (mkConst ``Nat) atoms.toList)
  let pf := mkAppN (mkConst ``nring_sound) #[e1, e2, ← mkEqRefl (mkConst ``Bool.true), ρ]
  let pfTy ← inferType pf
  unless ← isDefEq pfTy t do
    throwError "nring: normal forms differ, or the goal is not a semiring identity"
  goal.assign pf

end Meta

/-! ### Tests -/

theorem test_comm (a b : Nat) : a + b = b + a := by nring
theorem test_distrib (a b c : Nat) : (a + b) * c = c * b + a * c := by nring
theorem test_square (a b : Nat) : (a + b) ^ 2 = a * a + 2 * a * b + b * b := by nring
theorem test_cross (a b c d : Nat) : (a * d + c * b) * (b * d) = a * (b * d * d) + c * (b * b * d) := by nring
theorem test_succ (a : Nat) : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by nring

end TDLean.PureReal
