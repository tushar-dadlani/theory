/-
  TDLean.PureReal.ZRing -- **`zring`: commutative-ring identities on the pair integers, decided with
  no axioms** (R2), and the ring laws of `Z` it proves.

  * `ZE`: expressions with variables, natural constants, `+`, `×`, `−` (unary and binary);
  * the translation `pp`/`nn` to pairs of `NE`: an integer atom `i` becomes two natural atoms
    (its plus and minus parts), negation swaps, `×` is `(pp + nn, pn + np)`;
  * `comp`: the parts of the value are the values of the parts (`zEnv` reads the atoms' parts);
  * **`zring_sound`**: `Z.Eqv` of two expressions follows from one `nring` normal-form check of
    `pp e₁ + nn e₂` against `pp e₂ + nn e₁`;
  * the `zring` tactic reifies a goal `Z.Eqv lhs rhs` and closes it with `zring_sound`;
  * **the ring laws of `Z`**, each one line of `zring`.

  Guards: `TDLean/Audit/PureRealWave2.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Int

namespace TDLean.PureReal

/-! ### Integer expressions and their translation -/

/-- **A ring expression** over `Z`-valued variables. -/
inductive ZE
  | var : Nat → ZE
  | const : Nat → ZE
  | add : ZE → ZE → ZE
  | mul : ZE → ZE → ZE
  | neg : ZE → ZE
  | sub : ZE → ZE → ZE

def ZE.eval (σ : Nat → Z) : ZE → Z
  | .var i => σ i
  | .const k => Z.ofNat k
  | .add a b => Z.add (a.eval σ) (b.eval σ)
  | .mul a b => Z.mul (a.eval σ) (b.eval σ)
  | .neg a => Z.neg (a.eval σ)
  | .sub a b => Z.sub (a.eval σ) (b.eval σ)

/-- `2i`. -/
def dbl : Nat → Nat
  | 0 => 0
  | i + 1 => dbl i + 2

mutual
/-- The plus part, as a natural expression. -/
def ZE.pp : ZE → NE
  | .var i => .var (dbl i)
  | .const k => .const k
  | .add a b => .add a.pp b.pp
  | .mul a b => .add (.mul a.pp b.pp) (.mul a.nn b.nn)
  | .neg a => a.nn
  | .sub a b => .add a.pp b.nn
/-- The minus part. -/
def ZE.nn : ZE → NE
  | .var i => .var (dbl i + 1)
  | .const _ => .const 0
  | .add a b => .add a.nn b.nn
  | .mul a b => .add (.mul a.pp b.nn) (.mul b.pp a.nn)
  | .neg a => a.pp
  | .sub a b => .add a.nn b.pp
end

/-- The natural atoms: `2i ↦ (σ i).p`, `2i+1 ↦ (σ i).n`. -/
def zEnv (σ : Nat → Z) : Nat → Nat
  | 0 => (σ 0).p
  | 1 => (σ 0).n
  | k + 2 => zEnv (fun i => σ (i + 1)) k

theorem zEnv_dbl : ∀ (i : Nat) (σ : Nat → Z), zEnv σ (dbl i) = (σ i).p ∧ zEnv σ (dbl i + 1) = (σ i).n
  | 0, _ => ⟨rfl, rfl⟩
  | i + 1, σ => zEnv_dbl i (fun j => σ (j + 1))

/-- **The parts of the value are the values of the parts.** -/
theorem comp (σ : Nat → Z) : ∀ e : ZE,
    (e.eval σ).p = e.pp.eval (zEnv σ) ∧ (e.eval σ).n = e.nn.eval (zEnv σ)
  | .var i => ⟨(zEnv_dbl i σ).1.symm, (zEnv_dbl i σ).2.symm⟩
  | .const _ => ⟨rfl, rfl⟩
  | .add a b => by
    have ha := comp σ a
    have hb := comp σ b
    exact ⟨show (a.eval σ).p + (b.eval σ).p = _ by rw [ha.1, hb.1]; rfl,
      show (a.eval σ).n + (b.eval σ).n = _ by rw [ha.2, hb.2]; rfl⟩
  | .mul a b => by
    have ha := comp σ a
    have hb := comp σ b
    exact ⟨show (a.eval σ).p * (b.eval σ).p + (a.eval σ).n * (b.eval σ).n = _ by
        rw [ha.1, hb.1, ha.2, hb.2]; rfl,
      show (a.eval σ).p * (b.eval σ).n + (b.eval σ).p * (a.eval σ).n = _ by
        rw [ha.1, hb.1, ha.2, hb.2]; rfl⟩
  | .neg a => by
    have ha := comp σ a
    exact ⟨ha.2, ha.1⟩
  | .sub a b => by
    have ha := comp σ a
    have hb := comp σ b
    exact ⟨show (a.eval σ).p + (b.eval σ).n = _ by rw [ha.1, hb.2]; rfl,
      show (a.eval σ).n + (b.eval σ).p = _ by rw [ha.2, hb.1]; rfl⟩

/-- **`zring`'s certificate**: one normal-form check proves `Z.Eqv` at every `σ`. -/
theorem zring_sound (e1 e2 : ZE)
    (h : pbeq (nf (.add e1.pp e2.nn)) (nf (.add e2.pp e1.nn)) = true) (σ : Nat → Z) :
    Z.Eqv (e1.eval σ) (e2.eval σ) := by
  have c := nring_sound _ _ h (zEnv σ)
  show (e1.eval σ).p + (e2.eval σ).n = (e2.eval σ).p + (e1.eval σ).n
  rw [(comp σ e1).1, (comp σ e1).2, (comp σ e2).1, (comp σ e2).2]
  exact c

/-- Variables from a list (`0` past the end). -/
def zListEnv : List Z → Nat → Z
  | [], _ => Z.ofNat 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => zListEnv l i

/-! ### The tactic -/

section Meta
open Lean Meta Elab Tactic

/-- Reify a `Z` term into a `ZE`, collecting atoms. -/
partial def reifyZ (e : Expr) : StateT (Array Expr) MetaM Expr := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Z.add, #[a, b]) =>
    return mkApp2 (mkConst ``ZE.add) (← reifyZ a) (← reifyZ b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Z.mul, #[a, b]) =>
    return mkApp2 (mkConst ``ZE.mul) (← reifyZ a) (← reifyZ b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Z.sub, #[a, b]) =>
    return mkApp2 (mkConst ``ZE.sub) (← reifyZ a) (← reifyZ b)
  | (``Neg.neg, #[_, _, a]) | (``Z.neg, #[a]) =>
    return mkApp (mkConst ``ZE.neg) (← reifyZ a)
  | (``OfNat.ofNat, #[_, k, _]) | (``Z.ofNat, #[k]) =>
    match ← (Meta.evalNat k).run with
    | some n => return mkApp (mkConst ``ZE.const) (mkRawNatLit n)
    | none => atom e
  | _ => atom e
where
  atom (e : Expr) : StateT (Array Expr) MetaM Expr := do
    let atoms ← get
    for h : i in [0:atoms.size] do
      if ← withNewMCtxDepth (isDefEq atoms[i] e) then
        return mkApp (mkConst ``ZE.var) (mkRawNatLit i)
    set (atoms.push e)
    return mkApp (mkConst ``ZE.var) (mkRawNatLit atoms.size)

/-- **`zring`**: close a goal `Z.Eqv lhs rhs` by normal forms, with no axioms. -/
elab "zring" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← whnfR (← instantiateMVars (← goal.getType))
  let (lhs, rhs) ← match t.getAppFnArgs with
    | (``Z.Eqv, #[l, r]) => pure (l, r)
    | _ => throwError "zring: goal is not `Z.Eqv _ _`"
  let ((e1, e2), atoms) ← (do
      let e1 ← reifyZ lhs
      let e2 ← reifyZ rhs
      return (e1, e2) : StateT (Array Expr) MetaM (Expr × Expr)).run #[]
  let σ := mkApp (mkConst ``zListEnv) (← mkListLit (mkConst ``Z) atoms.toList)
  let pf := mkAppN (mkConst ``zring_sound) #[e1, e2, ← mkEqRefl (mkConst ``Bool.true), σ]
  let pfTy ← inferType pf
  unless ← isDefEq pfTy t do
    throwError "zring: normal forms differ, or the goal is not a ring identity"
  goal.assign pf

end Meta

/-! ### The ring laws of `Z` -/

namespace Z

theorem add_comm (a b : Z) : Eqv (a + b) (b + a) := by zring
theorem add_assoc (a b c : Z) : Eqv (a + b + c) (a + (b + c)) := by zring
theorem zero_add (a : Z) : Eqv (0 + a) a := by zring
theorem add_zero (a : Z) : Eqv (a + 0) a := by zring
theorem add_neg (a : Z) : Eqv (a + -a) 0 := by zring
theorem neg_neg (a : Z) : Eqv (- -a) a := by zring
theorem neg_add (a b : Z) : Eqv (-(a + b)) (-a + -b) := by zring
theorem sub_eqv (a b : Z) : Eqv (a - b) (a + -b) := by zring
theorem mul_comm (a b : Z) : Eqv (a * b) (b * a) := by zring
theorem mul_assoc (a b c : Z) : Eqv (a * b * c) (a * (b * c)) := by zring
theorem one_mul (a : Z) : Eqv (1 * a) a := by zring
theorem mul_one (a : Z) : Eqv (a * 1) a := by zring
theorem zero_mul (a : Z) : Eqv (0 * a) 0 := by zring
theorem mul_zero (a : Z) : Eqv (a * 0) 0 := by zring
theorem mul_add (a b c : Z) : Eqv (a * (b + c)) (a * b + a * c) := by zring
theorem add_mul (a b c : Z) : Eqv ((a + b) * c) (a * c + b * c) := by zring
theorem neg_mul (a b : Z) : Eqv (-a * b) (-(a * b)) := by zring
theorem mul_neg (a b : Z) : Eqv (a * -b) (-(a * b)) := by zring
theorem neg_mul_neg (a b : Z) : Eqv (-a * -b) (a * b) := by zring

/-- A harder test: `(a − b)(a + b) = a² − b²` and a four-variable identity. -/
theorem test_diff_sq (a b : Z) : Eqv ((a - b) * (a + b)) (a * a - b * b) := by zring
theorem test_four (a b c d : Z) :
    Eqv ((a * d - c * b) * (b * d) + 3 * c) (a * (b * d * d) - c * (b * b * d) + c + c + c) := by zring

end Z

end TDLean.PureReal
