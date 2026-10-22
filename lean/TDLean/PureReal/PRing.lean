/-
  TDLean.PureReal.PRing -- **`pring`: fast ring identities on `Z`, decided with no axioms** (R2).

  `zring` translates an integer identity into a natural one, which doubles the atoms and expands a
  degree-`k` monomial into up to `2^k` natural ones before anything cancels. `pring` normalises
  directly over `Z`: terms carry signed coefficients in canonical form (`(c, 0)` or `(0, c)`), so
  opposite terms cancel at once.

  * `zpow`, `zmono`: monomials evaluated in `Z`; `zmono_mul`, `zmono_single`;
  * `cn`: the canonical form of a coefficient (`cn c ≈ c`);
  * insertion with merging and cancellation (`ins`), sum, negation, product; each **sound up to
    `Z.Eqv`** (`evalP_ins`, `evalP_padd`, `evalP_pneg`, `evalP_pmul`); the bookkeeping identities
    in these proofs are closed by `zring`;
  * **`pring_sound`**: equal normal forms (a Boolean the kernel computes) give `Z.Eqv` at every `σ`;
  * the `pring` tactic: the same reification as `zring`, the faster certificate.

  Guards: `TDLean/Audit/PureRealWave2.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZRing

namespace TDLean.PureReal

open TDLean.Factor.Pure (Vec mul single Eqv eqv_head eqv_tail eqv_nil_cons eqv_symm sub_add_sym)
open Z (eqv_refl eqv_symm eqv_trans add_respects mul_respects)

namespace PR

/-! ### Monomials in `Z` -/

def zpow (a : Z) : Nat → Z
  | 0 => 1
  | k + 1 => zpow a k * a

theorem zpow_add (a : Z) (j : Nat) : ∀ k, Z.Eqv (zpow a (j + k)) (zpow a j * zpow a k)
  | 0 => by show Z.Eqv (zpow a j) (zpow a j * 1); zring
  | k + 1 => by
    show Z.Eqv (zpow a (j + k) * a) (zpow a j * (zpow a k * a))
    refine eqv_trans (Z.mul_respects_left (zpow_add a j k) a) ?_
    zring

/-- `∏ σ(i+j)^{m j}`. -/
def zmono (σ : Nat → Z) : Nat → Vec → Z
  | _, [] => 1
  | i, a :: m => zpow (σ i) a * zmono σ (i + 1) m

theorem zmono_mul (σ : Nat → Z) : ∀ i (v w : Vec), Z.Eqv (zmono σ i (mul v w)) (zmono σ i v * zmono σ i w)
  | _, [], _ => by show Z.Eqv (zmono σ _ _) (1 * zmono σ _ _); zring
  | _, _ :: _, [] => by show Z.Eqv (zmono σ _ (_ :: _)) (zmono σ _ (_ :: _) * 1); zring
  | i, a :: v, b :: w => by
    show Z.Eqv (zpow (σ i) (a + b) * zmono σ (i + 1) (mul v w))
      (zpow (σ i) a * zmono σ (i + 1) v * (zpow (σ i) b * zmono σ (i + 1) w))
    refine eqv_trans (mul_respects (zpow_add (σ i) a b) (zmono_mul σ (i + 1) v w)) ?_
    zring

theorem zmono_single (σ : Nat → Z) : ∀ i j, Z.Eqv (zmono σ j (single i 1)) (σ (j + i))
  | 0, j => by show Z.Eqv (1 * σ j * 1) (σ j); zring
  | i + 1, j => by
    show Z.Eqv (1 * zmono σ (j + 1) (single i 1)) (σ (j + (i + 1)))
    have h := zmono_single σ i (j + 1)
    rw [Nat.succ_add, ← Nat.add_succ] at h
    exact eqv_trans (by zring) h

/-! ### Coefficients -/

/-- The canonical form of a coefficient: `(c, 0)` or `(0, c)`. -/
def cn (c : Z) : Z := ⟨c.p - c.n, c.n - c.p⟩

theorem cn_eqv (c : Z) : Z.Eqv (cn c) c := by
  show c.p - c.n + c.n = c.p + (c.n - c.p)
  rw [sub_add_sym, Nat.add_comm]

def isZero (c : Z) : Bool := Nat.beq c.p 0 && Nat.beq c.n 0

theorem eqv_zero_of_isZero {c : Z} (h : isZero c = true) : Z.Eqv c 0 := by
  have h1 := Nat.eq_of_beq_eq_true (and_true_left h)
  have h2 := Nat.eq_of_beq_eq_true (and_true_right h)
  show c.p + 0 = 0 + c.n
  rw [h1, h2]

/-! ### Polynomials with signed coefficients -/

abbrev ZPoly := List (Vec × Z)

def evalP (σ : Nat → Z) : ZPoly → Z
  | [] => 0
  | t :: P => t.2 * zmono σ 0 t.1 + evalP σ P

def ins (t : Vec × Z) : ZPoly → ZPoly
  | [] => [t]
  | s :: P =>
    match vbeq t.1 s.1 with
    | true =>
      match isZero (cn (t.2 + s.2)) with
      | true => P
      | false => (s.1, cn (t.2 + s.2)) :: P
    | false =>
      match vlt t.1 s.1 with
      | true => t :: s :: P
      | false => s :: ins t P

theorem evalP_ins (σ : Nat → Z) (t : Vec × Z) :
    ∀ P : ZPoly, Z.Eqv (evalP σ (ins t P)) (t.2 * zmono σ 0 t.1 + evalP σ P)
  | [] => eqv_refl _
  | s :: P => by
    show Z.Eqv (evalP σ (match vbeq t.1 s.1 with
      | true =>
        match isZero (cn (t.2 + s.2)) with
        | true => P
        | false => (s.1, cn (t.2 + s.2)) :: P
      | false =>
        match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: ins t P)) _
    cases h : vbeq t.1 s.1 with
    | true =>
      have e := vbeq_eq h
      show Z.Eqv (evalP σ (match isZero (cn (t.2 + s.2)) with
        | true => P
        | false => (s.1, cn (t.2 + s.2)) :: P)) (t.2 * zmono σ 0 t.1 + (s.2 * zmono σ 0 s.1 + evalP σ P))
      rw [e]
      cases hz : isZero (cn (t.2 + s.2)) with
      | true =>
        have z := eqv_trans (eqv_symm (cn_eqv _)) (eqv_zero_of_isZero hz)
        show Z.Eqv (evalP σ P) (t.2 * zmono σ 0 s.1 + (s.2 * zmono σ 0 s.1 + evalP σ P))
        refine eqv_symm (eqv_trans (show Z.Eqv (t.2 * zmono σ 0 s.1 + (s.2 * zmono σ 0 s.1 + evalP σ P))
          ((t.2 + s.2) * zmono σ 0 s.1 + evalP σ P) by zring) (eqv_trans
            (add_respects (Z.mul_respects_left z _) (eqv_refl _)) ?_))
        zring
      | false =>
        show Z.Eqv (cn (t.2 + s.2) * zmono σ 0 s.1 + evalP σ P) _
        refine eqv_trans (add_respects (Z.mul_respects_left (cn_eqv _) _) (eqv_refl _)) ?_
        zring
    | false =>
      show Z.Eqv (evalP σ (match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: ins t P)) _
      cases vlt t.1 s.1 with
      | true => exact eqv_refl _
      | false =>
        show Z.Eqv (s.2 * zmono σ 0 s.1 + evalP σ (ins t P))
          (t.2 * zmono σ 0 t.1 + (s.2 * zmono σ 0 s.1 + evalP σ P))
        refine eqv_trans (add_respects (eqv_refl _) (evalP_ins σ t P)) ?_
        zring

/-- Insert, skipping a zero coefficient. -/
def insZ (t : Vec × Z) (P : ZPoly) : ZPoly :=
  match isZero (cn t.2) with
  | true => P
  | false => ins (t.1, cn t.2) P

theorem evalP_insZ (σ : Nat → Z) (t : Vec × Z) (P : ZPoly) :
    Z.Eqv (evalP σ (insZ t P)) (t.2 * zmono σ 0 t.1 + evalP σ P) := by
  unfold insZ
  cases hz : isZero (cn t.2) with
  | true =>
    have z := eqv_trans (eqv_symm (cn_eqv _)) (eqv_zero_of_isZero hz)
    show Z.Eqv (evalP σ P) _
    refine eqv_trans ?_ (add_respects (Z.mul_respects_left (eqv_symm z) _) (eqv_refl (evalP σ P)))
    zring
  | false =>
    refine eqv_trans (evalP_ins σ _ P) ?_
    exact add_respects (Z.mul_respects_left (cn_eqv _) _) (eqv_refl _)

def padd : ZPoly → ZPoly → ZPoly
  | [], Q => Q
  | t :: P, Q => insZ t (padd P Q)

theorem evalP_padd (σ : Nat → Z) : ∀ P Q : ZPoly, Z.Eqv (evalP σ (padd P Q)) (evalP σ P + evalP σ Q)
  | [], Q => by show Z.Eqv (evalP σ Q) (0 + evalP σ Q); zring
  | t :: P, Q => by
    show Z.Eqv (evalP σ (insZ t (padd P Q))) (t.2 * zmono σ 0 t.1 + evalP σ P + evalP σ Q)
    refine eqv_trans (evalP_insZ σ t _) (eqv_trans (add_respects (eqv_refl _) (evalP_padd σ P Q)) ?_)
    zring

def pneg : ZPoly → ZPoly
  | [] => []
  | t :: P => (t.1, -t.2) :: pneg P

theorem evalP_pneg (σ : Nat → Z) : ∀ P : ZPoly, Z.Eqv (evalP σ (pneg P)) (-evalP σ P)
  | [] => by show Z.Eqv 0 (-0); zring
  | t :: P => by
    show Z.Eqv (-t.2 * zmono σ 0 t.1 + evalP σ (pneg P)) (-(t.2 * zmono σ 0 t.1 + evalP σ P))
    refine eqv_trans (add_respects (eqv_refl _) (evalP_pneg σ P)) ?_
    zring

def pmulT (t : Vec × Z) : ZPoly → ZPoly
  | [] => []
  | s :: P => insZ (mul t.1 s.1, t.2 * s.2) (pmulT t P)

theorem evalP_pmulT (σ : Nat → Z) (t : Vec × Z) :
    ∀ P : ZPoly, Z.Eqv (evalP σ (pmulT t P)) (t.2 * zmono σ 0 t.1 * evalP σ P)
  | [] => by show Z.Eqv 0 (t.2 * zmono σ 0 t.1 * 0); zring
  | s :: P => by
    show Z.Eqv (evalP σ (insZ (mul t.1 s.1, t.2 * s.2) (pmulT t P)))
      (t.2 * zmono σ 0 t.1 * (s.2 * zmono σ 0 s.1 + evalP σ P))
    refine eqv_trans (evalP_insZ σ _ _) ?_
    show Z.Eqv (t.2 * s.2 * zmono σ 0 (mul t.1 s.1) + evalP σ (pmulT t P)) _
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) (zmono_mul σ 0 t.1 s.1))
      (evalP_pmulT σ t P)) ?_
    zring

def pmul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | t :: P, Q => padd (pmulT t Q) (pmul P Q)

theorem evalP_pmul (σ : Nat → Z) : ∀ P Q : ZPoly, Z.Eqv (evalP σ (pmul P Q)) (evalP σ P * evalP σ Q)
  | [], Q => by show Z.Eqv 0 (0 * evalP σ Q); zring
  | t :: P, Q => by
    show Z.Eqv (evalP σ (padd (pmulT t Q) (pmul P Q))) ((t.2 * zmono σ 0 t.1 + evalP σ P) * evalP σ Q)
    refine eqv_trans (evalP_padd σ _ _) (eqv_trans (add_respects (evalP_pmulT σ t Q) (evalP_pmul σ P Q)) ?_)
    zring

/-- **The normal form over `Z`.** -/
def znf : ZE → ZPoly
  | .var i => [(single i 1, 1)]
  | .const k => insZ ([], Z.ofNat k) []
  | .add a b => padd (znf a) (znf b)
  | .mul a b => pmul (znf a) (znf b)
  | .neg a => pneg (znf a)
  | .sub a b => padd (znf a) (pneg (znf b))

/-- **Soundness.** -/
theorem evalP_znf (σ : Nat → Z) : ∀ e : ZE, Z.Eqv (evalP σ (znf e)) (e.eval σ)
  | .var i => by
    show Z.Eqv (1 * zmono σ 0 (single i 1) + 0) (σ i)
    have h := zmono_single σ i 0
    rw [Nat.zero_add] at h
    exact eqv_trans (by zring) h
  | .const k => by
    refine eqv_trans (evalP_insZ σ _ _) ?_
    show Z.Eqv (Z.ofNat k * 1 + 0) (Z.ofNat k)
    zring
  | .add a b => eqv_trans (evalP_padd σ _ _) (add_respects (evalP_znf σ a) (evalP_znf σ b))
  | .mul a b => eqv_trans (evalP_pmul σ _ _) (mul_respects (evalP_znf σ a) (evalP_znf σ b))
  | .neg a => eqv_trans (evalP_pneg σ _) (Z.neg_respects (evalP_znf σ a))
  | .sub a b => eqv_trans (evalP_padd σ _ _) (add_respects (evalP_znf σ a)
      (eqv_trans (evalP_pneg σ _) (Z.neg_respects (evalP_znf σ b))))

def zpbeq : ZPoly → ZPoly → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | s :: P, t :: Q => vbeq s.1 t.1 && (Nat.beq s.2.p t.2.p && Nat.beq s.2.n t.2.n) && zpbeq P Q

theorem zpbeq_eq : ∀ {P Q : ZPoly}, zpbeq P Q = true → P = Q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | s :: P, t :: Q, h => by
    have h1 := and_true_left h
    have e1 := vbeq_eq (and_true_left h1)
    have h2 := and_true_right h1
    have e2 := Nat.eq_of_beq_eq_true (and_true_left h2)
    have e3 := Nat.eq_of_beq_eq_true (and_true_right h2)
    have e4 := zpbeq_eq (and_true_right h)
    obtain ⟨m, c⟩ := s
    obtain ⟨m', c'⟩ := t
    obtain ⟨cp, cn'⟩ := c
    obtain ⟨cp', cn''⟩ := c'
    cases e1
    cases e2
    cases e3
    cases e4
    rfl

/-- **`pring`'s certificate.** -/
theorem pring_sound (e1 e2 : ZE) (h : zpbeq (znf e1) (znf e2) = true) (σ : Nat → Z) :
    Z.Eqv (e1.eval σ) (e2.eval σ) :=
  eqv_trans (eqv_symm (evalP_znf σ e1)) (zpbeq_eq h ▸ evalP_znf σ e2)

/-! ### The tactic -/

section Meta
open Lean Meta Elab Tactic

/-- A natural-number literal, read syntactically (raw literals, numerals, and `+`, `*` of
literals); no evaluation, so no `whnf`. -/
partial def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, k, _]) => natLit? k
    | (``Nat.zero, #[]) => some 0
    | (``Nat.succ, #[a]) => (natLit? a).map (· + 1)
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => do return (← natLit? a) + (← natLit? b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => do return (← natLit? a) * (← natLit? b)
    | _ => none

/-- Is `e` visibly a constructor value: a literal or numeral, a constructor application, or
`x + k` with `k` such a value? (Syntactic: no evaluation.) -/
partial def ctorLike (e : Expr) : MetaM Bool := do
  if (natLit? e).isSome then return true
  if let .const c _ := e.getAppFn then
    if let some (.ctorInfo _) := (← getEnv).find? c then return true
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, _, k]) => ctorLike k
  | _ => return false

/-- Unfold the head of `s` one definition at a time (at most 16 steps), stopping at a constructor
application; full `whnf` could unfold a recursion such as `tay q (deg M m)` without bound. -/
def toCtor? (s : Expr) : MetaM (Option Expr) := do
  let mut t := s
  for _ in [0:16] do
    t ← whnfCore t
    if t.isApp then
      if let .const c _ := t.getAppFn then
        if let some (.ctorInfo _) := (← getEnv).find? c then
          return some t
        -- a structurally recursive definition unfolds only on a visible constructor argument
        -- (its recursion argument is the last one here), so `tay q (deg M m)` stays an atom
        if (← getEnv).contains (c ++ `_sunfold) then
          unless ← ctorLike t.appArg! do return none
    match ← unfoldDefinition? t with
    | some t' => t := t'
    | none => return none
  return none

/-- A projection of a constructed value, reduced: `(Q.mk n d h).num ↦ n`, after unfolding the
structure argument (`(a + b).num ↦ a.num * b.den + b.num * a.den`). -/
def projReduce? (e : Expr) : MetaM (Option Expr) := do
  match e with
  | .proj _ i s =>
    let some s' ← toCtor? s | return none
    let .const c _ := s'.getAppFn | return none
    let some (.ctorInfo info) := (← getEnv).find? c | return none
    return s'.getAppArgs[info.numParams + i]?
  | _ =>
    let .const c _ := e.getAppFn | return none
    let some info ← getProjectionFnInfo? c | return none
    let args := e.getAppArgs
    unless args.size = info.numParams + 1 do return none
    let some s' ← toCtor? args[info.numParams]! | return none
    unless s'.isAppOf info.ctorName do return none
    return s'.getAppArgs[info.numParams + info.i]?

/-- Reify a `Z` term for `pring`: ring operations, numerals, projections of constructed values;
`Z.ofNat k` is expanded through `+`, `*`, `succ` of `k` when `expand` is set and is an atom
otherwise. Returns the expression tree both as an `Expr` (for the proof term) and as a `ZE` value
(to check the normal forms during elaboration, by the compiled `znf`). -/
partial def reifyZP (expand : Bool) (e : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Z.add, #[a, b]) => bin ``ZE.add .add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Z.mul, #[a, b]) => bin ``ZE.mul .mul a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Z.sub, #[a, b]) => bin ``ZE.sub .sub a b
  | (``Neg.neg, #[_, _, a]) | (``Z.neg, #[a]) =>
    let (x, v) ← reifyZP expand a
    return (mkApp (mkConst ``ZE.neg) x, .neg v)
  | (``OfNat.ofNat, #[_, k, _]) =>
    match natLit? k with
    | some n => return (mkApp (mkConst ``ZE.const) (mkRawNatLit n), .const n)
    | none => atom e
  | (``Z.ofNat, #[k]) => ofNatE k
  | _ =>
    match ← projReduce? e with
    | some e' => reifyZP expand e'
    | none => atom e
where
  bin (c : Name) (f : ZE → ZE → ZE) (a b : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
    let (x, v) ← reifyZP expand a
    let (y, w) ← reifyZP expand b
    return (mkApp2 (mkConst c) x y, f v w)
  ofNatE (k : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
    match natLit? k with
    | some n => return (mkApp (mkConst ``ZE.const) (mkRawNatLit n), .const n)
    | none =>
      if !expand then atom (mkApp (mkConst ``Z.ofNat) k) else
      match k.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => nbin ``ZE.add .add a b
      | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => nbin ``ZE.mul .mul a b
      | (``Nat.succ, #[a]) =>
        let (x, v) ← ofNatE a
        return (mkApp2 (mkConst ``ZE.add) x (mkApp (mkConst ``ZE.const) (mkRawNatLit 1)), .add v (.const 1))
      | _ => atom (mkApp (mkConst ``Z.ofNat) k)
  nbin (c : Name) (f : ZE → ZE → ZE) (a b : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
    let (x, v) ← ofNatE a
    let (y, w) ← ofNatE b
    return (mkApp2 (mkConst c) x y, f v w)
  atom (e : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
    let atoms ← get
    for h : i in [0:atoms.size] do
      if atoms[i] == e || (← withReducible (withNewMCtxDepth (isDefEq atoms[i] e))) then
        return (mkApp (mkConst ``ZE.var) (mkRawNatLit i), .var i)
    set (atoms.push e)
    return (mkApp (mkConst ``ZE.var) (mkRawNatLit atoms.size), .var atoms.size)

/-- **`pring`**: close a goal `Z.Eqv lhs rhs` -- or any goal that unfolds to one, such as an
equality of rationals -- by normal forms over `Z`, with no axioms. It first treats `ℕ`-casts as
atoms (small normal forms) and expands them only if that fails; the choice is made by computing
the normal forms here, so the kernel recomputes only the successful certificate. -/
elab "pring" : tactic => withMainContext do
  let goal ← getMainGoal
  let t0 ← instantiateMVars (← goal.getType)
  let mut t ← whnfR t0
  for _ in [0:8] do
    if t.isAppOf ``Z.Eqv then break
    match ← unfoldDefinition? t with
    | some t' => t ← whnfR t'
    | none => break
  let (lhs, rhs) ← match t.getAppFnArgs with
    | (``Z.Eqv, #[l, r]) => pure (l, r)
    | _ => throwError "pring: goal does not unfold to `Z.Eqv _ _`"
  for expand in [false, true] do
    let (((e1, v1), (e2, v2)), atoms) ← (do
        let a ← reifyZP expand lhs
        let b ← reifyZP expand rhs
        return (a, b) : StateT (Array Expr) MetaM ((Expr × ZE) × (Expr × ZE))).run #[]
    if zpbeq (znf v1) (znf v2) then
      let σ := mkApp (mkConst ``zListEnv) (← mkListLit (mkConst ``Z) atoms.toList)
      let pf := mkAppN (mkConst ``pring_sound) #[e1, e2, ← mkEqRefl (mkConst ``Bool.true), σ]
      unless ← isDefEq (← inferType pf) t0 do
        throwError "pring: the reified identity does not match the goal"
      goal.assign pf
      return
  throwError "pring: not a ring identity (the normal forms differ)"

end Meta

theorem ptest (a b c : Z) : Z.Eqv ((a - b) * (a + b) * c) (a * a * c - b * b * c) := by pring

end PR

end TDLean.PureReal
