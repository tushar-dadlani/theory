/-
  TDLean.Core.Ring -- **`iring`: commutative-ring identities on `Int` and `Nat`, by reflection,
  without `Classical.choice` and without Mathlib.**

  Lean core's `grind` proves ring identities, but its soundness lemmas
  (`Lean.Grind.CommRing.Expr.eq_of_toPoly_eq`) depend on `Classical.choice`. Mathlib's `ring`
  is choice-free on `Int`, but pulls in Mathlib. This module is a small reflective normaliser
  that needs neither:

  * `IR.Ex`: ring expressions over `Int` atoms (`+ − ×`, unary `−`, `^` by a literal, integer
    constants), with the denotation `Ex.denote` into `Int`;
  * `IR.Poly`: normal forms, a list of `(coefficient, monomial)` pairs, the monomial a sorted list
    of atom indices; kept sorted by a monomial order (degree, then lexicographic), with no zero
    coefficient, so two polynomials are equal exactly when their normal forms are; sums are
    merges and products multiply term by term, so the kernel evaluates them quickly;
  * `IR.Ex.toPoly` and **`IR.Ex.denote_toPoly`** (soundness, by induction);
  * **`IR.eq_of_toPoly`**: `decide (a.toPoly = b.toPoly) = true` gives `a.denote ctx = b.denote ctx`;
    the tactic closes the decision by `Eq.refl true`, which the kernel evaluates;
  * `IR.NEx`, **`IR.neq_of_toPoly`**: the same for `Nat` (no subtraction), through the cast to `Int`;
  * the tactic **`iring`** reifies a goal `lhs = rhs` over `Int` or `Nat` (atoms up to reducible
    defeq; `Nat` subtraction and division, casts and anything else are atoms) and closes it;
  * **`ilinear_combination e`** closes `l = r` over `Int` from a combination `e` of equations
    (`+ − ×` with `Int` coefficients, as Mathlib's `linear_combination`), by `iring` on
    `l − r − (a − b) = 0`;
  * **`iring_nf`** (`at` locations allowed) rewrites `Int` comparisons `a ⋈ b` into normal forms
    `nf a ⋈ nf b`, for `omega` afterwards (the common use of Mathlib's `ring_nf` in this library);
    it normalises only the two sides of comparisons, not arbitrary subterms;
  * `Nat.le_refl` and `Int.le_refl` are tagged `@[refl]`, so `rw` closes `a ≤ a` as under Mathlib.

  Axioms: every proof is within `[propext]`, which enters only through Lean core's `Int` ring
  lemmas (`Int.add_mul`, `Int.mul_left_comm`, ...); no `Quot.sound`, no `Classical.choice`.
  Guards: `TDLean/Audit/CoreRing.lean`.
-/
import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.Tactic.Location
import Lean.Meta.AppBuilder

-- `rw` closes `a ≤ a` on `Nat` and `Int` by `rfl`, as it does with Mathlib (whose `le_refl` is
-- `@[refl]`); modules that leave Mathlib keep their proofs.
attribute [refl] Nat.le_refl Int.le_refl

namespace TDLean.IR

/-! ## Expressions -/

/-- A ring expression over `Int`-valued atoms. -/
inductive Ex where
  | atom (i : Nat)
  | const (k : Int)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
  | pow (a : Ex) (n : Nat)

/-- The value of an expression, the atoms read from `ctx`. -/
def Ex.denote (ctx : List Int) : Ex → Int
  | .atom i => ctx.getD i 0
  | .const k => k
  | .add a b => a.denote ctx + b.denote ctx
  | .sub a b => a.denote ctx - b.denote ctx
  | .mul a b => a.denote ctx * b.denote ctx
  | .neg a => -a.denote ctx
  | .pow a n => a.denote ctx ^ n

/-! ## Monomials: sorted lists of atom indices -/

/-- A monomial: the product of the atoms listed (with repetition), sorted. -/
abbrev Mon := List Nat

def Mon.denote (ctx : List Int) : Mon → Int
  | [] => 1
  | v :: m => ctx.getD v 0 * Mon.denote ctx m

/-- Insert an atom, keeping the list sorted. -/
def Mon.ins (v : Nat) : Mon → Mon
  | [] => [v]
  | w :: m => if Nat.ble v w then v :: w :: m else w :: Mon.ins v m

def Mon.mul : Mon → Mon → Mon
  | [], m => m
  | v :: m₁, m₂ => Mon.ins v (Mon.mul m₁ m₂)

/-- Lexicographic comparison. -/
def Mon.lex : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | v :: a, w :: b => if Nat.blt v w then .lt else if Nat.blt w v then .gt else Mon.lex a b

/-- Graded comparison: degree first, then `Mon.lex`. On monomials of equal degree `Mon.lex` is
  the reverse of the lexicographic order of exponent vectors, so this is a monomial order:
  multiplying by a monomial preserves it, and `Poly.mulT` keeps a polynomial sorted. -/
def Mon.cmp (a b : Mon) : Ordering :=
  if Nat.blt a.length b.length then .lt else if Nat.blt b.length a.length then .gt else Mon.lex a b

theorem Mon.denote_ins (ctx : List Int) (v : Nat) (m : Mon) :
    Mon.denote ctx (Mon.ins v m) = ctx.getD v 0 * Mon.denote ctx m := by
  induction m with
  | nil => rfl
  | cons w m ih =>
    unfold Mon.ins
    cases Nat.ble v w with
    | true => rfl
    | false =>
      show ctx.getD w 0 * Mon.denote ctx (Mon.ins v m) = ctx.getD v 0 * (ctx.getD w 0 * Mon.denote ctx m)
      rw [ih, Int.mul_left_comm]

theorem Mon.denote_mul (ctx : List Int) (m₁ m₂ : Mon) :
    Mon.denote ctx (Mon.mul m₁ m₂) = Mon.denote ctx m₁ * Mon.denote ctx m₂ := by
  induction m₁ with
  | nil => show Mon.denote ctx m₂ = 1 * Mon.denote ctx m₂; rw [Int.one_mul]
  | cons v m ih =>
    show Mon.denote ctx (Mon.ins v (Mon.mul m m₂)) = ctx.getD v 0 * Mon.denote ctx m * Mon.denote ctx m₂
    rw [Mon.denote_ins, ih, Int.mul_assoc]

theorem Nat.eq_of_not_blt {v w : Nat} (h₁ : Nat.blt v w = false) (h₂ : Nat.blt w v = false) :
    v = w := by
  have a : ¬ v < w := fun h => by rw [Nat.blt_eq.mpr h] at h₁; exact Bool.noConfusion h₁
  have b : ¬ w < v := fun h => by rw [Nat.blt_eq.mpr h] at h₂; exact Bool.noConfusion h₂
  exact Nat.le_antisymm (Nat.le_of_not_lt b) (Nat.le_of_not_lt a)

theorem Mon.eq_of_lex : ∀ {a b : Mon}, Mon.lex a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | v :: a, w :: b, h => by
    unfold Mon.lex at h
    cases h₁ : Nat.blt v w with
    | true => rw [h₁] at h; exact Ordering.noConfusion h
    | false =>
      cases h₂ : Nat.blt w v with
      | true => rw [h₁, h₂] at h; exact Ordering.noConfusion h
      | false =>
        rw [h₁, h₂] at h
        rw [Nat.eq_of_not_blt h₁ h₂, Mon.eq_of_lex h]

theorem Mon.eq_of_cmp {a b : Mon} (h : Mon.cmp a b = .eq) : a = b := by
  unfold Mon.cmp at h
  cases h₁ : Nat.blt a.length b.length with
  | true => rw [h₁] at h; exact Ordering.noConfusion h
  | false =>
    cases h₂ : Nat.blt b.length a.length with
    | true => rw [h₁, h₂] at h; exact Ordering.noConfusion h
    | false => rw [h₁, h₂] at h; exact Mon.eq_of_lex h

/-! ## Polynomials -/

/-- A polynomial: `(coefficient, monomial)` pairs, sorted by monomial, no zero coefficient. -/
abbrev Poly := List (Int × Mon)

def Poly.denote (ctx : List Int) : Poly → Int
  | [] => 0
  | (c, m) :: p => c * Mon.denote ctx m + Poly.denote ctx p

/-- `((c, m) :: p) + q`, by merging; `ap` is `Poly.add p` (so that both recursions are
  structural and the kernel can evaluate them). -/
def Poly.addAux (c : Int) (m : Mon) (p : Poly) (ap : Poly → Poly) : Poly → Poly
  | [] => (c, m) :: p
  | (d, n) :: q =>
    match Mon.cmp m n with
    | .lt => (c, m) :: ap ((d, n) :: q)
    | .gt => (d, n) :: Poly.addAux c m p ap q
    | .eq => if c + d = 0 then ap q else (c + d, m) :: ap q

/-- Sum of two normal forms: a merge, cancelling zero coefficients. -/
def Poly.add : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: p, q => Poly.addAux c m p (Poly.add p) q

def Poly.neg : Poly → Poly
  | [] => []
  | (c, m) :: p => (-c, m) :: Poly.neg p

/-- `c · m · q` (sorted again, as the order is a monomial order). -/
def Poly.mulT (c : Int) (m : Mon) : Poly → Poly
  | [] => []
  | (d, n) :: p => (c * d, Mon.mul m n) :: Poly.mulT c m p

def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => Poly.add (Poly.mulT c m q) (Poly.mul p q)

def Poly.pow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => Poly.mul (Poly.pow p n) p

/-- A constant. -/
def Poly.const (k : Int) : Poly := if k = 0 then [] else [(k, [])]

def Ex.toPoly : Ex → Poly
  | .atom i => [(1, [i])]
  | .const k => Poly.const k
  | .add a b => Poly.add a.toPoly b.toPoly
  | .sub a b => Poly.add a.toPoly (Poly.neg b.toPoly)
  | .mul a b => Poly.mul a.toPoly b.toPoly
  | .neg a => Poly.neg a.toPoly
  | .pow a n => Poly.pow a.toPoly n

/-! ## Soundness -/

theorem add_rearr (a x b y : Int) : a + x + (b + y) = a + b + (x + y) := by
  rw [Int.add_assoc, Int.add_left_comm x, ← Int.add_assoc]

theorem Poly.denote_addAux (ctx : List Int) (c : Int) (m : Mon) (p : Poly) (ap : Poly → Poly)
    (hap : ∀ r, Poly.denote ctx (ap r) = Poly.denote ctx p + Poly.denote ctx r) :
    ∀ q, Poly.denote ctx (Poly.addAux c m p ap q) =
      c * Mon.denote ctx m + Poly.denote ctx p + Poly.denote ctx q
  | [] => (Int.add_zero _).symm
  | (d, n) :: q => by
    unfold Poly.addAux
    cases hc : Mon.cmp m n with
    | lt =>
      show c * Mon.denote ctx m + Poly.denote ctx (ap ((d, n) :: q)) = _
      rw [hap, Int.add_assoc]
    | gt =>
      show d * Mon.denote ctx n + Poly.denote ctx (Poly.addAux c m p ap q) =
        c * Mon.denote ctx m + Poly.denote ctx p + (d * Mon.denote ctx n + Poly.denote ctx q)
      rw [Poly.denote_addAux ctx c m p ap hap q, Int.add_left_comm]
    | eq =>
      show Poly.denote ctx (if c + d = 0 then ap q else (c + d, m) :: ap q) =
        c * Mon.denote ctx m + Poly.denote ctx p + (d * Mon.denote ctx n + Poly.denote ctx q)
      rw [← Mon.eq_of_cmp hc, add_rearr, ← Int.add_mul]
      cases Int.decEq (c + d) 0 with
      | isTrue h => rw [if_pos h, h, Int.zero_mul, Int.zero_add, hap]
      | isFalse h => rw [if_neg h]; show _ + Poly.denote ctx (ap q) = _; rw [hap]

theorem Poly.denote_add (ctx : List Int) (p q : Poly) :
    Poly.denote ctx (Poly.add p q) = Poly.denote ctx p + Poly.denote ctx q := by
  induction p generalizing q with
  | nil => show Poly.denote ctx q = 0 + Poly.denote ctx q; rw [Int.zero_add]
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    exact Poly.denote_addAux ctx c m p (Poly.add p) ih q

theorem Poly.denote_neg (ctx : List Int) (p : Poly) :
    Poly.denote ctx (Poly.neg p) = -Poly.denote ctx p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    show -c * Mon.denote ctx m + Poly.denote ctx (Poly.neg p) = -(c * Mon.denote ctx m + Poly.denote ctx p)
    rw [ih, Int.neg_add, Int.neg_mul]

theorem Poly.denote_mulT (ctx : List Int) (c : Int) (m : Mon) (p : Poly) :
    Poly.denote ctx (Poly.mulT c m p) = c * Mon.denote ctx m * Poly.denote ctx p := by
  induction p with
  | nil => show (0 : Int) = c * Mon.denote ctx m * 0; rw [Int.mul_zero]
  | cons t p ih =>
    obtain ⟨d, n⟩ := t
    show c * d * Mon.denote ctx (Mon.mul m n) + Poly.denote ctx (Poly.mulT c m p) =
      c * Mon.denote ctx m * (d * Mon.denote ctx n + Poly.denote ctx p)
    rw [ih, Mon.denote_mul, Int.mul_add]
    congr 1
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm d]

theorem Poly.denote_mul (ctx : List Int) (p q : Poly) :
    Poly.denote ctx (Poly.mul p q) = Poly.denote ctx p * Poly.denote ctx q := by
  induction p with
  | nil => show (0 : Int) = 0 * Poly.denote ctx q; rw [Int.zero_mul]
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    show Poly.denote ctx (Poly.add (Poly.mulT c m q) (Poly.mul p q)) =
      (c * Mon.denote ctx m + Poly.denote ctx p) * Poly.denote ctx q
    rw [Poly.denote_add, Poly.denote_mulT, ih, Int.add_mul]

theorem Poly.denote_pow (ctx : List Int) (p : Poly) (n : Nat) :
    Poly.denote ctx (Poly.pow p n) = Poly.denote ctx p ^ n := by
  induction n with
  | zero => show (1 : Int) * 1 + 0 = _; rw [Int.pow_zero]; rfl
  | succ n ih =>
    show Poly.denote ctx (Poly.mul (Poly.pow p n) p) = _
    rw [Poly.denote_mul, ih, Int.pow_succ]

theorem Poly.denote_const (ctx : List Int) (k : Int) : Poly.denote ctx (Poly.const k) = k := by
  unfold Poly.const
  cases Int.decEq k 0 with
  | isTrue h => rw [if_pos h, h]; rfl
  | isFalse h => rw [if_neg h]; show k * 1 + 0 = k; rw [Int.mul_one, Int.add_zero]

/-- **Soundness of the normal form.** -/
theorem Ex.denote_toPoly (ctx : List Int) (e : Ex) : Poly.denote ctx e.toPoly = e.denote ctx := by
  induction e with
  | atom i => show (1 : Int) * (ctx.getD i 0 * 1) + 0 = ctx.getD i 0; rw [Int.one_mul, Int.mul_one,
      Int.add_zero]
  | const k => exact Poly.denote_const ctx k
  | add a b iha ihb => show Poly.denote ctx (Poly.add _ _) = _; rw [Poly.denote_add, iha, ihb]; rfl
  | sub a b iha ihb =>
    show Poly.denote ctx (Poly.add _ (Poly.neg _)) = _
    rw [Poly.denote_add, Poly.denote_neg, iha, ihb]; exact (Int.sub_eq_add_neg).symm
  | mul a b iha ihb => show Poly.denote ctx (Poly.mul _ _) = _; rw [Poly.denote_mul, iha, ihb]; rfl
  | neg a iha => show Poly.denote ctx (Poly.neg _) = _; rw [Poly.denote_neg, iha]; rfl
  | pow a n iha => show Poly.denote ctx (Poly.pow _ n) = _; rw [Poly.denote_pow, iha]; rfl

/-- **`iring` on `Int`**: equal normal forms give equal values. -/
theorem eq_of_toPoly (ctx : List Int) (a b : Ex) (h : decide (a.toPoly = b.toPoly) = true) :
    a.denote ctx = b.denote ctx := by
  rw [← Ex.denote_toPoly, ← Ex.denote_toPoly, of_decide_eq_true h]

/-! ## `Nat` -/

/-- A semiring expression over `Nat`-valued atoms. -/
inductive NEx where
  | atom (i : Nat)
  | const (k : Nat)
  | add (a b : NEx)
  | mul (a b : NEx)
  | pow (a : NEx) (n : Nat)

def NEx.denote (ctx : List Nat) : NEx → Nat
  | .atom i => ctx.getD i 0
  | .const k => k
  | .add a b => a.denote ctx + b.denote ctx
  | .mul a b => a.denote ctx * b.denote ctx
  | .pow a n => a.denote ctx ^ n

def NEx.toEx : NEx → Ex
  | .atom i => .atom i
  | .const k => .const k
  | .add a b => .add a.toEx b.toEx
  | .mul a b => .mul a.toEx b.toEx
  | .pow a n => .pow a.toEx n

/-- The `Int` atoms of a `Nat` context. -/
def castCtx : List Nat → List Int
  | [] => []
  | x :: l => (x : Int) :: castCtx l

theorem castCtx_getD (l : List Nat) (i : Nat) : (castCtx l).getD i 0 = ((l.getD i 0 : Nat) : Int) := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem NEx.cast_denote (ctx : List Nat) (e : NEx) :
    ((e.denote ctx : Nat) : Int) = e.toEx.denote (castCtx ctx) := by
  induction e with
  | atom i => exact (castCtx_getD ctx i).symm
  | const k => rfl
  | add a b iha ihb =>
    show (((a.denote ctx + b.denote ctx : Nat)) : Int) = _; rw [Int.natCast_add, iha, ihb]; rfl
  | mul a b iha ihb =>
    show (((a.denote ctx * b.denote ctx : Nat)) : Int) = _; rw [Int.natCast_mul, iha, ihb]; rfl
  | pow a n iha =>
    show (((a.denote ctx ^ n : Nat)) : Int) = _; rw [Int.natCast_pow, iha]; rfl

/-- **`iring` on `Nat`**, through the cast to `Int`. -/
theorem neq_of_toPoly (ctx : List Nat) (a b : NEx)
    (h : decide (a.toEx.toPoly = b.toEx.toPoly) = true) : a.denote ctx = b.denote ctx := by
  apply Int.ofNat.inj
  have e := eq_of_toPoly (castCtx ctx) a.toEx b.toEx h
  rw [← NEx.cast_denote, ← NEx.cast_denote] at e
  exact e


/-! ## The tactic -/

section Tactic
open Lean Meta Elab Tactic

/-- A natural-number literal (`3`, `OfNat.ofNat 3`, `Nat.succ`-free). -/
private def natLit? (e : Lean.Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => n.consumeMData.rawNatLit?
    | _ => none

/-- An integer literal: `3`, `Int.ofNat 3`, `((3 : Nat) : Int)`. -/
private def intLit? (e : Lean.Expr) : Option Int :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[t, n, _]) => if t.isConstOf ``Int then n.consumeMData.rawNatLit?.map Int.ofNat
      else none
  | (``Int.ofNat, #[n]) => (natLit? n).map Int.ofNat
  | (``Nat.cast, #[t, _, n]) => if t.isConstOf ``Int then (natLit? n).map Int.ofNat else none
  | (``NatCast.natCast, #[t, _, n]) => if t.isConstOf ``Int then (natLit? n).map Int.ofNat else none
  | _ => none

/-- Reification state: the atoms; the flag says whether a cast of a reducible constant is unfolded. -/
private abbrev RM := ReaderT Bool (StateT (Array Lean.Expr) MetaM)

/-- The index of an atom, up to reducible defeq (which may assign metavariables, as Mathlib's
  `ring` does: a goal `num ?q * d = ...` left by unification is closed by matching atoms). -/
private def atomIdx (e : Lean.Expr) : RM Nat := do
  let atoms ← get
  for h : i in [0:atoms.size] do
    if atoms[i] == e then return i
  for h : i in [0:atoms.size] do
    if ← withReducible (isDefEq atoms[i] e) then return i
  set (atoms.push e)
  return atoms.size

private def intExpr (k : Int) : Lean.Expr :=
  match k with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- Split an exponent `m + k₁ + k₂ ...` (or `succ`) into `m` and the literal part `k`. -/
private partial def peel (n : Lean.Expr) : Lean.Expr × Nat :=
  match n.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, m, l]) =>
    match natLit? l with
    | some k => let (b, j) := peel m; (b, j + k)
    | none => (n, 0)
  | (``Nat.succ, #[m]) => let (b, j) := peel m; (b, j + 1)
  | _ => (n, 0)

/-- A closed exponent: a literal, or a sum of literals (`0 + 2`, `1 + 2`, `succ 3`). -/
private def expLit? (n : Lean.Expr) : Option Nat :=
  match natLit? n with
  | some k => some k
  | none => let (m, k) := peel n; (natLit? m).map (· + k)

/-- Reify an `Int` term: the expression (as a `Lean.Expr` of type `Ex`) and its value.
  `c ^ (m + k)` (literals `c ≥ 0`, `k`) is `c ^ m * c * ... * c`, which is how `^` unfolds; so is
  `↑(x ^ (m + k))` for `x : Nat`. -/
private partial def reifyI (e : Lean.Expr) : RM (Lean.Expr × Ex) := do
  if let some k := intLit? e then
    return (mkApp (mkConst ``Ex.const) (intExpr k), .const k)
  let e' := e.consumeMData
  let isI (t : Lean.Expr) := t.consumeMData.isConstOf ``Int
  match e'.getAppFnArgs with
  | (``HAdd.hAdd, #[a, b, c, _, x, y]) =>
    if isI a && isI b && isI c then bin ``Ex.add .add x y else atom e
  | (``HSub.hSub, #[a, b, c, _, x, y]) =>
    if isI a && isI b && isI c then bin ``Ex.sub .sub x y else atom e
  | (``HMul.hMul, #[a, b, c, _, x, y]) =>
    if isI a && isI b && isI c then bin ``Ex.mul .mul x y else atom e
  | (``Neg.neg, #[a, _, x]) =>
    if isI a then do
      let (ex, vx) ← reifyI x
      return (mkApp (mkConst ``Ex.neg) ex, .neg vx)
    else atom e
  | (``HPow.hPow, #[a, b, c, _, x, n]) =>
    if isI a && b.consumeMData.isConstOf ``Nat && isI c then
      match expLit? n with
      | some k => do
        let (ex, vx) ← reifyI x
        return (mkApp2 (mkConst ``Ex.pow) ex (mkRawNatLit k), .pow vx k)
      | none =>
        -- `Int.pow` unfolds on the exponent only for a literal base `≥ 0` (through `Nat.pow`)
        let (m, k) := peel n
        if k == 0 || !(intLit? x).any (· ≥ 0) then atom e else do
          let (eb, vb) ← atom (mkApp e'.appFn! m)
          let (ex, vx) ← reifyI x
          return ((List.range k).foldl (fun acc _ => mkApp2 (mkConst ``Ex.mul) acc ex) eb,
            (List.range k).foldl (fun acc _ => .mul acc vx) vb)
    else atom e
  | (``Nat.cast, #[t, _, x]) | (``NatCast.natCast, #[t, _, x]) =>
    if isI t then cast e' x else atom e
  | _ => atom e
where
  bin (c : Name) (f : Ex → Ex → Ex) (x y : Lean.Expr) : RM (Lean.Expr × Ex) := do
    let (ex, vx) ← reifyI x
    let (ey, vy) ← reifyI y
    return (mkApp2 (mkConst c) ex ey, f vx vy)
  /-- `↑x` for a `Nat` term `x`: the cast is pushed through `+ × ^` and `succ` (the two sides are
    then defeq by evaluating `Int.add`/`Int.mul` on `Int.ofNat`), anything else is an atom. -/
  cast (c x : Lean.Expr) : RM (Lean.Expr × Ex) := do
    let re (y : Lean.Expr) := mkApp c.appFn! y
    let isN (t : Lean.Expr) := t.consumeMData.isConstOf ``Nat
    match x.consumeMData.getAppFnArgs with
    | (``HAdd.hAdd, #[a, b, d, _, y, z]) =>
      if isN a && isN b && isN d then bin ``Ex.add .add (re y) (re z) else atom c
    | (``HMul.hMul, #[a, b, d, _, y, z]) =>
      if isN a && isN b && isN d then bin ``Ex.mul .mul (re y) (re z) else atom c
    | (``HPow.hPow, #[a, b, d, _, y, n]) =>
      if isN a && isN b && isN d then
        match expLit? n with
        | some k => do
          let (ey, vy) ← reifyI (re y)
          return (mkApp2 (mkConst ``Ex.pow) ey (mkRawNatLit k), .pow vy k)
        | none =>
          let (m, k) := peel n
          if k == 0 then atom c else do
            let (eb, vb) ← atom (re (mkApp x.consumeMData.appFn! m))
            let (ey, vy) ← reifyI (re y)
            return ((List.range k).foldl (fun acc _ => mkApp2 (mkConst ``Ex.mul) acc ey) eb,
              (List.range k).foldl (fun acc _ => .mul acc vy) vb)
      else atom c
    | (``Nat.succ, #[y]) => do
      let (ey, vy) ← reifyI (re y)
      return (mkApp2 (mkConst ``Ex.add) ey (mkApp (mkConst ``Ex.const) (intExpr 1)), .add vy (.const 1))
    | _ => do
      -- a reducible constant (an `abbrev` such as `K0 := 4 * (...) + ...`): unfold and retry
      -- (only on the second attempt: unfolding nested abbrevs can blow up the normal form)
      if !(← read) then atom c else
      let x' ← whnfR x
      -- keep the unfolding only if it exposes arithmetic (not, e.g., a projection `q.den ↦ q.2`)
      let hd := x'.consumeMData.getAppFn
      let arith := (natLit? x').isSome ||
        [``HAdd.hAdd, ``HMul.hMul, ``HPow.hPow, ``Nat.succ].any (fun n => hd.isConstOf n)
      if x' == x || !arith then atom c else cast (re x') x'
  atom (e : Lean.Expr) : RM (Lean.Expr × Ex) := do
    let i ← atomIdx e
    return (mkApp (mkConst ``Ex.atom) (mkRawNatLit i), .atom i)

/-- Reify a `Nat` term. -/
private partial def reifyN (e : Lean.Expr) : RM (Lean.Expr × NEx) := do
  if let some k := natLit? e then
    return (mkApp (mkConst ``NEx.const) (mkRawNatLit k), .const k)
  let e' := e.consumeMData
  let isN (t : Lean.Expr) := t.consumeMData.isConstOf ``Nat
  match e'.getAppFnArgs with
  | (``HAdd.hAdd, #[a, b, c, _, x, y]) =>
    if isN a && isN b && isN c then bin ``NEx.add .add x y else atom e
  | (``HMul.hMul, #[a, b, c, _, x, y]) =>
    if isN a && isN b && isN c then bin ``NEx.mul .mul x y else atom e
  | (``HPow.hPow, #[a, b, c, _, x, n]) =>
    if isN a && isN b && isN c then
      match expLit? n with
      | some k => do
        let (ex, vx) ← reifyN x
        return (mkApp2 (mkConst ``NEx.pow) ex (mkRawNatLit k), .pow vx k)
      | none =>
        let (m, k) := peel n
        if k == 0 then atom e else do
          let (eb, vb) ← atom (mkApp e'.appFn! m)
          let (ex, vx) ← reifyN x
          return ((List.range k).foldl (fun acc _ => mkApp2 (mkConst ``NEx.mul) acc ex) eb,
            (List.range k).foldl (fun acc _ => .mul acc vx) vb)
    else atom e
  | (``Nat.succ, #[x]) => do
    let (ex, vx) ← reifyN x
    return (mkApp2 (mkConst ``NEx.add) ex (mkApp (mkConst ``NEx.const) (mkRawNatLit 1)),
      .add vx (.const 1))
  | _ => atom e
where
  bin (c : Name) (f : NEx → NEx → NEx) (x y : Lean.Expr) : RM (Lean.Expr × NEx) := do
    let (ex, vx) ← reifyN x
    let (ey, vy) ← reifyN y
    return (mkApp2 (mkConst c) ex ey, f vx vy)
  atom (e : Lean.Expr) : RM (Lean.Expr × NEx) := do
    let i ← atomIdx e
    return (mkApp (mkConst ``NEx.atom) (mkRawNatLit i), .atom i)

private def polyEq (p q : Poly) : Bool := decide (p = q)

/-- The identity `∀ ctx, denote ctx a = denote ctx b` as an auxiliary theorem (its statement is
  closed: `a`, `b` are reified terms), applied to `ctx`. The kernel then evaluates the normal forms
  at top level, not deep inside a large proof, where the evaluation added to the nesting can exceed
  its recursion limit. -/
private def auxIdentity (thm den : Name) (ty ctx a b : Lean.Expr) : MetaM Lean.Expr := do
  let trueRfl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let lt := mkApp (mkConst ``List [0]) ty
  let type := Lean.mkForall `ctx .default lt
    (mkApp3 (mkConst ``Eq [1]) ty (mkApp2 (mkConst den) (.bvar 0) a) (mkApp2 (mkConst den) (.bvar 0) b))
  let value := Lean.mkLambda `ctx .default lt (mkAppN (mkConst thm) #[.bvar 0, a, b, trueRfl])
  let n ← mkAuxLemma [] type value
  return mkApp (mkConst n) ctx

/-- Close `lhs = rhs` over `Int` or `Nat` by normal forms. -/
def iringCore (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (ty, lhs, rhs) := (← whnfR t).eq? | throwError "iring: the goal is not an equation"
  let ty ← whnfR ty
  if ty.isConstOf ``Int then
    let go (unf : Bool) := ((do
      let a ← reifyI lhs
      let b ← reifyI rhs
      return (a, b) : RM _).run unf).run #[]
    -- casts of `abbrev`s are atoms first, and unfolded only if that does not close the goal
    let st ← saveState
    let r ← go false
    let (((ea, va), (eb, vb)), atoms) ←
      if polyEq r.1.1.2.toPoly r.1.2.2.toPoly then pure r else do st.restore; go true
    unless polyEq va.toPoly vb.toPoly do
      throwError "iring: not a ring identity (the normal forms differ){indentExpr t}"
    let ctx ← mkListLit (mkConst ``Int) atoms.toList
    let pf ← auxIdentity ``eq_of_toPoly ``Ex.denote (mkConst ``Int) ctx ea eb
    let pty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Int)
      (mkApp2 (mkConst ``Ex.denote) ctx ea) (mkApp2 (mkConst ``Ex.denote) ctx eb)
    unless ← isDefEq pty t do
      throwError "iring: the reified identity does not match the goal{indentExpr t}"
    g.assign pf
  else if ty.isConstOf ``Nat then
    let (((ea, va), (eb, vb)), atoms) ← ((do
      let a ← reifyN lhs
      let b ← reifyN rhs
      return (a, b) : RM _).run false).run #[]
    unless polyEq va.toEx.toPoly vb.toEx.toPoly do
      throwError "iring: not a ring identity (the normal forms differ){indentExpr t}"
    let ctx ← mkListLit (mkConst ``Nat) atoms.toList
    let pf ← auxIdentity ``neq_of_toPoly ``NEx.denote (mkConst ``Nat) ctx ea eb
    let pty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
      (mkApp2 (mkConst ``NEx.denote) ctx ea) (mkApp2 (mkConst ``NEx.denote) ctx eb)
    unless ← isDefEq pty t do
      throwError "iring: the reified identity does not match the goal{indentExpr t}"
    g.assign pf
  else
    throwError "iring: equations over `Int` or `Nat` only{indentExpr t}"

/-- **`iring`**: prove a commutative-ring identity over `Int` (or a commutative-semiring identity
  over `Nat`) by reflection. Proofs within `[propext]`, no Mathlib. Atoms are compared up to
  reducible defeq; exponents must be numerals (`x ^ (n + 1)` is an atom). -/
elab "iring" : tactic => liftMetaFinishingTactic iringCore

/-! ## `ilinear_combination` -/

theorem lc_add {a b c d : Int} (h₁ : a = b) (h₂ : c = d) : a + c = b + d := h₁ ▸ h₂ ▸ rfl
theorem lc_sub {a b c d : Int} (h₁ : a = b) (h₂ : c = d) : a - c = b - d := h₁ ▸ h₂ ▸ rfl
theorem lc_mul {a b c d : Int} (h₁ : a = b) (h₂ : c = d) : a * c = b * d := h₁ ▸ h₂ ▸ rfl
theorem lc_neg {a b : Int} (h : a = b) : -a = -b := h ▸ rfl
theorem lc_close {a b l r : Int} (h : a = b) (h₂ : l - r - (a - b) = 0) : l = r := by
  rw [h, Int.sub_self, Int.sub_zero] at h₂; exact Int.eq_of_sub_eq_zero h₂

/-- A combination of equations: either a proof of `a = b` over `Int`, or an `Int` value. -/
private partial def lcExpand (stx : Lean.Syntax) : TermElabM (Bool × Lean.Expr) := do
  match stx with
  | `(($e)) => lcExpand e
  | `($a + $b) => bin a b ``lc_add ``HAdd.hAdd
  | `($a - $b) => bin a b ``lc_sub ``HSub.hSub
  | `($a * $b) => bin a b ``lc_mul ``HMul.hMul
  | `(-$a) => do
    let (pa, ea) ← lcExpand a
    if pa then return (true, ← mkAppM ``lc_neg #[ea]) else return (false, ← mkAppM ``Neg.neg #[ea])
  | _ => do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← whnfR (← instantiateMVars (← inferType e))
    if let some (ty, _, _) := t.eq? then
      if (← whnfR ty).isConstOf ``Int then return (true, e)
    let e ← Term.elabTermEnsuringType stx (mkConst ``Int)
    Term.synthesizeSyntheticMVarsNoPostponing
    return (false, ← instantiateMVars e)
where
  /-- A value `c` used with a proof becomes the proof `c = c`. -/
  bin (a b : Lean.Syntax) (lem op : Name) : TermElabM (Bool × Lean.Expr) := do
    let (pa, ea) ← lcExpand a
    let (pb, eb) ← lcExpand b
    if !pa && !pb then return (false, ← mkAppM op #[ea, eb])
    let ea ← if pa then pure ea else mkEqRefl ea
    let eb ← if pb then pure eb else mkEqRefl eb
    return (true, ← mkAppM lem #[ea, eb])

/-- **`ilinear_combination e`**: close `l = r` over `Int`, where `e` is a combination (`+ − ×` with
  `Int` coefficients) of equations `aᵢ = bᵢ`: checks `l − r − (Σ cᵢ aᵢ − Σ cᵢ bᵢ) = 0` by `iring`.
  Without `e`, it is `iring`. -/
syntax (name := ilinearCombination) "ilinear_combination" (ppSpace colGt term)? : tactic

@[tactic ilinearCombination] def evalILinearCombination : Tactic := fun stx =>
  match stx with
  | `(tactic| ilinear_combination) => liftMetaFinishingTactic iringCore
  | `(tactic| ilinear_combination $e) => withMainContext do
    let (isPf, pf) ← Term.withSynthesize (lcExpand e)
    let pf ← if isPf then pure pf else mkEqRefl pf
    let g ← getMainGoal
    let some (_, l, r) := (← whnfR (← instantiateMVars (← g.getType))).eq?
      | throwError "ilinear_combination: the goal is not an equation"
    let some (_, a, b) := (← whnfR (← instantiateMVars (← inferType pf))).eq?
      | throwError "ilinear_combination: not an equation"
    let g₂ ← mkFreshExprSyntheticOpaqueMVar
      (← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HSub.hSub #[l, r], ← mkAppM ``HSub.hSub #[a, b]])
        (mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0)))
    iringCore g₂.mvarId!
    g.assign (mkAppN (mkConst ``lc_close) #[a, b, l, r, pf, g₂])
    replaceMainGoal []
  | _ => throwUnsupportedSyntax

/-! ## `iring_nf` -/

/-- Group a sorted monomial into `(atom, exponent)` runs. -/
private def runs : Mon → List (Nat × Nat)
  | [] => []
  | i :: is => match runs is with
    | (j, k) :: rest => if i == j then (j, k + 1) :: rest else (i, 1) :: (j, k) :: rest
    | [] => [(i, 1)]

/-- The monomial `aᵢ ^ kᵢ * aⱼ ^ kⱼ * ...` (left-nested, `^ 1` omitted, as Mathlib's `ring_nf`
  prints it), or `none` for the empty monomial. -/
private def monExpr (atoms : Array Lean.Expr) (m : Mon) : Option Lean.Expr :=
  let pw (r : Nat × Nat) := if r.2 == 1 then atoms[r.1]! else mkIntPowNat atoms[r.1]! (mkNatLit r.2)
  match runs m with
  | [] => none
  | r :: rs => some (rs.foldl (fun acc r => mkIntMul acc (pw r)) (pw r))

/-- `m * |c|` (or `m` when `|c| = 1`, or `|c|` for the empty monomial): the coefficient last, as
  Mathlib's `ring_nf` prints it, so that `omega` reads `x * y * 2` as twice the atom `x * y`. -/
private def termExpr (atoms : Array Lean.Expr) (c : Int) (m : Mon) : Lean.Expr :=
  match monExpr atoms m with
  | none => mkIntLit c.natAbs
  | some e => if c.natAbs = 1 then e else mkIntMul e (mkIntLit c.natAbs)

/-- The normal-form expression: terms in the monomial order, `+`/`-` by the coefficient's sign. -/
private def polyExpr (atoms : Array Lean.Expr) : Poly → Lean.Expr
  | [] => mkIntLit 0
  | (c, m) :: rest =>
    let first := if c < 0 then mkIntNeg (termExpr atoms c m) else termExpr atoms c m
    rest.foldl (fun acc (c, m) =>
      if c < 0 then mkIntSub acc (termExpr atoms c m) else mkIntAdd acc (termExpr atoms c m)) first

/-- Normalise the `Int` terms `es` (shared atoms): for each, the normal form and a proof
  `e = nf` (`none` when the normal form is `e` itself). -/
private def nfInts (ref : IO.Ref (Array Lean.Expr)) (es : Array Lean.Expr) :
    MetaM (Array (Lean.Expr × Option Lean.Expr)) := do
  let (rs, atoms) ← ((es.mapM reifyI : RM _).run true).run (← ref.get)
  ref.set atoms
  let nfs := rs.map fun (_, v) => polyExpr atoms v.toPoly
  let (rnfs, atoms') ← ((nfs.mapM reifyI : RM _).run true).run atoms
  unless atoms'.size == atoms.size do throwError "iring_nf: internal error (new atoms)"
  let ctx ← mkListLit (mkConst ``Int) atoms.toList
  let mut out := #[]
  for ((e, nf), ((ea, va), (enf, vnf))) in (es.zip nfs).zip (rs.zip rnfs) do
    if nf == e then out := out.push (e, none); continue
    unless polyEq va.toPoly vnf.toPoly do throwError "iring_nf: internal error (normal form)"
    let pf ← auxIdentity ``eq_of_toPoly ``Ex.denote (mkConst ``Int) ctx ea enf
    let pty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Int)
      (mkApp2 (mkConst ``Ex.denote) ctx ea) (mkApp2 (mkConst ``Ex.denote) ctx enf)
    let want := mkIntEq e nf
    unless ← isDefEq pty want do throwError "iring_nf: the normal form does not match{indentExpr e}"
    out := out.push (nf, some (← mkExpectedTypeHint pf want))
  return out

/-- Rewrite a proposition `p` whose atoms are `Int` comparisons (`= ≠ ≤ < ≥ >`, under `¬ ∧ ∨ ↔`
  and non-dependent `→`):
  the new proposition and a proof `p = p'`, or `none` if nothing changes. Atoms are numbered in
  `ref`, shared by all locations of one call, so equal products print alike everywhere. -/
private partial def nfProp (ref : IO.Ref (Array Lean.Expr)) (p : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let p := p.consumeMData
  let isI (t : Lean.Expr) := t.consumeMData.isConstOf ``Int
  if let .forallE n a b bi := p then
    -- a non-dependent implication `a → b`
    if b.hasLooseBVars then return none
    let ra ← nfProp ref a
    let rb ← nfProp ref b
    if ra.isNone && rb.isNone then return none
    let (a', ha) ← match ra with | some r => pure r | none => pure (a, ← mkEqRefl a)
    let (b', hb) ← match rb with | some r => pure r | none => pure (b, ← mkEqRefl b)
    return some (.forallE n a' b' bi, ← mkAppM ``implies_congr #[ha, hb])
  let (fn, args) := p.getAppFnArgs
  match fn, args with
  | ``Not, #[q] =>
    let some (q', h) ← nfProp ref q | return none
    return some (mkNot q', ← mkCongrArg (mkConst ``Not) h)
  | ``And, #[a, b] | ``Or, #[a, b] | ``Iff, #[a, b] =>
    let ra ← nfProp ref a
    let rb ← nfProp ref b
    if ra.isNone && rb.isNone then return none
    let (a', ha) ← match ra with | some r => pure r | none => pure (a, ← mkEqRefl a)
    let (b', hb) ← match rb with | some r => pure r | none => pure (b, ← mkEqRefl b)
    return some (mkApp2 (mkConst fn) a' b', ← mkCongr (← mkCongrArg (mkConst fn) ha) hb)
  | ``Eq, #[t, _, _] | ``Ne, #[t, _, _] | ``LE.le, #[t, _, _, _] | ``LT.lt, #[t, _, _, _]
  | ``GE.ge, #[t, _, _, _] | ``GT.gt, #[t, _, _, _] =>
    unless isI t do return none
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    let r ← nfInts ref #[a, b]
    let (a', ha) := r[0]!
    let (b', hb) := r[1]!
    if ha.isNone && hb.isNone then return none
    let f := mkAppN (mkConst fn p.getAppFn.constLevels!) (args.extract 0 (args.size - 2))
    let ha ← match ha with | some h => pure h | none => mkEqRefl a
    let hb ← match hb with | some h => pure h | none => mkEqRefl b
    return some (mkApp2 f a' b', ← mkCongr (← mkCongrArg f ha) hb)
  | _, _ => return none

/-- Close `a = a` (after normalisation); like Mathlib's `ring_nf`, `a ≤ a` is left open. -/
private def closeTrivial (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  match t.consumeMData.getAppFnArgs with
  | (``Eq, #[_, a, b]) => if a == b then g.assign (← mkEqRefl a); return true else return false
  | _ => return false

/-- **`iring_nf`** (`at h ... ⊢` allowed): rewrite every `Int` comparison `a ⋈ b` (`= ≠ ≤ < ≥ >`,
  possibly under `¬`) in the goal or the hypotheses into `nf a ⋈ nf b`, the normal forms as sums of
  `c * monomial` with atoms in a fixed order, so that `omega` sees equal nonlinear products as the
  same atom. Closes `a = a`. Atoms are compared up to reducible defeq; proofs within
  `[propext]`. Unlike Mathlib's `ring_nf` it does not look inside other terms, and leaves a
  location unchanged (without failing) when nothing normalises. -/
syntax (name := iringNF) "iring_nf" (Parser.Tactic.location)? : tactic

@[tactic iringNF] def evalIRingNF : Tactic := fun stx => do
  let loc := expandOptLocation stx[1]
  let ref ← IO.mkRef (#[] : Array Lean.Expr)
  withLocation loc
    (atLocal := fun fv => liftMetaTactic1 fun g => g.withContext do
      let t ← instantiateMVars (← fv.getType)
      let some (t', h) ← nfProp ref t | return g
      return (← g.replaceLocalDecl fv t' h).mvarId)
    (atTarget := liftMetaTactic fun g => g.withContext do
      let t ← instantiateMVars (← g.getType)
      let some (t', h) ← nfProp ref t | return [g]
      let g' ← g.replaceTargetEq t' h
      if ← closeTrivial g' then return [] else return [g'])
    (failed := fun _ => throwError "iring_nf: failed")

end Tactic

end TDLean.IR
