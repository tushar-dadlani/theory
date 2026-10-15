import Std

/-!
# Constructive arithmetic core — first verified slice

Multiplication is Cartesian pairing. Removal is supplied as explicit data,
not extracted from a bare existential proposition. All collections are positive.
`Nat` and `Fin` are used for finite indexing and auditing; this file does NOT
claim to reconstruct arithmetic without Lean's pre-existing natural numbers.

Check with Lean 4.19.0: `lean ArithmeticCore.lean`.

IN THIS REPOSITORY (TDLean.Core). Imported unchanged apart from the namespace; the original
trailing `#print axioms` block and `#eval`s are replaced by `#guard_msgs` guards in
`TDLean/Audit/CoreWave1.lean`, which fail the build if any listed declaration acquires an
axiom (tier L0, stricter than the L1 of the rest of TDLean). The project builds with
`autoImplicit := false`, so the implicit `A B C` the original relies on are declared with
`variable`. This module imports no mathlib.
Its link to mathlib (`Equiv`, `Fintype.card`, `Nat.Prime`) is `TDLean.Core.Bridge`.

VERIFIED SCOPE
* Explicit matchings, their inverses, and composition.
* Positive finite collection expressions retaining join/grid shape.
* A constructed inhabitant for every collection.
* Multiplication commutativity/associativity up to explicit matching.
* Joining commutativity up to explicit matching.
* Supplied removal certificates and their preservation under multiplication.
* An independently indexed 13-point collection partitioned into 3 points
  and a 2-by-5 grid, with both directions proved inverse.
* Numerical checks: the remainder has 10 points; doubling it gives 20.

LIMITS
This is a first formal slice, not all of arithmetic. Removal consumes a
certificate supplied as data; it is not yet a search procedure for arbitrary
collections. Independence of the remainder from arbitrary matchings, general
cardinality invariance, division with remainder, primes, and unique
factorization are not proved here. No quotient equality of collections is
assumed: a matching remains explicit evidence. Joining is additional structure,
not derived from multiplication. Natural-number indexing is existing Lean
infrastructure, not an arithmetic foundation derived from prime generators.

VALIDATION
Lean 4.19.0 accepted this file with exit code 0. Every audited declaration
below reported "does not depend on any axioms"; evaluations returned 10 and 20.
This includes no dependence on Classical.choice, propext, Quot.sound, or
sorryAx. Lean's type-theoretic rules, inductive types, and kernel are still
part of the trusted foundation. `decide` checks finite cases in the kernel;
`native_decide` is not used.
-/

namespace TDLean.Core.ArithmeticCore

/-- An explicit reversible matching; pointwise inverse laws need no funext. -/
structure Matching (A B : Type) where
  forward : A → B
  backward : B → A
  backward_forward : ∀ a, backward (forward a) = a
  forward_backward : ∀ b, forward (backward b) = b

section
variable {A B C : Type}

def Matching.refl (A : Type) : Matching A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Matching.symm (e : Matching A B) : Matching B A :=
  ⟨e.backward, e.forward, e.forward_backward, e.backward_forward⟩

def Matching.trans (e : Matching A B) (f : Matching B C) : Matching A C where
  forward a := f.forward (e.forward a)
  backward c := e.backward (f.backward c)
  backward_forward a := by
    rw [f.backward_forward, e.backward_forward]
  forward_backward c := by
    rw [e.forward_backward, f.forward_backward]

end

/-- Finite positive collections, with shape retained. -/
inductive Collection where
  | line (index : Nat)
  | join (left right : Collection)
  | grid (left right : Collection)

def Collection.Point : Collection → Type
  | .line n => Fin (n + 1)
  | .join A B => Sum A.Point B.Point
  | .grid A B => A.Point × B.Point

/-- A concrete inhabitant for every collection; no selection axiom. -/
def Collection.sample : (A : Collection) → A.Point
  | .line n => ⟨0, Nat.zero_lt_succ n⟩
  | .join A _ => Sum.inl A.sample
  | .grid A B => (A.sample, B.sample)

/-- Numerical bookkeeping; not the definition of structural matching. -/
def Collection.count : Collection → Nat
  | .line n => n + 1
  | .join A B => A.count + B.count
  | .grid A B => A.count * B.count

def gridSwap (A B : Collection) :
    Matching (Collection.grid A B).Point (Collection.grid B A).Point where
  forward x := (x.2, x.1)
  backward x := (x.2, x.1)
  backward_forward _ := rfl
  forward_backward _ := rfl

def gridAssociate (A B C : Collection) :
    Matching (Collection.grid (.grid A B) C).Point
      (Collection.grid A (.grid B C)).Point where
  forward x := (x.1.1, (x.1.2, x.2))
  backward x := ((x.1, x.2.1), x.2.2)
  backward_forward _ := rfl
  forward_backward _ := rfl

def joinSwap (A B : Collection) :
    Matching (Collection.join A B).Point (Collection.join B A).Point where
  forward := fun x => match x with
    | .inl a => .inr a
    | .inr b => .inl b
  backward := fun x => match x with
    | .inl b => .inr b
    | .inr a => .inl a
  backward_forward x := by cases x <;> rfl
  forward_backward x := by cases x <;> rfl

variable {A B : Collection}

/-- A removal certificate specifies exactly the removed and remaining points.
The remainder is positive because it is itself a Collection. -/
structure Removal (whole part : Collection) where
  remainder : Collection
  split : Matching whole.Point (Sum part.Point remainder.Point)

/-- The remainder is returned as data, not obtained with Classical.choice. -/
def subtractWithCertificate (r : Removal A B) : Collection := r.remainder

/-- Joining explicitly supplies a certified extension. -/
def removeJoinedLeft (A B : Collection) : Removal (.join A B) A where
  remainder := B
  split := Matching.refl _

/-- Multiplication preserves a supplied removal, point by point. -/
def Removal.multiplyRight (r : Removal A B) (C : Collection) :
    Removal (.grid A C) (.grid B C) where
  remainder := .grid r.remainder C
  split := {
    forward := fun x => match r.split.forward x.1 with
      | .inl b => .inl (b, x.2)
      | .inr d => .inr (d, x.2)
    backward := fun x => match x with
      | .inl bc => (r.split.backward (.inl bc.1), bc.2)
      | .inr dc => (r.split.backward (.inr dc.1), dc.2)
    backward_forward := by
      intro x
      cases x with
      | mk a c =>
        cases h : r.split.forward a with
        | inl b =>
          have ha := r.split.backward_forward a
          rw [h] at ha
          exact congrArg (fun z => (z, c)) ha
        | inr d =>
          have ha := r.split.backward_forward a
          rw [h] at ha
          exact congrArg (fun z => (z, c)) ha
    forward_backward := by
      intro x
      cases x with
      | inl bc =>
        dsimp
        rw [r.split.forward_backward]
        rfl
      | inr dc =>
        dsimp
        rw [r.split.forward_backward]
        rfl
  }

def two : Collection := .line 1
def three : Collection := .line 2
def five : Collection := .line 4
def thirteen : Collection := .line 12

/-- A computable partition of the independently indexed thirteen points. -/
def split13Forward (i : Fin 13) : Sum (Fin 3) (Fin 2 × Fin 5) :=
  if h : i.val < 3 then
    .inl ⟨i.val, h⟩
  else
    .inr (⟨(i.val - 3) / 5,
              (show ∀ j : Fin 13, (j.val - 3) / 5 < 2 from by decide) i⟩,
           ⟨(i.val - 3) % 5,
              (show ∀ j : Fin 13, (j.val - 3) % 5 < 5 from by decide) i⟩)

def split13Backward : Sum (Fin 3) (Fin 2 × Fin 5) → Fin 13
  | .inl i => ⟨i.val,
      (show ∀ j : Fin 3, j.val < 13 from by decide) i⟩
  | .inr (row, col) => ⟨3 + row.val * 5 + col.val,
      (show ∀ r : Fin 2, ∀ c : Fin 5, 3 + r.val * 5 + c.val < 13
        from by decide) row col⟩

/-- Both inverse laws are kernel-checked by finite computation. -/
def thirteenSplit :
    Matching thirteen.Point (Sum three.Point (Collection.grid two five).Point) where
  forward := split13Forward
  backward := split13Backward
  backward_forward :=
    (show ∀ i : Fin 13, split13Backward (split13Forward i) = i from by decide)
  forward_backward := by
    intro b
    cases b with
    | inl i =>
      exact (show ∀ j : Fin 3,
        split13Forward (split13Backward (.inl j)) = .inl j from by decide) i
    | inr rc =>
      exact (show ∀ r : Fin 2, ∀ c : Fin 5,
        split13Forward (split13Backward (.inr (r, c))) = .inr (r, c)
        from by decide) rc.1 rc.2

def thirteenMinusThree : Removal thirteen three where
  remainder := .grid two five
  split := thirteenSplit

theorem remainder_is_two_by_five :
    subtractWithCertificate thirteenMinusThree = .grid two five := rfl

theorem remainder_has_ten_points :
    (subtractWithCertificate thirteenMinusThree).count = 10 := rfl

theorem removed_part_has_three_points : three.count = 3 := rfl

theorem original_has_thirteen_points : thirteen.count = 13 := rfl

def doubledRemoval := thirteenMinusThree.multiplyRight two

theorem doubled_remainder_has_twenty_points :
    doubledRemoval.remainder.count = 20 := rfl

end TDLean.Core.ArithmeticCore
