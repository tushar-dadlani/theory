/-
  TDLean.Core.DivAdd -- the division-and-addition view agrees with the grid view.

  `DivAddCore` (no mathlib, L0) defines division by repeated subtraction, `A ≅ D ⊕ ⋯ ⊕ D ⊕ R`
  with no grid. Here (tier L1, through `CountingCore`'s choice-free cardinality invariance):

  * `copiesGrid`: `q + 1` joined copies of `D` match the grid `line q × D`, so a quotient carried
    by joins is a quotient carried by a grid;
  * `SubDiv.toDivision`, `ofDivision`: the two kinds of certificate convert into each other with
    the same quotient and remainder counts;
  * `SubDiv.spec`: every repeated-subtraction certificate computes `Nat`'s `/` and `%`;
  * `subDivide`: a computable repeated-subtraction division for every `A`, `D`;
  * `isPrimeDA_iff`: primes in the division-and-addition view (no matching onto two or more
    copies of a collection with at least two points) are the structural primes of `Bridge`.
-/
import TDLean.Core.DivAddCore
import TDLean.Core.Factorisation

namespace TDLean.Core.DivAdd

open TDLean.Core.ArithmeticCore TDLean.Core.DivisionCore TDLean.Core.DivAddCore
  TDLean.Core.Division TDLean.Core.Bridge TDLean.Core.Factorisation

variable {A D : Collection}

/-- **`q + 1` copies of `D` are the grid `line q × D`.** -/
def copiesGrid (D : Collection) (q : Nat) :
    Matching (copies D q).Point (Collection.grid (.line q) D).Point :=
  matchOfCount (by rw [count_copies]; rfl)

/-- A matching on the left summand. -/
def sumLeft {X Y Z : Type} (e : Matching X Y) : Matching (Sum X Z) (Sum Y Z) where
  forward := fun x => match x with
    | .inl a => .inl (e.forward a)
    | .inr c => .inr c
  backward := fun x => match x with
    | .inl b => .inl (e.backward b)
    | .inr c => .inr c
  backward_forward x := by cases x <;> simp only [e.backward_forward]
  forward_backward x := by cases x <;> simp only [e.forward_backward]

/-- A repeated-subtraction certificate is a grid certificate. -/
def _root_.TDLean.Core.DivAddCore.SubDiv.toDivision : SubDiv A D → Division A D
  | .under lt => .under lt
  | .exact q m => .exact (.line q) (m.trans (copiesGrid D q))
  | .withRem q R m lt => .withRem (.line q) R (m.trans (sumLeft (copiesGrid D q))) lt

theorem _root_.TDLean.Core.DivAddCore.SubDiv.toDivision_counts (c : SubDiv A D) :
    c.toDivision.quotCount = c.quotCount ∧ c.toDivision.remCount = c.remCount := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- The counts of a certificate: `A = q·D + r` with `r < D`, read off the matchings. -/
theorem _root_.TDLean.Core.DivAddCore.SubDiv.count_eq :
    (c : SubDiv A D) → c.remCount + D.count * c.quotCount = A.count ∧ c.remCount < D.count
  | .under lt => by
    have h := removal_count_eq lt
    refine ⟨by show A.count + D.count * 0 = A.count; rw [Nat.mul_zero, Nat.add_zero], ?_⟩
    show A.count < D.count
    rw [h]; exact Nat.lt_add_of_pos_right (count_pos _)
  | .exact q m => by
    have h := count_eq_of_matching m
    rw [count_copies] at h
    refine ⟨?_, count_pos D⟩
    show 0 + D.count * (q + 1) = A.count
    rw [Nat.zero_add, Nat.mul_comm, h]
  | .withRem q R m lt => by
    have h := count_eq_of_matching m
    have hr := removal_count_eq lt
    refine ⟨?_, ?_⟩
    · show R.count + D.count * (q + 1) = A.count
      rw [h]; show R.count + D.count * (q + 1) = (copies D q).count + R.count
      rw [count_copies, Nat.mul_comm, Nat.add_comm]
    · show R.count < D.count
      rw [hr]; exact Nat.lt_add_of_pos_right (count_pos _)

/-- **Every repeated-subtraction certificate computes `Nat`'s quotient and remainder**
  (choice-free, unlike the grid route through `Division.spec`). -/
theorem _root_.TDLean.Core.DivAddCore.SubDiv.spec (c : SubDiv A D) :
    c.quotCount = A.count / D.count ∧ c.remCount = A.count % D.count := by
  have := (Nat.div_mod_unique (count_pos D)).2 c.count_eq
  exact ⟨this.1.symm, this.2.symm⟩

/-- `Q × D` is `Q.count` copies of `D`. -/
def gridCopies (Q D : Collection) :
    Matching (Collection.grid Q D).Point (copies D (Q.count - 1)).Point :=
  matchOfCount (by
    rw [count_copies, Nat.sub_add_cancel (count_pos Q)]; rfl)

/-- A grid certificate is a repeated-subtraction certificate. -/
def ofDivision : Division A D → SubDiv A D
  | .under lt => .under lt
  | .exact Q m => .exact (Q.count - 1) (m.trans (gridCopies Q D))
  | .withRem Q R m lt => .withRem (Q.count - 1) R (m.trans (sumLeft (gridCopies Q D))) lt

/-- **Division by repeated subtraction**, computably, for every `A` and `D`. -/
def subDivide (A D : Collection) : SubDiv A D := ofDivision (divide A D)

theorem subDivide_spec (A D : Collection) :
    (subDivide A D).quotCount = A.count / D.count ∧ (subDivide A D).remCount = A.count % D.count :=
  (subDivide A D).spec

/-- The L0 certificate `13 = 5 + 5 + 3` and the computed one agree, as they must. -/
theorem thirteen_sub_five_agrees :
    thirteenSubFive.quotCount = (subDivide thirteen five).quotCount ∧
      thirteenSubFive.remCount = (subDivide thirteen five).remCount := by
  rw [thirteenSubFive.spec.1, thirteenSubFive.spec.2, (subDivide thirteen five).spec.1,
    (subDivide thirteen five).spec.2]; exact ⟨rfl, rfl⟩

/-- **Primes in the division-and-addition view are the structural primes.** -/
theorem isPrimeDA_iff (A : Collection) : IsPrimeDA A ↔ IsPrimeCollection A := by
  constructor
  · rintro ⟨h2, hno⟩
    refine ⟨h2, fun ⟨B, C, hB, hC, ⟨e⟩⟩ => hno B (C.count - 2) hB ?_⟩
    exact e.trans (matchOfCount (by
      rw [count_copies]; show B.count * C.count = _
      rw [Nat.mul_comm, show C.count - 2 + 1 + 1 = C.count by omega]))
  · rintro ⟨h2, hno⟩
    refine ⟨h2, fun D q hD e => hno ⟨.line (q + 1), D, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q)),
      hD, ⟨e.trans (copiesGrid D (q + 1))⟩⟩⟩

end TDLean.Core.DivAdd
