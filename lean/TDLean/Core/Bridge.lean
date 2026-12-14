/-
  TDLean.Core.Bridge -- `ArithmeticCore` meets mathlib and the symbol ladder.

  `ArithmeticCore` builds arithmetic on explicit matchings between positive finite collections
  and imports no mathlib. This module connects it to the rest of TDLean, and closes three items
  of its own LIMITS list at tier L1 (the core itself stays L0):

  * `matchingEquiv`: a `Matching A B` is exactly a mathlib `A ≃ B`, data for data.
  * `card_point`: `count` is the cardinality of the point type, so **cardinality invariance**
    holds -- matched collections have equal counts (`count_eq_of_matching`), and a matching
    exists iff the counts agree (`matching_nonempty_iff`).
  * **Independence of the remainder**: any two removals of the same part leave matchable
    remainders (`remainder_unique`), and a removal exists iff the part is strictly smaller
    (`removal_nonempty_iff`). Positivity is why it is *strictly*: there is no empty collection,
    so `n − n` has no certificate.
  * **Primes**: a collection with at least two points is prime-sized iff it cannot be matched
    onto a grid of two collections with at least two points each (`prime_iff_no_grid`). This
    is a structural description of the primes -- the "primes from symbols" that the Rocq
    ladder never states (LEDGER §3.4) -- made precise: primality is the absence of a
    nontrivial grid shape.

  TIERS. The links to mathlib (`card_point` onward, through `prime_iff_no_grid`) are L1, since
  they go through `Fintype.card`. Every finite matching below (`sym*Matching`, `crt6`,
  `cubeSplit`, `fanoRemoval`) is L0, like the core: kernel `decide` with Lean core's
  `Nat.decidableForallFin` and case splits, never mathlib's `Fintype` instances (which bring
  `Classical.choice`) nor pattern matches on `Fin` literals (which bring `propext`).

  The symbol ladder sits inside the core: one, two
  and three symbols are the points of `line 0`, `two`, `three`; the ℤ/6 table of
  `TwoThreeBundle_CRT.v` is an explicit matching `line 5 ≅ grid two three`; and the Fano plane
  is the remainder of removing the origin from the cube `grid two (grid two two)`, i.e.
  `7 = 2³ − 1` as a removal certificate rather than as numerology.
-/
import TDLean.Core.ArithmeticCore
import TDLean.Core.CountingCore
import TDLean.Symbols.Fano
import TDLean.Symbols.Line
import TDLean.Symbols.Point
import TDLean.Symbols.Triangle
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Prime.Basic
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.Core.Bridge

open TDLean.Core.ArithmeticCore

/-! ## Matchings are equivalences -/

/-- `Matching A B ≃ (A ≃ B)`: the two notions carry the same data. -/
def matchingEquiv (A B : Type) : Matching A B ≃ (A ≃ B) where
  toFun e := ⟨e.forward, e.backward, e.backward_forward, e.forward_backward⟩
  invFun e := ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Points are finite, and `count` is their cardinality -/

/-- Decidable equality of points, by recursion on the shape. -/
@[reducible] def decEqPoint : (A : Collection) → DecidableEq A.Point
  | .line n => inferInstanceAs (DecidableEq (Fin (n + 1)))
  | .join A B =>
    letI := decEqPoint A; letI := decEqPoint B; inferInstanceAs (DecidableEq (A.Point ⊕ B.Point))
  | .grid A B =>
    letI := decEqPoint A; letI := decEqPoint B; inferInstanceAs (DecidableEq (A.Point × B.Point))

instance (A : Collection) : DecidableEq A.Point := decEqPoint A

/-- Finiteness of points, by recursion on the shape. -/
@[reducible] def fintypePoint : (A : Collection) → Fintype A.Point
  | .line n => inferInstanceAs (Fintype (Fin (n + 1)))
  | .join A B =>
    letI := fintypePoint A; letI := fintypePoint B; inferInstanceAs (Fintype (A.Point ⊕ B.Point))
  | .grid A B =>
    letI := fintypePoint A; letI := fintypePoint B; inferInstanceAs (Fintype (A.Point × B.Point))

instance (A : Collection) : Fintype A.Point := fintypePoint A

/-- `count` is the number of points. -/
theorem card_point : ∀ A : Collection, Fintype.card A.Point = A.count
  | .line n => Fintype.card_fin (n + 1)
  | .join A B => by
    have := @Fintype.card_sum A.Point B.Point (fintypePoint A) (fintypePoint B)
    rw [card_point A, card_point B] at this
    exact this
  | .grid A B => by
    have := @Fintype.card_prod A.Point B.Point (fintypePoint A) (fintypePoint B)
    rw [card_point A, card_point B] at this
    exact this

/-- Every collection is positive. -/
theorem count_pos : ∀ A : Collection, 0 < A.count
  | .line n => Nat.succ_pos n
  | .join A _ => Nat.add_pos_left (count_pos A) _
  | .grid A B => Nat.mul_pos (count_pos A) (count_pos B)

/-! ## Cardinality invariance -/

/-- Matched collections have the same count. (LIMITS: "general cardinality invariance".) -/
theorem count_eq_of_matching {A B : Collection} (e : Matching A.Point B.Point) :
    A.count = B.count :=
  CountingCore.count_eq_of_matching e

/-- A matching exists exactly when the counts agree. -/
theorem matching_nonempty_iff (A B : Collection) :
    Nonempty (Matching A.Point B.Point) ↔ A.count = B.count :=
  CountingCore.matching_nonempty_iff A B

/-! ## Removal -/

/-- A removal splits the count: `whole = part + remainder`. -/
theorem removal_count_eq {A B : Collection} (r : Removal A B) :
    A.count = B.count + r.remainder.count :=
  count_eq_of_matching (B := .join B r.remainder) r.split

/-- (LIMITS: "independence of the remainder from arbitrary matchings".) Two removals of the
  same part leave remainders of the same size, hence matchable ones. -/
theorem remainder_unique {A B : Collection} (r₁ r₂ : Removal A B) :
    Nonempty (Matching r₁.remainder.Point r₂.remainder.Point) := by
  have h₁ := removal_count_eq r₁; have h₂ := removal_count_eq r₂
  exact (matching_nonempty_iff _ _).2 (by omega)

/-- A removal certificate exists exactly when the part is strictly smaller: positivity rules
  out removing everything. -/
theorem removal_nonempty_iff (A B : Collection) :
    Nonempty (Removal A B) ↔ B.count < A.count := by
  constructor
  · rintro ⟨r⟩; have := removal_count_eq r; have := count_pos r.remainder; omega
  · intro h
    obtain ⟨e⟩ := (matching_nonempty_iff A (.join B (.line (A.count - B.count - 1)))).2
      (by simp only [Collection.count]; omega)
    exact ⟨⟨_, e⟩⟩

/-! ## Primes are the collections with no nontrivial grid shape -/

/-- `A` can be matched onto a grid of two collections, each with at least two points. -/
def HasGridShape (A : Collection) : Prop :=
  ∃ B C : Collection, 2 ≤ B.count ∧ 2 ≤ C.count ∧
    Nonempty (Matching A.Point (Collection.grid B C).Point)

theorem hasGridShape_iff (A : Collection) :
    HasGridShape A ↔ 2 ≤ A.count ∧ ¬ A.count.Prime := by
  constructor
  · rintro ⟨B, C, hB, hC, ⟨e⟩⟩
    have h : A.count = B.count * C.count := count_eq_of_matching e
    refine ⟨by rw [h]; nlinarith, fun hp => ?_⟩
    rcases hp.eq_one_or_self_of_dvd B.count ⟨C.count, h⟩ with h1 | h1
    · omega
    · have : C.count = 1 := by
        have hpos := count_pos C
        rw [h1] at h; nlinarith
      omega
  · rintro ⟨h2, hnp⟩
    obtain ⟨m, ⟨k, hk⟩, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 h2 hnp
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · rw [Nat.mul_zero] at hk; omega
      · rw [Nat.mul_one] at hk; omega
      · omega
    refine ⟨.line (m - 1), .line (k - 1), by simp only [Collection.count]; omega,
      by simp only [Collection.count]; omega, (matching_nonempty_iff _ _).2 ?_⟩
    simp only [Collection.count]
    rw [hk, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

/-- **Primes, structurally**: `A.count` is prime iff `A` has at least two points and no
  matching onto a grid `B × C` with `B, C` of at least two points each. -/
theorem prime_iff_no_grid (A : Collection) :
    A.count.Prime ↔ 2 ≤ A.count ∧ ¬ HasGridShape A := by
  rw [hasGridShape_iff]
  exact ⟨fun hp => ⟨hp.two_le, fun h => h.2 hp⟩, fun ⟨h2, h⟩ => by_contra fun hp => h ⟨h2, hp⟩⟩

/-! ## The symbol ladder inside the core -/

/- The finite checks below are kernel `decide` with Lean core's `Nat.decidableForallFin` (as in
`ArithmeticCore`), not mathlib's `Fintype` instance, and case splits on the symbol types instead
of their derived `Fintype`: that keeps them axiom-free (tier L0) although this module imports
mathlib. -/
attribute [local instance high] Nat.decidableForallFin

def sym1Fwd (_ : Symbols.Point.Sym1) : Fin 1 := ⟨0, by decide⟩
def sym1Bwd (_ : Fin 1) : Symbols.Point.Sym1 := .S

/-- One symbol is the point of `line 0` (whose points are `Fin 1` by definition). -/
def sym1Matching : Matching Symbols.Point.Sym1 (Collection.line 0).Point :=
  (⟨sym1Fwd, sym1Bwd, fun | .S => rfl, (by decide : ∀ x : Fin 1, sym1Fwd (sym1Bwd x) = x)⟩ :
    Matching Symbols.Point.Sym1 (Fin 1))

def sym2Fwd : Symbols.Line.Sym2 → Fin 2 | .S_zero => ⟨0, by decide⟩ | .S_one => ⟨1, by decide⟩
def sym2Bwd (x : Fin 2) : Symbols.Line.Sym2 := if x.val = 0 then .S_zero else .S_one

/-- Two symbols are the points of `two`. -/
def sym2Matching : Matching Symbols.Line.Sym2 two.Point :=
  (⟨sym2Fwd, sym2Bwd, fun | .S_zero => rfl | .S_one => rfl,
    (by decide : ∀ x : Fin 2, sym2Fwd (sym2Bwd x) = x)⟩ : Matching Symbols.Line.Sym2 (Fin 2))

def sym3Fwd : Symbols.Triangle.Sym3 → Fin 3
  | .F => ⟨0, by decide⟩ | .I => ⟨1, by decide⟩ | .N => ⟨2, by decide⟩
def sym3Bwd (x : Fin 3) : Symbols.Triangle.Sym3 :=
  if x.val = 0 then .F else if x.val = 1 then .I else .N

/-- Three symbols are the points of `three`. -/
def sym3Matching : Matching Symbols.Triangle.Sym3 three.Point :=
  (⟨sym3Fwd, sym3Bwd, fun | .F => rfl | .I => rfl | .N => rfl,
    (by decide : ∀ x : Fin 3, sym3Fwd (sym3Bwd x) = x)⟩ : Matching Symbols.Triangle.Sym3 (Fin 3))

theorem crt6_dec : ∀ b : Fin 2, ∀ s : Fin 3,
    (4 * s.val + 3 * b.val) % 6 % 2 = b.val ∧ (4 * s.val + 3 * b.val) % 6 % 3 = s.val := by
  decide

/-- The ℤ/6 table of `TwoThreeBundle_CRT.v` as an explicit matching `line 5 ≅ grid two three`:
  forward is `n ↦ (n mod 2, n mod 3)`, backward is Rocq's `crt_class (b, s) = (4s + 3b) mod 6`. -/
def crt6 : Matching (Collection.line 5).Point (Collection.grid two three).Point :=
  (⟨fun n => (⟨n.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨n.val % 3, Nat.mod_lt _ (by decide)⟩),
    fun x => ⟨(4 * x.2.val + 3 * x.1.val) % 6, Nat.mod_lt _ (by decide)⟩, by decide,
    fun ⟨b, s⟩ => Prod.ext (Fin.eq_of_val_eq (crt6_dec b s).1)
      (Fin.eq_of_val_eq (crt6_dec b s).2)⟩ :
    Matching (Fin 6) (Fin 2 × Fin 3))

/-- `v = 4a + 2b + c`, the binary value of a cube point. -/
def cubeVal (x : Fin 2 × Fin 2 × Fin 2) : Nat := 4 * x.1.val + 2 * x.2.1.val + x.2.2.val

/-- The cube point with binary digits of `v`. -/
def cubeOf (v : Nat) : Fin 2 × Fin 2 × Fin 2 :=
  (⟨v / 4 % 2, Nat.mod_lt _ (by decide)⟩, ⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨v % 2, Nat.mod_lt _ (by decide)⟩)

theorem cubeVal_bound : ∀ a b c : Fin 2, cubeVal (a, b, c) - 1 < 7 := by decide

/-- Forward: the origin is removed, a point of value `v ≥ 1` goes to `v − 1`. -/
def cubeFwd (x : Fin 2 × Fin 2 × Fin 2) : Fin 1 ⊕ Fin 7 :=
  if cubeVal x = 0 then .inl ⟨0, Nat.zero_lt_one⟩
  else .inr ⟨cubeVal x - 1, cubeVal_bound x.1 x.2.1 x.2.2⟩

/-- Backward: the origin, or the point of value `w + 1`. -/
def cubeBwd : Fin 1 ⊕ Fin 7 → Fin 2 × Fin 2 × Fin 2
  | .inl _ => cubeOf 0
  | .inr w => cubeOf (w.val + 1)

/-- The cube `(Fin 2)³` minus its origin, as an explicit split into `Fin 1 ⊕ Fin 7`; both
  inverse laws are kernel-checked over the 8 points. -/
def cubeSplit : Matching (Fin 2 × Fin 2 × Fin 2) (Fin 1 ⊕ Fin 7) where
  forward := cubeFwd
  backward := cubeBwd
  backward_forward := fun ⟨a, b, c⟩ =>
    (by decide : ∀ a b c : Fin 2, cubeBwd (cubeFwd (a, b, c)) = (a, b, c)) a b c
  forward_backward
    | .inl i => (by decide : ∀ i : Fin 1, cubeFwd (cubeBwd (.inl i)) = .inl i) i
    | .inr w => (by decide : ∀ w : Fin 7, cubeFwd (cubeBwd (.inr w)) = .inr w) w

/-- The seven Fano points as a removal: the cube `grid two (grid two two)` minus its origin. -/
def fanoRemoval : Removal (Collection.grid two (Collection.grid two two)) (Collection.line 0) where
  remainder := .line 6
  split := cubeSplit

/-- `7 = 2³ − 1` as a certificate: the remainder has seven points. -/
theorem fano_remainder_count : fanoRemoval.remainder.count = 7 := rfl

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2); `ZMod 2` is
-- enumerated in `TDLean.NumberTheory.ZModChoiceFree`
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- The cube's points are `Fano.V = (ZMod 2)³` on the nose, and the removed point is the zero
  vector: what remains are exactly the nonzero vectors, the points of PG(2, 2). -/
theorem fanoRemoval_removes_zero (v : Symbols.Fano.V) :
    (fanoRemoval.split.forward v).isLeft = true ↔ v = 0 := by
  revert v; decide

end

end TDLean.Core.Bridge
