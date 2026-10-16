/-
  TDLean.Core.Factorisation -- unique factorisation for positive collections, in grid form.

  The last arithmetic item of `ArithmeticCore`'s LIMITS ("primes, and unique factorization are
  not proved here"). Primes are the structural ones of `Bridge` (`IsPrimeCollection`: at least
  two points and no matching onto a grid of two collections with at least two points each), and
  a factorisation (`FactorGrid A`) is a matching onto a grid of them:

      gridList [P₁, …, Pₖ] = P₁ × (P₂ × ⋯ × (Pₖ × •)),    • = `line 0`, one point,

  so the one-point collection is the empty product.

  * `factorise A`: every collection has a factorisation, computably (the factors are lines of the
    sizes in `Nat.primeFactorsList`, the matching is `Division.matchOfCount`).
  * `FactorGrid.counts_perm`: the factor sizes of ANY factorisation are the prime factors of
    `A.count`, up to order (mathlib's `Nat.primeFactorsList_unique`).
  * `FactorGrid.unique`: **in grid form**, any two factorisations of `A` have the same factors
    up to reordering and matching: after a permutation, corresponding factors are matchable.

  `twelveFactor` is an L0 instance: `line 11 ≅ 2 × 2 × 3` with both inverse laws decided in the
  kernel by mixed-radix arithmetic, no axioms. The surrounding theorems are tier L1.
-/
import TDLean.Core.Division
import Mathlib.Data.Nat.Factors

namespace TDLean.Core.Factorisation

open TDLean.Core.ArithmeticCore TDLean.Core.Bridge TDLean.Core.Division

/-! ## Grids of lists -/

/-- `gridList [P₁, …, Pₖ] = P₁ × (⋯ × (Pₖ × •))`; the empty list is the one-point collection. -/
def gridList : List Collection → Collection
  | [] => .line 0
  | P :: ps => .grid P (gridList ps)

theorem count_gridList : ∀ l : List Collection, (gridList l).count = (l.map Collection.count).prod
  | [] => rfl
  | P :: ps => by
    rw [List.map_cons, List.prod_cons, ← count_gridList ps]; rfl

/-! ## Prime collections and factorisations -/

/-- A prime collection: at least two points and no nontrivial grid shape. -/
def IsPrimeCollection (P : Collection) : Prop := 2 ≤ P.count ∧ ¬ HasGridShape P

theorem isPrimeCollection_iff (P : Collection) : IsPrimeCollection P ↔ P.count.Prime :=
  (prime_iff_no_grid P).symm

/-- A factorisation of `A`: prime collections and a matching of `A` onto their grid. -/
structure FactorGrid (A : Collection) where
  factors : List Collection
  prime : ∀ P ∈ factors, IsPrimeCollection P
  matching : Matching A.Point (gridList factors).Point

/-- **Existence**, computably: every collection factors into prime lines. -/
def factorise (A : Collection) : FactorGrid A where
  factors := A.count.primeFactorsList.map (fun p => .line (p - 1))
  prime := by
    intro P hP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hP
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    rw [isPrimeCollection_iff]
    change (p - 1 + 1).Prime
    rwa [Nat.sub_add_cancel hpp.one_le]
  matching := matchOfCount (by
    rw [count_gridList, List.map_map]
    have : A.count.primeFactorsList.map (Collection.count ∘ fun p => Collection.line (p - 1)) =
        A.count.primeFactorsList := by
      conv_rhs => rw [← List.map_id A.count.primeFactorsList]
      refine List.map_congr_left fun p hp => ?_
      change p - 1 + 1 = p
      exact Nat.sub_add_cancel (Nat.prime_of_mem_primeFactorsList hp).one_le
    rw [this, Nat.prod_primeFactorsList (count_pos A).ne'])

/-! ## Uniqueness -/

/-- The factor sizes of any factorisation are the prime factors of `A.count`, up to order. -/
theorem FactorGrid.counts_perm {A : Collection} (F : FactorGrid A) :
    (F.factors.map Collection.count).Perm A.count.primeFactorsList :=
  Nat.primeFactorsList_unique (by rw [← count_gridList, ← count_eq_of_matching F.matching])
    (fun p hp => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hp
      exact (isPrimeCollection_iff P).1 (F.prime P hP))

/-- Uniqueness of the factor sizes. -/
theorem FactorGrid.counts_unique {A : Collection} (F G : FactorGrid A) :
    (F.factors.map Collection.count).Perm (G.factors.map Collection.count) :=
  F.counts_perm.trans G.counts_perm.symm

/-- If `k` is the size of some element of `l`, pull one such element to the front. Only `Nat`
  equality is decided: no `DecidableEq` on `α` and no `List.erase`. -/
theorem extract {α : Type} (f : α → ℕ) (k : ℕ) :
    ∀ l : List α, k ∈ l.map f → ∃ b l', f b = k ∧ l.Perm (b :: l')
  | [], h => absurd h (List.not_mem_nil)
  | x :: xs, h =>
    if hx : f x = k then ⟨x, xs, hx, List.Perm.refl _⟩ else by
      have h' : k ∈ xs.map f := by
        rw [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (fun e => hx e.symm)
      obtain ⟨b, l', hb, hp⟩ := extract f k xs h'
      exact ⟨b, x :: l', hb, (hp.cons x).trans (List.Perm.swap b x l')⟩

/-- If two lists have permuted images under `f`, the second can be reordered to agree with the
  first pointwise under `f`. Choice-free: `extract` decides only `ℕ` equality (no `classical`,
  no `List.erase`, which need `DecidableEq α` and bring `Classical.choice`). -/
theorem exists_perm_forall₂_of_map {α : Type} (f : α → ℕ) :
    ∀ (l₁ l₂ : List α), (l₁.map f).Perm (l₂.map f) →
      ∃ l, l.Perm l₂ ∧ List.Forall₂ (fun a b => f a = f b) l₁ l
  | [], l₂, h => ⟨[], by rw [List.map_eq_nil_iff.1 (List.perm_nil.1 h.symm)], .nil⟩
  | a :: t, l₂, h => by
    obtain ⟨b, l', hb, hp⟩ := extract f (f a) l₂ (h.subset (List.mem_cons_self ..))
    have h' : (f a :: t.map f).Perm (f a :: l'.map f) := by
      have := h.trans (hp.map f)
      rw [List.map_cons, List.map_cons, hb] at this
      exact this
    obtain ⟨l, hl, hF⟩ := exists_perm_forall₂_of_map f t l' ((List.perm_cons _).1 h')
    exact ⟨b :: l, (hl.cons b).trans hp.symm, .cons hb.symm hF⟩

/-- **Unique factorisation, in grid form**: any two factorisations of `A` agree up to reordering
  the factors and matching corresponding ones. -/
theorem FactorGrid.unique {A : Collection} (F G : FactorGrid A) :
    ∃ l, l.Perm G.factors ∧
      List.Forall₂ (fun P Q => Nonempty (Matching P.Point Q.Point)) F.factors l := by
  obtain ⟨l, hl, hF⟩ := exists_perm_forall₂_of_map Collection.count _ _ (F.counts_unique G)
  exact ⟨l, hl, hF.imp fun P Q h => (matching_nonempty_iff P Q).2 h⟩

/-! ## An axiom-free instance: `12 = 2 · 2 · 3` -/

/- As in `Bridge`, kernel `decide` with Lean core's instance keeps the finite checks at L0. -/
attribute [local instance high] Nat.decidableForallFin

theorem twelve_bounds : ∀ n : Fin 12, n.val / 6 < 2 ∧ n.val / 3 % 2 < 2 ∧ n.val % 3 < 3 := by
  decide

theorem twelve_back_bound : ∀ a b : Fin 2, ∀ c : Fin 3, 6 * a.val + 3 * b.val + c.val < 12 := by
  decide

/-- Mixed radix `(2, 2, 3)`: `n ↦ (n / 6, (n / 3) % 2, n % 3)`. -/
def twelveFwd (n : Fin 12) : Fin 2 × Fin 2 × Fin 3 × Fin 1 :=
  (⟨n.val / 6, (twelve_bounds n).1⟩, ⟨n.val / 3 % 2, (twelve_bounds n).2.1⟩,
   ⟨n.val % 3, (twelve_bounds n).2.2⟩, ⟨0, Nat.zero_lt_one⟩)

def twelveBwd (x : Fin 2 × Fin 2 × Fin 3 × Fin 1) : Fin 12 :=
  ⟨6 * x.1.val + 3 * x.2.1.val + x.2.2.1.val, twelve_back_bound x.1 x.2.1 x.2.2.1⟩

/-- `line 11 ≅ two × (two × (three × •))`, axiom-free. -/
def twelveFactor : Matching (Collection.line 11).Point (gridList [two, two, three]).Point :=
  (⟨twelveFwd, twelveBwd, (by decide : ∀ n : Fin 12, twelveBwd (twelveFwd n) = n),
    fun ⟨a, b, c, d⟩ => (by decide : ∀ a b : Fin 2, ∀ c : Fin 3, ∀ d : Fin 1,
      twelveFwd (twelveBwd (a, b, c, d)) = (a, b, c, d)) a b c d⟩ :
    Matching (Fin 12) (Fin 2 × Fin 2 × Fin 3 × Fin 1))

/-- The factorisation `12 = 2 · 2 · 3`, with the hand-built matching. -/
def twelveFactorisation : FactorGrid (.line 11) where
  factors := [two, two, three]
  prime := by
    intro P hP
    rw [isPrimeCollection_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> decide
  matching := twelveFactor

/-- The computed factorisation of twelve agrees with the hand-built one, factor by factor up to
  order and matching -- as `FactorGrid.unique` says it must. -/
theorem twelve_unique :
    ∃ l, l.Perm (factorise (.line 11)).factors ∧
      List.Forall₂ (fun P Q => Nonempty (Matching P.Point Q.Point)) [two, two, three] l :=
  twelveFactorisation.unique _

end TDLean.Core.Factorisation
