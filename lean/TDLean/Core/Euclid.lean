/-
  TDLean.Core.Euclid -- Euclid's lemma for collections, and unique factorisation re-proved
  without mathlib's prime theory.

  `Factorisation.FactorGrid.unique` rests on mathlib's `Nat.primeFactorsList_unique`, i.e. on
  mathlib's Euclid. This module replaces that step by `EuclidCore` (no mathlib; Euclid's lemma
  from division with remainder), so the uniqueness below uses, from mathlib, only cardinality
  invariance (`Bridge.count_eq_of_matching`, through `Fintype.card`) -- no `Nat.Prime`, no
  `primeFactorsList`, no `Nat.Prime.dvd_mul`.

  * `isPrimeNat_of_isPrimeCollection`: a structurally prime collection (≥ 2 points, no
    nontrivial grid shape) has a size with no proper divisor -- a divisor `d · e` with
    `d, e ≥ 2` would BE a grid shape.
  * `Divides P A`: `A ≅ Q × P` for some `Q` (exact division, as in `DivisionCore.exact`);
    `divides_iff`: it is divisibility of the counts.
  * `collection_euclid`: **a prime collection dividing a grid `A × B` divides `A` or `B`.**
  * `FactorGrid.counts_unique_core`, `FactorGrid.unique_core`: unique factorisation in grid
    form, from `EuclidCore.unique_factorisation`.
-/
import TDLean.Core.EuclidCore
import TDLean.Core.Factorisation

namespace TDLean.Core.Euclid

open TDLean.Core.ArithmeticCore TDLean.Core.Bridge TDLean.Core.Factorisation
  TDLean.Core.EuclidCore

/-- Structural primality gives "no proper divisor", using only cardinality invariance. -/
theorem isPrimeNat_of_isPrimeCollection {P : Collection} (hP : IsPrimeCollection P) :
    IsPrimeNat P.count := by
  refine ⟨hP.1, fun d hd => ?_⟩
  match d, hd with
  | 0, ⟨e, he⟩ => have := CountingCore.count_pos P; rw [Nat.zero_mul] at he; omega
  | 1, _ => exact Or.inl rfl
  | d + 2, ⟨0, he⟩ => have := CountingCore.count_pos P; rw [Nat.mul_zero] at he; omega
  | d + 2, ⟨1, he⟩ => rw [Nat.mul_one] at he; exact Or.inr he.symm
  | d + 2, ⟨e + 2, he⟩ =>
    exact absurd ⟨.line (d + 1), .line (e + 1), Nat.le_add_left 2 d, Nat.le_add_left 2 e,
      ⟨CountingCore.matchOfCount (B := .grid (.line (d + 1)) (.line (e + 1))) he⟩⟩ hP.2

/-- `P` divides `A` exactly: `A` matches a grid `Q × P`. -/
def Divides (P A : Collection) : Prop :=
  ∃ Q : Collection, Nonempty (Matching A.Point (Collection.grid Q P).Point)

/-- Exact division of collections is divisibility of their counts. -/
theorem divides_iff (P A : Collection) : Divides P A ↔ P.count ∣ A.count := by
  constructor
  · intro ⟨Q, ⟨m⟩⟩
    exact ⟨Q.count, by rw [CountingCore.count_eq_of_matching m, Nat.mul_comm]; rfl⟩
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, hk => exfalso; have := CountingCore.count_pos A; rw [Nat.mul_zero] at hk; omega
    | k + 1, hk =>
      exact ⟨.line k, ⟨CountingCore.matchOfCount (B := .grid (.line k) P)
        (by rw [hk, Nat.mul_comm]; rfl)⟩⟩

/-- **Euclid's lemma for collections**: a prime collection dividing a grid divides a side. -/
theorem collection_euclid {P A B : Collection} (hP : IsPrimeCollection P)
    (h : Divides P (.grid A B)) : Divides P A ∨ Divides P B := by
  rw [divides_iff, divides_iff]
  rw [divides_iff] at h
  exact euclid (isPrimeNat_of_isPrimeCollection hP) B.count A.count h

/-! ## Unique factorisation, via `EuclidCore` -/

theorem count_gridList_prodNat :
    ∀ l : List Collection, (gridList l).count = prodNat (l.map Collection.count)
  | [] => rfl
  | P :: ps => by
    change P.count * (gridList ps).count = P.count * prodNat (ps.map Collection.count)
    rw [count_gridList_prodNat ps]

end TDLean.Core.Euclid

namespace TDLean.Core.Factorisation.FactorGrid

open TDLean.Core.ArithmeticCore TDLean.Core.Bridge TDLean.Core.EuclidCore TDLean.Core.Euclid

theorem primes_core {A : Collection} (F : FactorGrid A) :
    ∀ p ∈ F.factors.map Collection.count, IsPrimeNat p := fun p hp => by
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hp
  exact isPrimeNat_of_isPrimeCollection (F.prime P hP)

/-- Uniqueness of the factor sizes, from `EuclidCore.unique_factorisation`. -/
theorem counts_unique_core {A : Collection} (F G : FactorGrid A) :
    (F.factors.map Collection.count).Perm (G.factors.map Collection.count) :=
  unique_factorisation _ _ F.primes_core G.primes_core (by
    rw [← count_gridList_prodNat, ← count_gridList_prodNat, ← count_eq_of_matching F.matching,
      ← count_eq_of_matching G.matching])

/-- **Unique factorisation in grid form**, with Euclid's lemma proved in the core. -/
theorem unique_core {A : Collection} (F G : FactorGrid A) :
    ∃ l, l.Perm G.factors ∧
      List.Forall₂ (fun P Q => Nonempty (Matching P.Point Q.Point)) F.factors l := by
  obtain ⟨l, hl, hF⟩ := exists_perm_forall₂_of_map Collection.count _ _ (F.counts_unique_core G)
  exact ⟨l, hl, hF.imp fun P Q h => (matching_nonempty_iff P Q).2 h⟩

end TDLean.Core.Factorisation.FactorGrid
