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
  refine ⟨hP.1, fun d ⟨e, he⟩ => ?_⟩
  have hpos := count_pos P
  rcases d with _ | _ | d
  · rw [Nat.zero_mul] at he; omega
  · exact Or.inl rfl
  · rcases e with _ | _ | e
    · rw [Nat.mul_zero] at he; omega
    · rw [Nat.mul_one] at he; exact Or.inr he.symm
    · exfalso
      refine hP.2 ⟨.line (d + 1), .line (e + 1), by simp only [Collection.count]; omega,
        by simp only [Collection.count]; omega, (matching_nonempty_iff _ _).2 ?_⟩
      simp only [Collection.count]; rw [he]

/-- `P` divides `A` exactly: `A` matches a grid `Q × P`. -/
def Divides (P A : Collection) : Prop :=
  ∃ Q : Collection, Nonempty (Matching A.Point (Collection.grid Q P).Point)

/-- Exact division of collections is divisibility of their counts. -/
theorem divides_iff (P A : Collection) : Divides P A ↔ P.count ∣ A.count := by
  constructor
  · rintro ⟨Q, ⟨m⟩⟩
    exact ⟨Q.count, by rw [count_eq_of_matching m, Nat.mul_comm]; rfl⟩
  · rintro ⟨k, hk⟩
    have hA := count_pos A
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · rw [Nat.mul_zero] at hk; omega
      · omega
    refine ⟨.line (k - 1), (matching_nonempty_iff _ _).2 ?_⟩
    simp only [Collection.count]; rw [hk, Nat.sub_add_cancel hk1, Nat.mul_comm]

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
