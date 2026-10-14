/-
  TDLean.Spectral.ChainTower

  ORACLE: spectral-theory/ChainTower.v

  WHAT IS PROVED. All eight Rocq results. `Chain n = {k // k ≤ n}` with the order of `ℕ`
  (`leC`) is a preorder (`leC_refl`, `leC_trans`) whose values lie in `{0, …, n}`
  (`chain_finite`); the truncation `trunc : Chain (n+1) → Chain n, k ↦ min k n` and the
  inclusion `incl : Chain n → Chain (n+1)` are monotone (`trunc_mono`, `incl_mono`), hence
  pull Alexandrov opens (`Op leC`, up-sets) back to opens (`trunc_continuous`,
  `incl_continuous`); `chain_tower` is the conjunction.

  MATHLIB IDENTIFICATIONS. `leC` is the subtype order `≤` on `{k // k ≤ n}` (definitional,
  `leC_iff`); `Chain n ≃o Fin (n+1)` (`chainOrderIso`), so `Nat.card (Chain n) = n + 1`
  (`card_chain`), which is the honest form of "each level is finite". `Op leC` is
  `IsUpperSet`, and is `IsOpen` in mathlib's upper-set topology `WithUpperSet`
  (`PosetTopology.Op_iff_isOpen`); with it, `trunc` and `incl` are continuous maps
  in the sense of mathlib (`trunc_continuous_upperSet`, `incl_continuous_upperSet`, via
  `Topology.IsUpperSet.monotone_iff_continuous`). `trunc ∘ incl = id` (`trunc_incl`).

  FINDINGS. All true; `chain_finite` says only that the underlying value is in the list
  `[0, n]`, which is the membership condition itself (it does not count the space).
  `chain_tower` is literally the conjunction of the seven lemmas. The header's remarks
  (inverse limit `ω+1`, `Chain n ≅ Div(p^n)`) are not proved in this file. Axioms: none
  beyond the standard three (most results use none).
-/
import TDLean.Spectral.PosetTopology
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

namespace TDLean.Spectral.ChainTower

open TDLean.Spectral.PosetTopology

/-- ORACLE: spectral-theory/ChainTower.v : Chain. The chain `{0, …, n}`. -/
abbrev Chain (n : ℕ) : Type := {k : ℕ // k ≤ n}

/-- ORACLE: spectral-theory/ChainTower.v : val. -/
def val {n : ℕ} (x : Chain n) : ℕ := x.1

/-- ORACLE: spectral-theory/ChainTower.v : leC. -/
def leC {n : ℕ} (x y : Chain n) : Prop := val x ≤ val y

/-- `leC` is the subtype order. -/
theorem leC_iff {n : ℕ} (x y : Chain n) : leC x y ↔ x ≤ y := Iff.rfl

/-- ORACLE: spectral-theory/ChainTower.v : leC_refl. -/
theorem leC_refl (n : ℕ) (x : Chain n) : leC x x := Nat.le_refl _

/-- ORACLE: spectral-theory/ChainTower.v : leC_trans. -/
theorem leC_trans (n : ℕ) (x y z : Chain n) (h1 : leC x y) (h2 : leC y z) : leC x z :=
  Nat.le_trans h1 h2

/-- ORACLE: spectral-theory/ChainTower.v : chain_finite. -/
theorem chain_finite (n : ℕ) (x : Chain n) : val x ∈ List.range' 0 (n + 1) := by
  rw [List.mem_range'_1]; exact ⟨Nat.zero_le _, by simp [val]; omega⟩

/-- `Chain n ≃o Fin (n+1)`. -/
def chainOrderIso (n : ℕ) : Chain n ≃o Fin (n + 1) where
  toFun x := ⟨x.1, by omega⟩
  invFun i := ⟨i.1, by omega⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Each level has exactly `n + 1` points. -/
theorem card_chain (n : ℕ) : Nat.card (Chain n) = n + 1 := by
  rw [Nat.card_congr (chainOrderIso n).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- ORACLE: spectral-theory/ChainTower.v : trunc. `k ↦ min k n`. -/
def trunc {n : ℕ} (x : Chain (n + 1)) : Chain n := ⟨min (val x) n, min_le_right _ _⟩

/-- ORACLE: spectral-theory/ChainTower.v : trunc_mono. -/
theorem trunc_mono (n : ℕ) (x y : Chain (n + 1)) (h : leC x y) : leC (trunc x) (trunc y) :=
  min_le_min_right n h

/-- ORACLE: spectral-theory/ChainTower.v : preimt. -/
def preimt {n : ℕ} (V : Chain n → Prop) : Chain (n + 1) → Prop := fun x => V (trunc x)

/-- ORACLE: spectral-theory/ChainTower.v : trunc_continuous. -/
theorem trunc_continuous (n : ℕ) (V : Chain n → Prop) (hV : Op leC V) :
    Op leC (preimt V) :=
  fun x y hx hxy => hV _ _ hx (trunc_mono n x y hxy)

/-- ORACLE: spectral-theory/ChainTower.v : incl. -/
def incl {n : ℕ} (x : Chain n) : Chain (n + 1) := ⟨val x, Nat.le_succ_of_le x.2⟩

/-- ORACLE: spectral-theory/ChainTower.v : incl_mono. -/
theorem incl_mono (n : ℕ) (x y : Chain n) (h : leC x y) : leC (incl x) (incl y) := h

/-- ORACLE: spectral-theory/ChainTower.v : preimi. -/
def preimi {n : ℕ} (V : Chain (n + 1) → Prop) : Chain n → Prop := fun x => V (incl x)

/-- ORACLE: spectral-theory/ChainTower.v : incl_continuous. -/
theorem incl_continuous (n : ℕ) (V : Chain (n + 1) → Prop) (hV : Op leC V) :
    Op leC (preimi V) :=
  fun x y hx hxy => hV _ _ hx (incl_mono n x y hxy)

/-- `trunc` is a retraction of `incl`. -/
theorem trunc_incl {n : ℕ} (x : Chain n) : trunc (incl x) = x :=
  Subtype.ext (min_eq_left x.2)

/-- ORACLE: spectral-theory/ChainTower.v : chain_tower. -/
theorem chain_tower :
    (∀ n (x : Chain n), leC x x)
    ∧ (∀ n (x y z : Chain n), leC x y → leC y z → leC x z)
    ∧ (∀ n (x : Chain n), val x ∈ List.range' 0 (n + 1))
    ∧ (∀ n (x y : Chain (n + 1)), leC x y → leC (trunc x) (trunc y))
    ∧ (∀ n (V : Chain n → Prop), Op leC V → Op leC (preimt V))
    ∧ (∀ n (x y : Chain n), leC x y → leC (incl x) (incl y))
    ∧ (∀ n (V : Chain (n + 1) → Prop), Op leC V → Op leC (preimi V)) :=
  ⟨leC_refl, leC_trans, chain_finite, trunc_mono, trunc_continuous, incl_mono,
    incl_continuous⟩

/-! ## mathlib: continuity in the upper-set (Alexandrov) topology -/

open Topology in
/-- `trunc` is continuous for mathlib's upper-set topologies. -/
theorem trunc_continuous_upperSet (n : ℕ) :
    Continuous (fun x : WithUpperSet (Chain (n + 1)) =>
      WithUpperSet.toUpperSet (trunc (WithUpperSet.ofUpperSet x))) :=
  (Topology.IsUpperSet.monotone_iff_continuous).1 fun _ _ h => trunc_mono n _ _ h

open Topology in
/-- `incl` is continuous for mathlib's upper-set topologies. -/
theorem incl_continuous_upperSet (n : ℕ) :
    Continuous (fun x : WithUpperSet (Chain n) =>
      WithUpperSet.toUpperSet (incl (WithUpperSet.ofUpperSet x))) :=
  (Topology.IsUpperSet.monotone_iff_continuous).1 fun _ _ h => incl_mono n _ _ h

end TDLean.Spectral.ChainTower
