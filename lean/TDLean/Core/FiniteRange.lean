import TDLean.Core.FiniteEnum

/-!
# Sums and counts over ranges and intervals, without `Classical.choice`

The interval layer of the core finite-counting library. mathlib's `Finset.range` and
`Finset.Icc` carry `Classical.choice` in their definitions (`List.nodup_range`,
`LocallyFiniteOrder`), so `∑ i ∈ Finset.range n, f i` does too. Here sums and counts are taken
over the lists `List.range n`, `List.range' a k` and their integer analogue directly. Imports no
Mathlib.

* `sumRange n f`, `countRange n p`; `sumIco a b f`, `sumIcc a b f`, `countIcc a b p` over
  `Ico a b = [a, b)` and `Icc a b = [a, b]` in `ℕ`; `sumIccInt a b f` over `[a, b]` in `ℤ`.
* `sumRange_succ`, `sumRange_add` (splitting a range), `sumIco_split`, `sumRange_congr`,
  `sumRange_eq_zero`, `sumRange_le`, `sumRange_nonneg`, `sumRange_eq_single`,
  `sumRange_eq_add_of_two`, `sumRange_split` (one term out), `countRange_eq_sumRange`,
  `sum_fin_eq_sumRange` (a sum over `Fin n` is a range sum).
* `findBelow p n`: the least `i < n` with `p i`, with `findBelow_spec` and `findBelow_isSome`
  (bounded search; used for the Chinese remainder in place of `Nat.chineseRemainder`).
-/

namespace TDLean.Core.Finite

open Enumeration

/-! ## Lists of naturals -/

theorem range_eq_range' : ∀ n : Nat, List.range n = List.range' 0 n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, range_eq_range' n]
    rw [range'_append_singleton 0 n, Nat.zero_add]
where
  range'_append_singleton : ∀ (s n : Nat), List.range' s (n + 1) = List.range' s n ++ [s + n]
    | s, 0 => rfl
    | s, n + 1 => by
      change s :: List.range' (s + 1) (n + 1) = s :: (List.range' (s + 1) n ++ [s + (n + 1)])
      rw [range'_append_singleton (s + 1) n, Nat.add_right_comm, Nat.add_assoc]

theorem range'_append (s : Nat) : ∀ m n : Nat,
    List.range' s m ++ List.range' (s + m) n = List.range' s (m + n)
  | 0, n => by rw [Nat.add_zero, Nat.zero_add]; rfl
  | m + 1, n => by
    change s :: (List.range' (s + 1) m ++ List.range' (s + (m + 1)) n) =
      List.range' s (m + 1 + n)
    rw [show s + (m + 1) = s + 1 + m by omega, range'_append (s + 1) m n,
      show m + 1 + n = (m + n) + 1 by omega]
    rfl

theorem range'_eq_map : ∀ (s n : Nat), List.range' s n = (List.range' 0 n).map (s + ·)
  | _, 0 => rfl
  | s, n + 1 => by
    change s :: List.range' (s + 1) n = (0 :: List.range' 1 n).map (s + ·)
    rw [range'_eq_map (s + 1) n, range'_eq_map 1 n, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    change s + 1 + i = s + (1 + i)
    omega

theorem map_val_finRange : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ, List.map_cons, List.map_map, range_eq_range']
    change 0 :: (List.finRange n).map (Fin.val ∘ Fin.succ) = 0 :: List.range' 1 n
    have : (Fin.val ∘ Fin.succ : Fin n → Nat) = (1 + ·) ∘ Fin.val :=
      funext fun i => Nat.add_comm _ _
    rw [this, ← List.map_map, map_val_finRange n, range_eq_range', ← range'_eq_map]

/-! ## Range sums -/

section Range

variable {M : Type} [Add M] [Zero M]

/-- `f 0 + ⋯ + f (n − 1)`. -/
def sumRange (n : Nat) (f : Nat → M) : M := ((List.range n).map f).sum

/-- `#{i < n : p i}`. -/
def countRange (n : Nat) (p : Nat → Prop) [DecidablePred p] : Nat :=
  ((List.range n).filter fun i => decide (p i)).length

@[simp] theorem sumRange_zero (f : Nat → M) : sumRange 0 f = 0 := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → M} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g :=
  sum_map_congr fun i hi => h i (mem_range_iff'.1 hi)

theorem countRange_congr {n : Nat} {p q : Nat → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, i < n → (p i ↔ q i)) : countRange n p = countRange n q :=
  length_filter_congr fun i hi => decide_eq_decide.2 (h i (mem_range_iff'.1 hi))

variable [SumLaws M]

theorem sumRange_succ (n : Nat) (f : Nat → M) : sumRange (n + 1) f = sumRange n f + f n := by
  unfold sumRange
  rw [List.range_succ, sum_map_append]
  change _ + (f n + 0) = _
  rw [SumLaws.add_zero]

theorem sumRange_eq_zero {n : Nat} {f : Nat → M} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 :=
  sum_map_zero fun i hi => h i (mem_range_iff'.1 hi)

theorem sumRange_add_fun (n : Nat) (f g : Nat → M) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g :=
  sum_map_add f g _

/-- Splitting a range: `Σ_{i < m + n} = Σ_{i < m} + Σ_{i < n} f (m + i)`. -/
theorem sumRange_add (m : Nat) (f : Nat → M) : ∀ n : Nat,
    sumRange (m + n) f = sumRange m f + sumRange n (fun i => f (m + i))
  | 0 => (SumLaws.add_zero _).symm
  | n + 1 => by
    rw [← Nat.add_assoc, sumRange_succ, sumRange_add m f n, sumRange_succ, SumLaws.add_assoc]

theorem sumRange_eq_single {n i : Nat} {f : Nat → M} (hi : i < n)
    (h : ∀ j, j < n → j ≠ i → f j = 0) : sumRange n f = f i :=
  sum_map_eq_single (nodup_range n) (mem_range_iff'.2 hi) fun j hj => h j (mem_range_iff'.1 hj)

theorem sumRange_eq_add_of_two {n p q : Nat} {f : Nat → M} (hp : p < n) (hq : q < n)
    (hpq : p ≠ q) (h : ∀ j, j < n → j ≠ p → j ≠ q → f j = 0) : sumRange n f = f p + f q :=
  sum_map_eq_add_of_two hpq (nodup_range n) (mem_range_iff'.2 hp) (mem_range_iff'.2 hq)
    fun j hj => h j (mem_range_iff'.1 hj)

/-- Taking one term out: `Σ g = g i + Σ_{j ≠ i} g j`. -/
theorem sumRange_split {n i : Nat} (g : Nat → M) (hi : i < n) :
    sumRange n g = g i + sumRange n (fun j => if i = j then 0 else g j) := by
  have hsplit : sumRange n g = sumRange n (fun j => (if i = j then g j else 0) +
      (if i = j then 0 else g j)) := sumRange_congr fun j _ => by
    cases Nat.decEq i j with
    | isTrue e => rw [if_pos e, if_pos e, SumLaws.add_zero]
    | isFalse e => rw [if_neg e, if_neg e, SumLaws.zero_add]
  rw [hsplit, sumRange_add_fun, sumRange_eq_single hi (fun j _ hj => if_neg (Ne.symm hj)),
    if_pos rfl]

end Range

theorem countRange_eq_sumRange (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    countRange n p = sumRange n (fun i => if p i then 1 else 0) := by
  unfold countRange sumRange
  rw [← sum_map_ite_one]
  refine sum_map_congr fun i _ => ?_
  cases Decidable.em (p i) with
  | inl h => rw [if_pos h, if_pos (decide_eq_true h)]
  | inr h => rw [if_neg h, if_neg (by rw [decide_eq_false h]; decide)]

theorem countRange_le (n : Nat) (p : Nat → Prop) [DecidablePred p] : countRange n p ≤ n := by
  have := List.length_filter_le (fun i => decide (p i)) (List.range n)
  rwa [List.length_range] at this

theorem sumRange_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g :=
  sum_map_le_sum_map fun i hi => h i (mem_range_iff'.1 hi)

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f :=
  sum_map_nonneg fun i hi => h i (mem_range_iff'.1 hi)

/-- A sum over `Fin n` is the range sum. -/
theorem sum_fin_eq_sumRange {M : Type} [Add M] [Zero M] (n : Nat) (f : Nat → M) :
    sum (fun i : Fin n => f i.val) = sumRange n f := by
  unfold sum sumRange
  change ((List.finRange n).map (f ∘ Fin.val)).sum = _
  rw [← List.map_map, map_val_finRange]

/-- A count over `Fin n` is the range count. -/
theorem count_fin_eq_countRange (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    count (fun i : Fin n => p i.val) = countRange n p := by
  unfold count countRange
  change ((List.finRange n).filter ((fun i => decide (p i)) ∘ Fin.val)).length = _
  rw [← map_val_finRange, List.filter_map, List.length_map]

/-! ## Intervals in `ℕ` -/

/-- `[a, b)`. -/
def Ico (a b : Nat) : List Nat := List.range' a (b - a)

/-- `[a, b]`. -/
def Icc (a b : Nat) : List Nat := List.range' a (b + 1 - a)

theorem mem_Ico {a b i : Nat} : i ∈ Ico a b ↔ a ≤ i ∧ i < b := by
  unfold Ico; rw [mem_range'_iff']
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

theorem mem_Icc {a b i : Nat} : i ∈ Icc a b ↔ a ≤ i ∧ i ≤ b := by
  unfold Icc; rw [mem_range'_iff']
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

theorem nodup_Ico (a b : Nat) : (Ico a b).Nodup := nodup_range' _ _

theorem nodup_Icc (a b : Nat) : (Icc a b).Nodup := nodup_range' _ _

theorem length_Icc (a b : Nat) : (Icc a b).length = b + 1 - a := List.length_range' ..

section Interval

variable {M : Type} [Add M] [Zero M]

/-- `Σ_{a ≤ i < b} f i`. -/
def sumIco (a b : Nat) (f : Nat → M) : M := ((Ico a b).map f).sum

/-- `Σ_{a ≤ i ≤ b} f i`. -/
def sumIcc (a b : Nat) (f : Nat → M) : M := ((Icc a b).map f).sum

/-- `#{a ≤ i ≤ b : p i}`. -/
def countIcc (a b : Nat) (p : Nat → Prop) [DecidablePred p] : Nat :=
  ((Icc a b).filter fun i => decide (p i)).length

theorem sumIco_eq_sumRange (a b : Nat) (f : Nat → M) :
    sumIco a b f = sumRange (b - a) (fun i => f (a + i)) := by
  unfold sumIco Ico sumRange
  rw [range'_eq_map, range_eq_range', List.map_map]
  rfl

theorem sumIcc_eq_sumIco (a b : Nat) (f : Nat → M) : sumIcc a b f = sumIco a (b + 1) f := rfl

theorem sumIco_congr {a b : Nat} {f g : Nat → M} (h : ∀ i, a ≤ i → i < b → f i = g i) :
    sumIco a b f = sumIco a b g :=
  sum_map_congr fun i hi => h i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2

theorem sumIco_split [SumLaws M] {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (f : Nat → M) :
    sumIco a c f = sumIco a b f + sumIco b c f := by
  unfold sumIco Ico
  rw [← sum_map_append, show c - a = (b - a) + (c - b) by omega, ← range'_append,
    show a + (b - a) = b by omega]

end Interval

theorem countIcc_congr {a b : Nat} {p q : Nat → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, a ≤ i → i ≤ b → (p i ↔ q i)) : countIcc a b p = countIcc a b q :=
  length_filter_congr fun i hi => decide_eq_decide.2 (h i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2)

/-! ## Intervals in `ℤ` -/

/-- `[a, b]` in `ℤ`, increasing. -/
def IccInt (a b : Int) : List Int := (List.range (b + 1 - a).toNat).map fun i : Nat => a + (i : Int)

private theorem mem_IccInt_aux1 (a : Int) (i : Nat) : a ≤ a + (i : Int) := by omega

private theorem mem_IccInt_aux2 (a b : Int) (i : Nat) (h : i < (b + 1 - a).toNat) :
    a + (i : Int) ≤ b := by omega

theorem mem_IccInt {a b x : Int} : x ∈ IccInt a b ↔ a ≤ x ∧ x ≤ b := by
  unfold IccInt
  rw [mem_map_iff']
  constructor
  · intro ⟨i, hi, e⟩
    have := mem_range_iff'.1 hi
    subst e
    exact ⟨mem_IccInt_aux1 a i, mem_IccInt_aux2 a b i this⟩
  · intro ⟨h1, h2⟩
    exact ⟨(x - a).toNat, mem_range_iff'.2 (by omega), by omega⟩

theorem nodup_IccInt (a b : Int) : (IccInt a b).Nodup :=
  nodup_map (fun i _ j _ e => by omega) (nodup_range _)

/-- `Σ_{a ≤ x ≤ b} f x` over `ℤ`. -/
def sumIccInt {M : Type} [Add M] [Zero M] (a b : Int) (f : Int → M) : M :=
  ((IccInt a b).map f).sum

theorem sumIccInt_eq_sumRange {M : Type} [Add M] [Zero M] (a b : Int) (f : Int → M) :
    sumIccInt a b f = sumRange (b + 1 - a).toNat (fun i => f (a + i)) := by
  unfold sumIccInt IccInt sumRange
  rw [List.map_map]
  rfl

/-! ## Bounded search -/

/-- The least `i < n` with `p i = true`, if any. -/
def findBelow (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => match findBelow p n with
    | some i => some i
    | none => if p n then some n else none

theorem findBelow_spec (p : Nat → Bool) :
    ∀ {n i : Nat}, findBelow p n = some i → i < n ∧ p i = true
  | 0, _, h => by unfold findBelow at h; cases h
  | n + 1, i, h => by
    unfold findBelow at h
    split at h
    · rename_i j hj
      have := findBelow_spec p hj
      cases Option.some.inj h
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
    · split at h
      · rename_i hp
        cases Option.some.inj h
        exact ⟨Nat.lt_succ_self n, hp⟩
      · cases h

theorem findBelow_isSome (p : Nat → Bool) :
    ∀ {n i : Nat}, i < n → p i = true → ∃ j, findBelow p n = some j
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hp => by
    unfold findBelow
    split
    · rename_i j _
      exact ⟨j, rfl⟩
    · rename_i hn
      cases Nat.lt_or_ge i n with
      | inl h =>
        obtain ⟨j, hj⟩ := findBelow_isSome p h hp
        exact absurd hj (by rw [hn]; intro h; cases h)
      | inr h =>
        have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) h
        subst e
        exact ⟨i, by rw [if_pos hp]⟩

end TDLean.Core.Finite
