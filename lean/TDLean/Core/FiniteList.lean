/-!
# Counting on lists, without `Classical.choice`

The list layer of the core finite-counting library (`TDLean.Core.FiniteEnum`,
`TDLean.Core.FiniteRange`). Imports nothing; every result is within `[propext, Quot.sound]`.

Several core `List` lemmas use `Classical.choice` (`List.nodup_range`, `List.pairwise_lt_range`,
`List.length_erase_of_mem`, `List.mem_erase_of_ne`), so the facts needed here are re-proved by
induction:

* duplicate-freeness: `nodup_map`, `nodup_append`, `nodup_flatMap`, `nodup_range`,
  `nodup_finRange`, `nodup_range'`;
* lengths: `length_le_length_of_injOn` (an injection between duplicate-free lists),
  `length_eq_length_of_mem_iff`, `length_flatMap_const`;
* filters: `length_filter_add_length_filter_not`, `length_filter_or_add_length_filter_and`
  (inclusion–exclusion), `length_filter_le_length_filter`, `length_filter_pos_iff`;
* sums (`List.sum` of a map) over a type with `SumLaws`: `sum_map_append`,
  `sum_map_flatMap`, `sum_map_add`, `sum_map_eq_single`, `sum_map_eq_add_of_two`, and over `ℤ`
  the order lemmas `sum_map_le_sum_map`, `sum_map_nonneg`.
-/

namespace TDLean.Core.Finite

/-! ## Laws of a sum -/

/-- The laws of a commutative additive monoid, as a `Prop` mixin over core's `Add` and `Zero`
  (so that statements use the ordinary `+` and `0` of the type). -/
class SumLaws (M : Type) [Add M] [Zero M] : Prop where
  add_assoc : ∀ a b c : M, a + b + c = a + (b + c)
  add_comm : ∀ a b : M, a + b = b + a
  zero_add : ∀ a : M, 0 + a = a

instance : SumLaws Nat := ⟨Nat.add_assoc, Nat.add_comm, Nat.zero_add⟩
instance : SumLaws Int := ⟨Int.add_assoc, Int.add_comm, Int.zero_add⟩

theorem SumLaws.add_zero {M : Type} [Add M] [Zero M] [SumLaws M] (a : M) : a + 0 = a := by
  rw [SumLaws.add_comm, SumLaws.zero_add]

theorem SumLaws.add_left_comm {M : Type} [Add M] [Zero M] [SumLaws M] (a b c : M) :
    a + (b + c) = b + (a + c) := by
  rw [← SumLaws.add_assoc, SumLaws.add_comm a b, SumLaws.add_assoc]

theorem SumLaws.add_add_add_comm {M : Type} [Add M] [Zero M] [SumLaws M] (a b c d : M) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [SumLaws.add_assoc, SumLaws.add_left_comm b c d, ← SumLaws.add_assoc]

/-! ## Membership -/

theorem mem_cons_iff' {α : Type} {a b : α} {l : List α} : b ∈ a :: l ↔ b = a ∨ b ∈ l :=
  ⟨fun h => by cases h with
    | head => exact Or.inl rfl
    | tail _ h => exact Or.inr h,
   fun h => h.elim (fun e => e ▸ List.Mem.head _) (fun h => List.Mem.tail _ h)⟩

theorem mem_of_mem_cons_of_ne {α : Type} {a b : α} {l : List α} (h : b ∈ a :: l) (hne : b ≠ a) :
    b ∈ l :=
  (mem_cons_iff'.1 h).resolve_left hne

theorem not_mem_nil' {α : Type} (a : α) : ¬ a ∈ ([] : List α) := fun h => nomatch h

theorem mem_append_iff' {α : Type} {a : α} : ∀ {l₁ l₂ : List α}, a ∈ l₁ ++ l₂ ↔ a ∈ l₁ ∨ a ∈ l₂
  | [], _ => ⟨fun h => Or.inr h, fun h => h.elim (fun h => absurd h (not_mem_nil' a)) id⟩
  | b :: l₁, l₂ => by
    change a ∈ b :: (l₁ ++ l₂) ↔ _
    rw [mem_cons_iff', mem_cons_iff', mem_append_iff']
    exact ⟨fun h => h.elim (fun e => Or.inl (Or.inl e))
        (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr),
      fun h => h.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
        (fun h => Or.inr (Or.inr h))⟩

theorem mem_map_iff' {α β : Type} {f : α → β} {b : β} :
    ∀ {l : List α}, b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b
  | [] => ⟨fun h => absurd h (not_mem_nil' b), fun ⟨_, h, _⟩ => absurd h (not_mem_nil' _)⟩
  | a :: l => by
    change b ∈ f a :: l.map f ↔ _
    rw [mem_cons_iff', mem_map_iff']
    exact ⟨fun h => h.elim (fun e => ⟨a, List.Mem.head _, e.symm⟩)
        (fun ⟨c, hc, e⟩ => ⟨c, List.Mem.tail _ hc, e⟩),
      fun ⟨c, hc, e⟩ => (mem_cons_iff'.1 hc).elim (fun h => Or.inl (h ▸ e.symm))
        (fun h => Or.inr ⟨c, h, e⟩)⟩

theorem mem_flatMap_iff' {α β : Type} {g : α → List β} {b : β} :
    ∀ {l : List α}, b ∈ l.flatMap g ↔ ∃ a, a ∈ l ∧ b ∈ g a
  | [] => ⟨fun h => absurd h (not_mem_nil' b), fun ⟨_, h, _⟩ => absurd h (not_mem_nil' _)⟩
  | a :: l => by
    rw [List.flatMap_cons, mem_append_iff', mem_flatMap_iff']
    exact ⟨fun h => h.elim (fun h => ⟨a, List.Mem.head _, h⟩)
        (fun ⟨c, hc, h⟩ => ⟨c, List.Mem.tail _ hc, h⟩),
      fun ⟨c, hc, h⟩ => (mem_cons_iff'.1 hc).elim (fun e => Or.inl (e ▸ h))
        (fun hc => Or.inr ⟨c, hc, h⟩)⟩

theorem mem_filter_iff' {α : Type} {p : α → Bool} {a : α} :
    ∀ {l : List α}, a ∈ l.filter p ↔ a ∈ l ∧ p a = true
  | [] => ⟨fun h => absurd h (not_mem_nil' a), fun h => absurd h.1 (not_mem_nil' a)⟩
  | b :: l => by
    cases hb : p b with
    | true =>
      rw [List.filter_cons_of_pos hb, mem_cons_iff', mem_cons_iff', mem_filter_iff']
      exact ⟨fun h => h.elim (fun e => ⟨Or.inl e, e ▸ hb⟩) (fun h => ⟨Or.inr h.1, h.2⟩),
        fun ⟨h, hp⟩ => h.elim Or.inl (fun h => Or.inr ⟨h, hp⟩)⟩
    | false =>
      rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.false_ne_true), mem_cons_iff',
        mem_filter_iff']
      exact ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun ⟨h, hp⟩ => h.elim
        (fun e => absurd (e ▸ hp : p b = true) (by rw [hb]; exact Bool.false_ne_true))
        (fun h => ⟨h, hp⟩)⟩

theorem mem_range_iff' {n i : Nat} : i ∈ List.range n ↔ i < n := by
  induction n with
  | zero => exact ⟨fun h => absurd h (not_mem_nil' i), fun h => absurd h (Nat.not_lt_zero i)⟩
  | succ n ih =>
    rw [List.range_succ, mem_append_iff', ih, mem_cons_iff']
    exact ⟨fun h => h.elim (fun h => Nat.lt_succ_of_lt h)
        (fun h => h.elim (fun e => e ▸ Nat.lt_succ_self n) (fun h => absurd h (not_mem_nil' i))),
      fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inl
        (fun e => Or.inr (Or.inl e))⟩

theorem mem_range'_iff' {i : Nat} : ∀ {a n : Nat}, i ∈ List.range' a n ↔ a ≤ i ∧ i < a + n
  | a, 0 => ⟨fun h => absurd h (not_mem_nil' i), fun ⟨h1, h2⟩ => absurd h2 (by omega)⟩
  | a, n + 1 => by
    change i ∈ a :: List.range' (a + 1) n ↔ _
    rw [mem_cons_iff', mem_range'_iff']
    constructor
    · intro h
      cases h with
      | inl e => subst e; exact ⟨Nat.le_refl _, by omega⟩
      | inr h => exact ⟨by omega, by omega⟩
    · intro ⟨h1, h2⟩
      cases Nat.decEq i a with
      | isTrue e => exact Or.inl e
      | isFalse e => exact Or.inr ⟨by omega, by omega⟩

/-! ## Duplicate-free lists -/

theorem nodup_cons_iff' {α : Type} {a : α} {l : List α} :
    (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup :=
  ⟨fun h => by
    cases h with
    | cons h₁ h₂ => exact ⟨fun hm => h₁ a hm rfl, h₂⟩,
   fun ⟨h₁, h₂⟩ => List.Pairwise.cons (fun b hb e => h₁ (e ▸ hb)) h₂⟩

theorem nodup_nil' {α : Type} : ([] : List α).Nodup := List.Pairwise.nil

/-- `map` by a map injective on the list keeps a list duplicate-free. -/
theorem nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => nodup_nil'
  | a :: l, hf, h => by
    obtain ⟨ha, hl⟩ := nodup_cons_iff'.1 h
    refine nodup_cons_iff'.2 ⟨fun hm => ?_, nodup_map
      (fun x hx y hy => hf x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)) hl⟩
    obtain ⟨b, hb, e⟩ := mem_map_iff'.1 hm
    exact ha (hf a (List.Mem.head _) b (List.Mem.tail _ hb) e.symm ▸ hb)

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem nodup_append {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ a, a ∈ l₁ → a ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h₂, _ => h₂
  | a :: l₁, l₂, h₁, h₂, hd => by
    obtain ⟨ha, hl⟩ := nodup_cons_iff'.1 h₁
    refine nodup_cons_iff'.2 ⟨fun hm => ?_, nodup_append hl h₂
      (fun x hx => hd x (List.Mem.tail _ hx))⟩
    exact (mem_append_iff'.1 hm).elim ha (hd a (List.Mem.head _))

/-- `flatMap` over a duplicate-free list, by duplicate-free blocks that are pairwise disjoint. -/
theorem nodup_flatMap {α β : Type} {g : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ a, a ∈ l → (g a).Nodup) →
      (∀ a, a ∈ l → ∀ a', a' ∈ l → ∀ b, b ∈ g a → b ∈ g a' → a = a') → (l.flatMap g).Nodup
  | [], _, _, _ => nodup_nil'
  | a :: l, h, hg, hd => by
    obtain ⟨ha, hl⟩ := nodup_cons_iff'.1 h
    rw [List.flatMap_cons]
    refine nodup_append (hg a (List.Mem.head _)) (nodup_flatMap hl
      (fun x hx => hg x (List.Mem.tail _ hx))
      (fun x hx y hy => hd x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))) ?_
    intro b hb hb'
    obtain ⟨c, hc, hbc⟩ := mem_flatMap_iff'.1 hb'
    exact ha (hd a (List.Mem.head _) c (List.Mem.tail _ hc) b hb hbc ▸ hc)

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact nodup_nil'
  | succ n ih =>
    rw [List.range_succ]
    refine nodup_append ih (List.Pairwise.cons (fun _ h => absurd h (not_mem_nil' _))
      List.Pairwise.nil) ?_
    intro a ha hm
    have h1 := mem_range_iff'.1 ha
    have h2 : a = n := (mem_cons_iff'.1 hm).resolve_right (not_mem_nil' a)
    exact Nat.lt_irrefl n (h2 ▸ h1)

theorem nodup_range' : ∀ (a n : Nat), (List.range' a n).Nodup
  | _, 0 => nodup_nil'
  | a, n + 1 => nodup_cons_iff'.2
      ⟨fun h => absurd (mem_range'_iff'.1 h).1 (Nat.not_succ_le_self a), nodup_range' (a + 1) n⟩

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact nodup_nil'
  | succ n ih =>
    rw [List.finRange_succ]
    refine nodup_cons_iff'.2 ⟨fun hm => ?_, nodup_map
      (fun a _ b _ e => Fin.succ_inj.1 e) ih⟩
    obtain ⟨b, _, e⟩ := mem_map_iff'.1 hm
    exact Fin.succ_ne_zero b e

/-! ## Lengths -/

theorem length_filter_lt_of_mem {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → p a = false → (l.filter p).length < l.length
  | [], a, h, _ => absurd h (not_mem_nil' a)
  | b :: l, a, h, hp => by
    cases mem_cons_iff'.1 h with
    | inl e =>
      subst e
      rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
      exact Nat.lt_succ_of_le (List.length_filter_le p l)
    | inr h =>
      have ih := length_filter_lt_of_mem p h hp
      cases hb : p b with
      | true =>
        rw [List.filter_cons_of_pos hb]
        exact Nat.succ_lt_succ ih
      | false =>
        rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.false_ne_true)]
        exact Nat.lt_succ_of_lt ih

/-- **Injective counting.** A map injective on a duplicate-free list `l₁` with values in `l₂`
  shows `|l₁| ≤ |l₂|`. -/
theorem length_le_length_of_injOn {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.Nodup →
      (∀ a, a ∈ l₁ → ∀ b, b ∈ l₁ → f a = f b → a = b) → (∀ a, a ∈ l₁ → f a ∈ l₂) →
      l₁.length ≤ l₂.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, h, hinj, hmap => by
    obtain ⟨ha, hl⟩ := nodup_cons_iff'.1 h
    let q : β → Bool := fun y => !decide (y = f a)
    have hlt : (l₂.filter q).length < l₂.length :=
      length_filter_lt_of_mem q (hmap a (List.Mem.head _)) (by simp only [q, decide_true,
        Bool.not_true])
    have ih := length_le_length_of_injOn f (l₂ := l₂.filter q) hl
      (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)) (by
        intro x hx
        refine mem_filter_iff'.2 ⟨hmap x (List.Mem.tail _ hx), ?_⟩
        have hne : f x ≠ f a := fun e =>
          ha (hinj x (List.Mem.tail _ hx) a (List.Mem.head _) e ▸ hx)
        simp only [q, decide_eq_false hne, Bool.not_false])
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/-- Two duplicate-free lists with the same members have the same length. -/
theorem length_eq_length_of_mem_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.length = l₂.length :=
  Nat.le_antisymm
    (length_le_length_of_injOn id h₁ (fun _ _ _ _ e => e) (fun a ha => (h a).1 ha))
    (length_le_length_of_injOn id h₂ (fun _ _ _ _ e => e) (fun a ha => (h a).2 ha))

/-- A block structure of constant size: `|l.flatMap g| = |l| · n`. -/
theorem length_flatMap_const {α β : Type} {g : α → List β} {n : Nat} :
    ∀ {l : List α}, (∀ a, a ∈ l → (g a).length = n) → (l.flatMap g).length = l.length * n
  | [], _ => by simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (List.Mem.head _),
      length_flatMap_const (fun x hx => h x (List.Mem.tail _ hx)), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-! ## Filters -/

theorem filter_true' {α : Type} : ∀ l : List α, l.filter (fun _ => true) = l
  | [] => rfl
  | a :: l => by rw [List.filter_cons_of_pos rfl, filter_true' l]

theorem length_filter_add_length_filter_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun a => !p a).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_length_filter_not p l
    cases ha : p a with
    | true =>
      rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by rw [ha]; decide),
        List.length_cons, List.length_cons, Nat.succ_add, ih]
    | false =>
      rw [List.filter_cons_of_neg (by rw [ha]; decide),
        List.filter_cons_of_pos (by rw [ha]; rfl), List.length_cons, List.length_cons,
        Nat.add_succ, ih]

/-- **Inclusion–exclusion for two predicates.** -/
theorem length_filter_or_add_length_filter_and {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter fun a => p a || q a).length + (l.filter fun a => p a && q a).length =
      (l.filter p).length + (l.filter q).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_or_add_length_filter_and p q l
    cases hp : p a <;> cases hq : q a
    · rw [List.filter_cons_of_neg (by rw [hp, hq]; decide),
        List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_neg (by rw [hp]; decide),
        List.filter_cons_of_neg (by rw [hq]; decide), ih]
    · rw [List.filter_cons_of_pos (by rw [hp, hq]; rfl),
        List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_neg (by rw [hp]; decide),
        List.filter_cons_of_pos hq, List.length_cons, List.length_cons, Nat.succ_add, ih,
        Nat.add_succ]
    · rw [List.filter_cons_of_pos (by rw [hp, hq]; rfl),
        List.filter_cons_of_neg (by rw [hp, hq]; decide), List.filter_cons_of_pos hp,
        List.filter_cons_of_neg (by rw [hq]; decide), List.length_cons, List.length_cons,
        Nat.succ_add, ih, Nat.succ_add]
    · rw [List.filter_cons_of_pos (by rw [hp, hq]; rfl),
        List.filter_cons_of_pos (by rw [hp, hq]; rfl), List.filter_cons_of_pos hp,
        List.filter_cons_of_pos hq, List.length_cons, List.length_cons, List.length_cons,
        List.length_cons, Nat.succ_add, Nat.add_succ, ih, Nat.succ_add, Nat.add_succ]

theorem length_filter_le_length_filter {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a, a ∈ l → p a = true → q a = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have ih := length_filter_le_length_filter (l := l) (fun x hx => h x (List.Mem.tail _ hx))
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h a (List.Mem.head _) hp)]
      exact Nat.succ_le_succ ih
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide)]
      cases hq : q a with
      | true => rw [List.filter_cons_of_pos hq]; exact Nat.le_succ_of_le ih
      | false => rw [List.filter_cons_of_neg (by rw [hq]; decide)]; exact ih

theorem length_filter_congr {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ a, a ∈ l → p a = q a) : (l.filter p).length = (l.filter q).length :=
  Nat.le_antisymm (length_filter_le_length_filter fun a ha hp => (h a ha) ▸ hp)
    (length_filter_le_length_filter fun a ha hq => (h a ha).symm ▸ hq)

theorem length_filter_pos_iff {α : Type} {p : α → Bool} :
    ∀ {l : List α}, 0 < (l.filter p).length ↔ ∃ a, a ∈ l ∧ p a = true
  | [] => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun ⟨_, h, _⟩ => absurd h (not_mem_nil' _)⟩
  | a :: l => by
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp]
      exact ⟨fun _ => ⟨a, List.Mem.head _, hp⟩, fun _ => Nat.succ_pos _⟩
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide), length_filter_pos_iff]
      exact ⟨fun ⟨b, hb, h⟩ => ⟨b, List.Mem.tail _ hb, h⟩, fun ⟨b, hb, h⟩ =>
        (mem_cons_iff'.1 hb).elim (fun e => absurd (e ▸ h : p a = true) (by rw [hp]; decide))
          (fun hb => ⟨b, hb, h⟩)⟩

theorem length_filter_eq_zero_iff {α : Type} {p : α → Bool} {l : List α} :
    (l.filter p).length = 0 ↔ ∀ a, a ∈ l → p a = false := by
  constructor
  · intro h a ha
    cases hp : p a with
    | false => rfl
    | true => exact absurd h (Nat.pos_iff_ne_zero.1 (length_filter_pos_iff.2 ⟨a, ha, hp⟩))
  · intro h
    cases Nat.eq_zero_or_pos (l.filter p).length with
    | inl e => exact e
    | inr hpos =>
      obtain ⟨a, ha, hp⟩ := length_filter_pos_iff.1 hpos
      exact absurd (hp.symm.trans (h a ha)) (by decide)

/-- Over a duplicate-free list, a filter keeping exactly the members of a duplicate-free `l₂`
  has `l₂`'s length. -/
theorem length_filter_eq_of_mem_iff {α : Type} [DecidableEq α] {p : α → Bool} {l l₂ : List α}
    (hl : l.Nodup) (h₂ : l₂.Nodup) (h : ∀ a, a ∈ l₂ ↔ a ∈ l ∧ p a = true) :
    (l.filter p).length = l₂.length :=
  length_eq_length_of_mem_iff (nodup_filter p hl) h₂ fun a => by
    rw [mem_filter_iff', h]

/-! ## Sums -/

section Sums

variable {α β M : Type} [Add M] [Zero M]

theorem sum_map_nil (f : α → M) : (([] : List α).map f).sum = 0 := rfl

theorem sum_map_cons (f : α → M) (a : α) (l : List α) :
    ((a :: l).map f).sum = f a + (l.map f).sum := rfl

variable [SumLaws M]

theorem sum_map_append (f : α → M) :
    ∀ l₁ l₂ : List α, ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum
  | [], l₂ => (SumLaws.zero_add _).symm
  | a :: l₁, l₂ => by
    change f a + ((l₁ ++ l₂).map f).sum = (f a + (l₁.map f).sum) + _
    rw [sum_map_append f l₁ l₂, SumLaws.add_assoc]

theorem sum_map_add (f g : α → M) :
    ∀ l : List α, (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => (SumLaws.add_zero _).symm
  | a :: l => by
    change (f a + g a) + (l.map fun a => f a + g a).sum = (f a + (l.map f).sum) +
      (g a + (l.map g).sum)
    rw [sum_map_add f g l, SumLaws.add_add_add_comm]

theorem sum_map_flatMap (f : β → M) (g : α → List β) :
    ∀ l : List α, ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, sum_map_append, sum_map_flatMap f g l]; rfl

omit [SumLaws M] in
theorem sum_map_congr {f g : α → M} : ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) →
    (l.map f).sum = (l.map g).sum
  | [], _ => rfl
  | a :: l, h => by
    change f a + (l.map f).sum = g a + (l.map g).sum
    rw [h a (List.Mem.head _), sum_map_congr (fun x hx => h x (List.Mem.tail _ hx))]

theorem sum_map_zero {f : α → M} : ∀ {l : List α}, (∀ a, a ∈ l → f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, h => by
    change f a + (l.map f).sum = 0
    rw [h a (List.Mem.head _), sum_map_zero (fun x hx => h x (List.Mem.tail _ hx)),
      SumLaws.zero_add]

/-- Over a duplicate-free list, a function vanishing off one member sums to its value there. -/
theorem sum_map_eq_single [DecidableEq α] {f : α → M} {x : α} :
    ∀ {l : List α}, l.Nodup → x ∈ l → (∀ a, a ∈ l → a ≠ x → f a = 0) → (l.map f).sum = f x
  | [], _, hx, _ => absurd hx (not_mem_nil' x)
  | a :: l, hl, hx, h => by
    obtain ⟨ha, hl'⟩ := nodup_cons_iff'.1 hl
    change f a + (l.map f).sum = f x
    cases decEq a x with
    | isTrue e =>
      subst e
      rw [sum_map_zero (fun b hb => h b (List.Mem.tail _ hb) (fun e => ha (e ▸ hb))),
        SumLaws.add_zero]
    | isFalse e =>
      rw [h a (List.Mem.head _) e, SumLaws.zero_add,
        sum_map_eq_single hl' (mem_of_mem_cons_of_ne hx (Ne.symm e))
          (fun b hb => h b (List.Mem.tail _ hb))]

/-- Over a duplicate-free list, a function vanishing off two members sums to the two values. -/
theorem sum_map_eq_add_of_two [DecidableEq α] {f : α → M} {x y : α} (hxy : x ≠ y) :
    ∀ {l : List α}, l.Nodup → x ∈ l → y ∈ l → (∀ a, a ∈ l → a ≠ x → a ≠ y → f a = 0) →
      (l.map f).sum = f x + f y
  | [], _, hx, _, _ => absurd hx (not_mem_nil' x)
  | a :: l, hl, hx, hy, h => by
    obtain ⟨ha, hl'⟩ := nodup_cons_iff'.1 hl
    change f a + (l.map f).sum = f x + f y
    cases decEq a x with
    | isTrue e =>
      subst e
      rw [sum_map_eq_single hl' (mem_of_mem_cons_of_ne hy (Ne.symm hxy))
        (fun b hb hby => h b (List.Mem.tail _ hb) (fun e => ha (e ▸ hb)) hby)]
    | isFalse e =>
      cases decEq a y with
      | isTrue e' =>
        subst e'
        rw [sum_map_eq_single hl' (mem_of_mem_cons_of_ne hx (Ne.symm e))
          (fun b hb hbx => h b (List.Mem.tail _ hb) hbx (fun e => ha (e ▸ hb))),
          SumLaws.add_comm]
      | isFalse e' =>
        rw [h a (List.Mem.head _) e e', SumLaws.zero_add,
          sum_map_eq_add_of_two hxy hl' (mem_of_mem_cons_of_ne hx (Ne.symm e))
            (mem_of_mem_cons_of_ne hy (Ne.symm e')) (fun b hb => h b (List.Mem.tail _ hb))]

end Sums

/-- A sum of `0/1` values counts a filter. -/
theorem sum_map_ite_one {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.map fun a => if p a = true then (1 : Nat) else 0).sum = (l.filter p).length
  | [] => rfl
  | a :: l => by
    change (if p a = true then 1 else 0) +
      (l.map fun a => if p a = true then (1 : Nat) else 0).sum = _
    rw [sum_map_ite_one p l]
    cases hp : p a with
    | true => rw [List.filter_cons_of_pos hp, List.length_cons, if_pos rfl, Nat.add_comm]
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide), if_neg (by decide), Nat.zero_add]

section IntOrder

variable {α : Type}

theorem sum_map_le_sum_map {f g : α → Int} :
    ∀ {l : List α}, (∀ a, a ∈ l → f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Int.le_refl 0
  | a :: _, h => Int.add_le_add (h a (List.Mem.head _))
      (sum_map_le_sum_map fun x hx => h x (List.Mem.tail _ hx))

theorem sum_map_nonneg {f : α → Int} {l : List α} (h : ∀ a, a ∈ l → 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  have := sum_map_le_sum_map (f := fun _ => (0 : Int)) (g := f) (l := l) h
  rwa [sum_map_zero (fun _ _ => rfl)] at this

end IntOrder

end TDLean.Core.Finite
