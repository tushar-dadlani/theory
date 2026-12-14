import TDLean.Core.FiniteList
import TDLean.Core.ListDecide

/-!
# Finite enumerations as data, without `Classical.choice`

mathlib's `Fintype` instances on `Fin n`, products, `Option`, function spaces and `ZMod n` use
`Classical.choice` (through `List.nodup_range`), so `Fintype.card`, `Finset.univ.filter` and
`∑ x, f x` carry it in their *statements* (`docs/constructive/README.md`, Step 3). This module
is the core replacement: an `Enumeration α` is a duplicate-free list of all elements of `α`,
and `card`, `count` and `sum` are computed from it. It imports no Mathlib.

* `Enumeration α`: `elems`, `nodup`, `complete`; constructors `ofList`, `ofEquiv`.
* Instances: `Fin n`, `Unit`, `Bool`, `α × β`, `α ⊕ β`, `Option α`, subtypes `{a // p a}` by a
  decidable predicate, and `α → β` for `[DecidableEq α]` (built by updating partial maps on
  `elems α`).
* `card α`, `count p`, `sum f` (`f : α → M` with `[Add M] [Zero M]`).
* Counting lemmas: `card_fin`, `card_prod`, `card_sum`, `card_option`, `card_pi`,
  `card_subtype`; `count_add_count_not`, `count_or_add_count_and` (inclusion–exclusion),
  `count_le_count`, `count_le_card`, `count_pos_iff`, `count_eq_zero_iff`,
  `count_le_count_of_injOn` and `card_le_card_of_injective` (injective counting),
  `card_eq_card_of_bijection`, `count_eq_length` (an explicit duplicate-free list),
  `count_prod` (a count over a product is a sum of row counts);
* sums: `sum_prod` (a sum over `α × β` is an iterated sum), `sum_add`, `sum_ite_one`, `sum_le`,
  `sum_nonneg`.
* Decision procedures: `decForall`, `decExists`, `decEqPi` (definitions, opt in with
  `attribute [local instance high]`), and `toEnum` for `TDLean.Core.ListDecide`.

The bridge to mathlib's `Fintype.card`/`Finset.card`/`∑` is `TDLean.Core.FiniteBridge`.
-/

namespace TDLean.Core.Finite

/-- A finite enumeration: a duplicate-free list containing every element of `α`. -/
class Enumeration (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a, a ∈ elems

namespace Enumeration

variable {α β : Type}

/-- An enumeration from an explicit list (for finite inductive types:
  `ofList [a, b, c] (by decide) (fun x => by cases x <;> decide)`). -/
abbrev ofList (l : List α) (h : l.Nodup) (hc : ∀ a, a ∈ l) : Enumeration α := ⟨l, h, hc⟩

/-- Transport along a bijection given by its two inverse maps. -/
@[reducible] def ofEquiv [Enumeration α] (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    (hfg : ∀ b, f (g b) = b) : Enumeration β where
  elems := (elems (α := α)).map f
  nodup := nodup_map (fun a _ b _ e => by rw [← hgf a, e, hgf b]) nodup
  complete b := mem_map_iff'.2 ⟨g b, complete _, hfg b⟩

/-- The `ListDecide` enumeration underlying an `Enumeration`. -/
@[reducible] def toEnum [Enumeration α] : TDLean.Core.ListDecide.Enum α := ⟨elems, complete⟩

end Enumeration

open Enumeration

/-! ## Instances -/

instance (n : Nat) : Enumeration (Fin n) := ⟨List.finRange n, nodup_finRange n, List.mem_finRange⟩

instance : Enumeration Unit := ⟨[()], nodup_cons_iff'.2 ⟨not_mem_nil' _, nodup_nil'⟩,
  fun _ => List.Mem.head _⟩

instance : Enumeration Bool := ⟨[false, true],
  nodup_cons_iff'.2 ⟨fun h => Bool.noConfusion ((mem_cons_iff'.1 h).resolve_right
    (not_mem_nil' _)), nodup_cons_iff'.2 ⟨not_mem_nil' _, nodup_nil'⟩⟩,
  fun b => by cases b with
    | false => exact List.Mem.head _
    | true => exact List.Mem.tail _ (List.Mem.head _)⟩

/-- The pairs, row by row: `elems α ×ˢ elems β`. -/
def prodList {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a => l₂.map fun b => (a, b)

theorem mem_prodList {α β : Type} {l₁ : List α} {l₂ : List β} {x : α × β} :
    x ∈ prodList l₁ l₂ ↔ x.1 ∈ l₁ ∧ x.2 ∈ l₂ := by
  unfold prodList
  rw [mem_flatMap_iff']
  constructor
  · intro ⟨a, ha, hx⟩
    obtain ⟨b, hb, e⟩ := mem_map_iff'.1 hx
    subst e
    exact ⟨ha, hb⟩
  · intro ⟨h₁, h₂⟩
    exact ⟨x.1, h₁, mem_map_iff'.2 ⟨x.2, h₂, rfl⟩⟩

theorem nodup_prodList {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : l₁.Nodup)
    (h₂ : l₂.Nodup) : (prodList l₁ l₂).Nodup :=
  nodup_flatMap h₁
    (fun a _ => nodup_map (fun _ _ _ _ e => (Prod.mk.inj e).2) h₂)
    (fun a _ a' _ x hx hx' => by
      obtain ⟨b, _, e⟩ := mem_map_iff'.1 hx
      obtain ⟨b', _, e'⟩ := mem_map_iff'.1 hx'
      exact (Prod.mk.inj (e.trans e'.symm)).1)

theorem length_prodList {α β : Type} (l₁ : List α) (l₂ : List β) :
    (prodList l₁ l₂).length = l₁.length * l₂.length :=
  length_flatMap_const fun _ _ => List.length_map ..

instance {α β : Type} [Enumeration α] [Enumeration β] : Enumeration (α × β) where
  elems := prodList (elems (α := α)) (elems (α := β))
  nodup := nodup_prodList nodup nodup
  complete x := mem_prodList.2 ⟨complete _, complete _⟩

instance {α β : Type} [Enumeration α] [Enumeration β] : Enumeration (α ⊕ β) where
  elems := (elems (α := α)).map Sum.inl ++ (elems (α := β)).map Sum.inr
  nodup := nodup_append (nodup_map (fun _ _ _ _ e => Sum.inl.inj e) nodup)
    (nodup_map (fun _ _ _ _ e => Sum.inr.inj e) nodup) (fun x hx hx' => by
      obtain ⟨a, _, e⟩ := mem_map_iff'.1 hx
      obtain ⟨b, _, e'⟩ := mem_map_iff'.1 hx'
      cases e.trans e'.symm)
  complete
    | .inl a => mem_append_iff'.2 (Or.inl (mem_map_iff'.2 ⟨a, complete a, rfl⟩))
    | .inr b => mem_append_iff'.2 (Or.inr (mem_map_iff'.2 ⟨b, complete b, rfl⟩))

instance {α : Type} [Enumeration α] : Enumeration (Option α) where
  elems := none :: (elems (α := α)).map some
  nodup := nodup_cons_iff'.2 ⟨fun h => (by
      obtain ⟨a, _, e⟩ := mem_map_iff'.1 h
      cases e),
    nodup_map (fun _ _ _ _ e => Option.some.inj e) nodup⟩
  complete
    | none => List.Mem.head _
    | some a => List.Mem.tail _ (mem_map_iff'.2 ⟨a, complete a, rfl⟩)

/-! ### Subtypes -/

/-- The members of `l` satisfying `p`, as elements of the subtype. -/
def subtypeList {α : Type} (p : α → Prop) [DecidablePred p] : List α → List {a // p a}
  | [] => []
  | a :: l => if h : p a then ⟨a, h⟩ :: subtypeList p l else subtypeList p l

theorem mem_subtypeList {α : Type} (p : α → Prop) [DecidablePred p] {x : {a // p a}} :
    ∀ {l : List α}, x ∈ subtypeList p l ↔ x.1 ∈ l
  | [] => ⟨fun h => absurd h (not_mem_nil' _), fun h => absurd h (not_mem_nil' _)⟩
  | a :: l => by
    unfold subtypeList
    split
    · rw [mem_cons_iff', mem_subtypeList p, mem_cons_iff']
      exact ⟨fun h => h.elim (fun e => Or.inl (congrArg Subtype.val e)) Or.inr,
        fun h => h.elim (fun e => Or.inl (Subtype.ext e)) Or.inr⟩
    · rename_i hp
      rw [mem_subtypeList p, mem_cons_iff']
      exact ⟨Or.inr, fun h => h.elim (fun e => absurd (e ▸ x.2) hp) id⟩

theorem nodup_subtypeList {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ {l : List α}, l.Nodup → (subtypeList p l).Nodup
  | [], _ => nodup_nil'
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := nodup_cons_iff'.1 h
    unfold subtypeList
    split
    · exact nodup_cons_iff'.2 ⟨fun hm => ha ((mem_subtypeList p).1 hm),
        nodup_subtypeList p hl⟩
    · exact nodup_subtypeList p hl

theorem length_subtypeList {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, (subtypeList p l).length = (l.filter fun a => decide (p a)).length
  | [] => rfl
  | a :: l => by
    unfold subtypeList
    split
    · rename_i hp
      rw [List.filter_cons_of_pos (p := fun a => decide (p a)) (decide_eq_true hp),
        List.length_cons, List.length_cons, length_subtypeList p l]
    · rename_i hp
      rw [List.filter_cons_of_neg (p := fun a => decide (p a)) (by
        show ¬ decide (p a) = true
        rw [decide_eq_false hp]; decide), length_subtypeList p l]

instance {α : Type} [Enumeration α] (p : α → Prop) [DecidablePred p] :
    Enumeration {a // p a} where
  elems := subtypeList p elems
  nodup := nodup_subtypeList p nodup
  complete x := (mem_subtypeList p).2 (complete _)

/-! ### Function spaces -/

/-- All maps defined on the members of `l` with values in `lb`: update at the head. -/
def pfuns {α β : Type} [DecidableEq α] (lb : List β) :
    (l : List α) → List ((x : α) → x ∈ l → β)
  | [] => [fun x h => absurd h (not_mem_nil' x)]
  | a :: l => lb.flatMap fun b => (pfuns lb l).map fun g x hx =>
      if h : x = a then b else g x (mem_of_mem_cons_of_ne hx h)

theorem mem_pfuns {α β : Type} [DecidableEq α] {lb : List β} (hb : ∀ b, b ∈ lb) :
    ∀ (l : List α) (f : (x : α) → x ∈ l → β), f ∈ pfuns lb l
  | [], f => by
    have : f = fun x h => absurd h (not_mem_nil' x) := funext fun x => funext fun h =>
      absurd h (not_mem_nil' x)
    rw [this]; exact List.Mem.head _
  | a :: l, f => by
    unfold pfuns
    refine mem_flatMap_iff'.2 ⟨f a (List.Mem.head _), hb _, mem_map_iff'.2
      ⟨fun x hx => f x (List.Mem.tail _ hx), mem_pfuns hb l _, ?_⟩⟩
    funext x hx
    cases decEq x a with
    | isTrue e => subst e; rw [dif_pos rfl]
    | isFalse e => rw [dif_neg e]

theorem nodup_pfuns {α β : Type} [DecidableEq α] {lb : List β} (hb : lb.Nodup) :
    ∀ {l : List α}, l.Nodup → (pfuns lb l).Nodup
  | [], _ => nodup_cons_iff'.2 ⟨not_mem_nil' _, nodup_nil'⟩
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := nodup_cons_iff'.1 h
    unfold pfuns
    refine nodup_flatMap hb (fun b _ => nodup_map ?_ (nodup_pfuns hb hl)) ?_
    · intro g _ g' _ e
      funext x hx
      have hxa : x ≠ a := fun e' => ha (e' ▸ hx)
      have := congrFun (congrFun e x) (List.Mem.tail _ hx)
      simp only [dif_neg hxa] at this
      exact this
    · intro b _ b' _ f hf hf'
      obtain ⟨g, _, e⟩ := mem_map_iff'.1 hf
      obtain ⟨g', _, e'⟩ := mem_map_iff'.1 hf'
      have h1 := congrFun (congrFun e a) (List.Mem.head _)
      have h2 := congrFun (congrFun e' a) (List.Mem.head _)
      rw [dif_pos rfl] at h1 h2
      exact h1.trans h2.symm

theorem length_pfuns {α β : Type} [DecidableEq α] (lb : List β) :
    ∀ l : List α, (pfuns lb l).length = lb.length ^ l.length
  | [] => rfl
  | a :: l => by
    unfold pfuns
    rw [length_flatMap_const (n := (pfuns lb l).length) (fun _ _ => List.length_map ..),
      length_pfuns lb l, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-- Maps `α → β`, for an enumerated `α` with decidable equality. -/
instance {α β : Type} [DecidableEq α] [Enumeration α] [Enumeration β] : Enumeration (α → β) where
  elems := (pfuns (elems (α := β)) (elems (α := α))).map fun g x => g x (complete x)
  nodup := nodup_map (fun g _ g' _ e => funext fun x => funext fun hx =>
      congrFun e x) (nodup_pfuns nodup nodup)
  complete f := mem_map_iff'.2 ⟨fun x _ => f x, mem_pfuns complete _ _, rfl⟩

/-! ## Card, count, sum -/

variable {α β : Type}

/-- The number of elements. -/
def card (α : Type) [Enumeration α] : Nat := (elems (α := α)).length

/-- The number of elements satisfying `p`. -/
def count [Enumeration α] (p : α → Prop) [DecidablePred p] : Nat :=
  ((elems (α := α)).filter fun a => decide (p a)).length

/-- The sum of `f` over all elements. -/
def sum {M : Type} [Add M] [Zero M] [Enumeration α] (f : α → M) : M :=
  ((elems (α := α)).map f).sum

/-! ### Decision procedures -/

/-- `∀ a, P a`, decided through `elems` (opt in with `attribute [local instance high]`). -/
@[reducible] def decForall [Enumeration α] (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a, P a) :=
  @decidable_of_iff _ _ ⟨fun h a => h a (complete a), fun h a _ => h a⟩
    (List.decidableBAll P elems)

/-- `∃ a, P a`, decided through `elems`. -/
@[reducible] def decExists [Enumeration α] (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a, P a) :=
  @decidable_of_iff _ _ ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, complete a, h⟩⟩
    (List.decidableBEx P elems)

/-- Decidable equality of maps out of an enumerated type, pointwise (mathlib's default for
  `Fin n → β` goes through `Fintype` and uses choice). -/
@[reducible] def decEqPi [Enumeration α] [DecidableEq β] : DecidableEq (α → β) := fun f g =>
  @decidable_of_iff _ _ ⟨fun h => funext fun a => h a (complete a), fun h a _ => h ▸ rfl⟩
    (List.decidableBAll (fun a => f a = g a) elems)

/-! ### Cardinalities -/

theorem card_fin (n : Nat) : card (Fin n) = n := List.length_finRange

theorem card_prod (α β : Type) [Enumeration α] [Enumeration β] :
    card (α × β) = card α * card β := length_prodList _ _

theorem card_sum (α β : Type) [Enumeration α] [Enumeration β] :
    card (α ⊕ β) = card α + card β := by
  unfold card
  change ((elems (α := α)).map Sum.inl ++ (elems (α := β)).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]

theorem card_option (α : Type) [Enumeration α] : card (Option α) = card α + 1 := by
  unfold card
  change (none :: (elems (α := α)).map some).length = _
  rw [List.length_cons, List.length_map]

theorem card_pi (α β : Type) [DecidableEq α] [Enumeration α] [Enumeration β] :
    card (α → β) = card β ^ card α := by
  unfold card
  change ((pfuns (elems (α := β)) (elems (α := α))).map _).length = _
  rw [List.length_map, length_pfuns]

theorem card_subtype [Enumeration α] (p : α → Prop) [DecidablePred p] :
    card {a // p a} = count p :=
  length_subtypeList p _

/-! ### Counting -/

theorem count_le_card [Enumeration α] (p : α → Prop) [DecidablePred p] : count p ≤ card α :=
  List.length_filter_le _ _

theorem count_true [Enumeration α] : count (fun _ : α => True) = card α := by
  unfold count card
  have := length_filter_congr (p := fun a : α => decide ((fun _ => True) a))
    (q := fun _ => true) (l := elems) (fun _ _ => rfl)
  rw [this, filter_true']

theorem count_add_count_not [Enumeration α] (p : α → Prop) [DecidablePred p] :
    count p + count (fun a => ¬ p a) = card α := by
  unfold count card
  rw [length_filter_congr (p := fun a => decide (¬ p a)) (q := fun a => !decide (p a))
    (fun a _ => decide_not)]
  exact length_filter_add_length_filter_not _ _

/-- **Inclusion–exclusion.** -/
theorem count_or_add_count_and [Enumeration α] (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] : count (fun a => p a ∨ q a) + count (fun a => p a ∧ q a) =
      count p + count q := by
  unfold count
  rw [length_filter_congr (p := fun a => decide (p a ∨ q a))
      (q := fun a => decide (p a) || decide (q a)) (fun a _ => Bool.decide_or ..),
    length_filter_congr (p := fun a => decide (p a ∧ q a))
      (q := fun a => decide (p a) && decide (q a)) (fun a _ => Bool.decide_and ..)]
  exact length_filter_or_add_length_filter_and _ _ _

theorem count_le_count [Enumeration α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : count p ≤ count q :=
  length_filter_le_length_filter fun a _ hp =>
    decide_eq_true (h a (of_decide_eq_true hp))

theorem count_congr [Enumeration α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q a) : count p = count q :=
  Nat.le_antisymm (count_le_count fun a => (h a).1) (count_le_count fun a => (h a).2)

theorem count_pos_iff [Enumeration α] {p : α → Prop} [DecidablePred p] :
    0 < count p ↔ ∃ a, p a := by
  unfold count
  rw [length_filter_pos_iff]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, of_decide_eq_true h⟩,
    fun ⟨a, h⟩ => ⟨a, complete a, decide_eq_true h⟩⟩

theorem count_eq_zero_iff [Enumeration α] {p : α → Prop} [DecidablePred p] :
    count p = 0 ↔ ∀ a, ¬ p a := by
  unfold count
  rw [length_filter_eq_zero_iff]
  exact ⟨fun h a hp => absurd (h a (complete a)) (by rw [decide_eq_true hp]; decide),
    fun h a _ => decide_eq_false (h a)⟩

theorem count_eq_card_iff [Enumeration α] {p : α → Prop} [DecidablePred p] :
    count p = card α ↔ ∀ a, p a := by
  have h := count_add_count_not p
  constructor
  · intro e a
    have h0 : count (fun a => ¬ p a) = 0 := by omega
    cases Decidable.em (p a) with
    | inl hp => exact hp
    | inr hp => exact absurd hp (count_eq_zero_iff.1 h0 a)
  · intro hp
    have h0 : count (fun a => ¬ p a) = 0 := count_eq_zero_iff.2 fun a hn => hn (hp a)
    omega

/-- `count p` is the length of any duplicate-free list of exactly the `p`-elements. -/
theorem count_eq_length [Enumeration α] [DecidableEq α] {p : α → Prop} [DecidablePred p]
    {l : List α} (hl : l.Nodup) (h : ∀ a, a ∈ l ↔ p a) : count p = l.length :=
  length_filter_eq_of_mem_iff nodup hl fun a => by
    rw [h]; exact ⟨fun hp => ⟨complete a, decide_eq_true hp⟩, fun ⟨_, hp⟩ => of_decide_eq_true hp⟩

/-- `card α` is the length of any duplicate-free list of all elements. -/
theorem card_eq_length [Enumeration α] [DecidableEq α] {l : List α} (hl : l.Nodup)
    (h : ∀ a, a ∈ l) : card α = l.length := by
  rw [← count_true]; exact count_eq_length hl fun a => ⟨fun _ => trivial, fun _ => h a⟩

/-- **Injective counting.** A map sending `p`-elements injectively to `q`-elements shows
  `count p ≤ count q`. -/
theorem count_le_count_of_injOn [Enumeration α] [Enumeration β] [DecidableEq β]
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q] (f : α → β)
    (hpq : ∀ a, p a → q (f a)) (hinj : ∀ a b, p a → p b → f a = f b → a = b) :
    count p ≤ count q := by
  unfold count
  refine length_le_length_of_injOn f (nodup_filter _ nodup) (fun a ha b hb e => ?_)
    (fun a ha => ?_)
  · exact hinj a b (of_decide_eq_true (mem_filter_iff'.1 ha).2)
      (of_decide_eq_true (mem_filter_iff'.1 hb).2) e
  · exact mem_filter_iff'.2 ⟨complete _, decide_eq_true (hpq a
      (of_decide_eq_true (mem_filter_iff'.1 ha).2))⟩

theorem card_le_card_of_injective [Enumeration α] [Enumeration β] [DecidableEq β] (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) : card α ≤ card β := by
  rw [← count_true (α := α), ← count_true (α := β)]
  exact count_le_count_of_injOn f (fun _ _ => trivial) (fun a b _ _ => hf a b)

/-- Counts agree along a bijection between the `p`- and the `q`-elements. -/
theorem count_eq_count_of_bijection [Enumeration α] [Enumeration β] [DecidableEq α]
    [DecidableEq β] {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (f : α → β) (g : β → α) (hf : ∀ a, p a → q (f a)) (hg : ∀ b, q b → p (g b))
    (hgf : ∀ a, p a → g (f a) = a) (hfg : ∀ b, q b → f (g b) = b) : count p = count q :=
  Nat.le_antisymm
    (count_le_count_of_injOn f hf fun a b ha hb e => by rw [← hgf a ha, e, hgf b hb])
    (count_le_count_of_injOn g hg fun a b ha hb e => by rw [← hfg a ha, e, hfg b hb])

theorem card_eq_card_of_bijection [Enumeration α] [Enumeration β] [DecidableEq α]
    [DecidableEq β] (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) :
    card α = card β := by
  rw [← count_true (α := α), ← count_true (α := β)]
  exact count_eq_count_of_bijection f g (fun _ _ => trivial) (fun _ _ => trivial)
    (fun a _ => hgf a) (fun b _ => hfg b)

/-! ### Sums -/

section Sum

variable {M : Type} [Add M] [Zero M]

theorem sum_congr [Enumeration α] {f g : α → M} (h : ∀ a, f a = g a) : sum f = sum g := by
  unfold sum; rw [funext h]

variable [SumLaws M]

theorem sum_add [Enumeration α] (f g : α → M) : sum (fun a => f a + g a) = sum f + sum g :=
  sum_map_add f g _

theorem sum_zero [Enumeration α] {f : α → M} (h : ∀ a, f a = 0) : sum f = 0 :=
  sum_map_zero fun a _ => h a

/-- **A sum over a product is an iterated sum.** -/
theorem sum_prod [Enumeration α] [Enumeration β] (f : α × β → M) :
    sum f = sum fun a => sum fun b => f (a, b) := by
  unfold sum
  change ((prodList (elems (α := α)) (elems (α := β))).map f).sum = _
  unfold prodList
  rw [sum_map_flatMap]
  refine sum_map_congr fun a _ => ?_
  rw [List.map_map]
  rfl

theorem sum_eq_single [Enumeration α] [DecidableEq α] {f : α → M} (x : α)
    (h : ∀ a, a ≠ x → f a = 0) : sum f = f x :=
  sum_map_eq_single nodup (complete x) fun a _ => h a

end Sum

theorem sum_ite_one [Enumeration α] (p : α → Prop) [DecidablePred p] :
    sum (fun a => if p a then (1 : Nat) else 0) = count p := by
  unfold sum count
  rw [← sum_map_ite_one]
  refine sum_map_congr fun a _ => ?_
  cases Decidable.em (p a) with
  | inl h => rw [if_pos h, if_pos (decide_eq_true h)]
  | inr h => rw [if_neg h, if_neg (by rw [decide_eq_false h]; decide)]

/-- A count over a product is the sum of the counts over the rows. -/
theorem count_prod [Enumeration α] [Enumeration β] (P : α × β → Prop) [DecidablePred P] :
    count P = sum fun a => count fun b => P (a, b) := by
  rw [← sum_ite_one, sum_prod]
  exact sum_congr fun a => sum_ite_one _

theorem sum_le [Enumeration α] {f g : α → Int} (h : ∀ a, f a ≤ g a) : sum f ≤ sum g :=
  sum_map_le_sum_map fun a _ => h a

theorem sum_nonneg [Enumeration α] {f : α → Int} (h : ∀ a, 0 ≤ f a) : 0 ≤ sum f :=
  sum_map_nonneg fun a _ => h a

end TDLean.Core.Finite
