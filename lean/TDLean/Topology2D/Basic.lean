/-
  TDLean.Topology2D.Basic -- list and face combinatorics for the 2-dimensional Poincaré pilot.

  Everything here is choice-free (`[propext, Quot.sound]` at most).  Many core/Mathlib list
  lemmas about `List.erase`, `List.Perm` and `Nodup.mem_erase_iff` pull in `Classical.choice`,
  so this file re-proves the few facts we need for a hand-rolled `rem a l := l.filter (· != a)`,
  a hand-rolled `nub` (dedup) and xor-sums `sx` over lists.

  Faces are sorted triples `(a, b, c)` with `a < b < c`; `mk a b c` sorts three labels.  All
  reasoning about faces goes through the membership test `memF`, and the boundary vector `bv f`
  of a face (the F₂-indicator of its three edges, edges being normalised pairs `(x, y)`, `x < y`).
-/
import Mathlib.Logic.Relation

namespace TDLean.Topology2D

/-! ## Bool helpers -/

theorem bxor_self (a : Bool) : (a ^^ a) = false := by cases a <;> rfl

/-! ## xor sums over lists -/

/-- `sx l g` is the parity (xor) of the values `g a` for `a ∈ l` (with multiplicity). -/
def sx {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: l, g => (g a ^^ sx l g)

@[simp] theorem sx_nil {α : Type} (g : α → Bool) : sx [] g = false := rfl
@[simp] theorem sx_cons {α : Type} (a : α) (l : List α) (g : α → Bool) :
    sx (a :: l) g = (g a ^^ sx l g) := rfl

theorem sx_append {α : Type} (l l' : List α) (g : α → Bool) :
    sx (l ++ l') g = (sx l g ^^ sx l' g) := by
  induction l with
  | nil => show sx l' g = (false ^^ sx l' g); cases sx l' g <;> rfl
  | cons a l ih =>
    show (g a ^^ sx (l ++ l') g) = ((g a ^^ sx l g) ^^ sx l' g)
    rw [ih]; cases g a <;> cases sx l g <;> cases sx l' g <;> rfl

theorem sx_zero {α : Type} (l : List α) (g : α → Bool) (h : ∀ a ∈ l, g a = false) :
    sx l g = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (g a ^^ sx l g) = false
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]; rfl

theorem sx_congr {α : Type} (l : List α) (g g' : α → Bool) (h : ∀ a ∈ l, g a = g' a) :
    sx l g = sx l g' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (g a ^^ sx l g) = (g' a ^^ sx l g')
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sx_xor {α : Type} (l : List α) (g g' : α → Bool) :
    sx l (fun a => g a ^^ g' a) = (sx l g ^^ sx l g') := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((g a ^^ g' a) ^^ sx l (fun a => g a ^^ g' a)) = ((g a ^^ sx l g) ^^ (g' a ^^ sx l g'))
    rw [ih]; cases g a <;> cases g' a <;> cases sx l g <;> cases sx l g' <;> rfl

theorem sx_and_right {α : Type} (l : List α) (g : α → Bool) (k : Bool) :
    sx l (fun a => g a && k) = (sx l g && k) := by
  induction l with
  | nil => cases k <;> rfl
  | cons a l ih =>
    show ((g a && k) ^^ sx l (fun a => g a && k)) = ((g a ^^ sx l g) && k)
    rw [ih]; cases g a <;> cases k <;> cases sx l g <;> rfl

theorem sx_and_left {α : Type} (l : List α) (g : α → Bool) (k : Bool) :
    sx l (fun a => k && g a) = (k && sx l g) := by
  induction l with
  | nil => cases k <;> rfl
  | cons a l ih =>
    show ((k && g a) ^^ sx l (fun a => k && g a)) = (k && (g a ^^ sx l g))
    rw [ih]; cases g a <;> cases k <;> cases sx l g <;> rfl

theorem sx_swap {α β : Type} (l : List α) (m : List β) (h : α → β → Bool) :
    sx l (fun a => sx m (h a)) = sx m (fun b => sx l (fun a => h a b)) := by
  induction l with
  | nil => exact (sx_zero m _ (fun _ _ => rfl)).symm
  | cons a l ih =>
    show (sx m (h a) ^^ sx l (fun a => sx m (h a))) = sx m (fun b => (h a b ^^ sx l (fun a => h a b)))
    rw [ih, sx_xor]

/-- Restricting a sum to a filter that keeps every nonzero term. -/
theorem sx_filter {α : Type} (l : List α) (p g : α → Bool)
    (h : ∀ a ∈ l, p a = false → g a = false) : sx l g = sx (l.filter p) g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [List.filter_cons]
    cases hp : p a
    · show (g a ^^ sx l g) = sx (l.filter p) g
      rw [h a List.mem_cons_self hp, ih']; cases sx (l.filter p) g <;> rfl
    · show (g a ^^ sx l g) = (g a ^^ sx (l.filter p) g)
      rw [ih']

theorem sx_and_filter {α : Type} (l : List α) (p g : α → Bool) :
    sx l (fun a => p a && g a) = sx (l.filter p) g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    cases hp : p a
    · show ((p a && g a) ^^ sx l (fun a => p a && g a)) = sx (l.filter p) g
      rw [hp, ih]; cases sx (l.filter p) g <;> rfl
    · show ((p a && g a) ^^ sx l (fun a => p a && g a)) = (g a ^^ sx (l.filter p) g)
      rw [hp, ih]; rfl

/-! ## `rem`: removal of one element by filtering -/

/-- `rem a l` removes every occurrence of `a` from `l`. -/
def rem {α : Type} [DecidableEq α] (a : α) (l : List α) : List α := l.filter (fun x => x != a)

theorem mem_rem {α : Type} [DecidableEq α] {a x : α} {l : List α} :
    x ∈ rem a l ↔ x ∈ l ∧ x ≠ a := by
  unfold rem
  rw [List.mem_filter, bne_iff_ne]

theorem nodup_rem {α : Type} [DecidableEq α] (a : α) {l : List α} (h : l.Nodup) :
    (rem a l).Nodup := h.filter _

theorem rem_of_not_mem {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∉ l) :
    rem a l = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b ≠ a := fun e => h (e ▸ List.mem_cons_self)
    have hl : a ∉ l := fun e => h (List.mem_cons_of_mem b e)
    unfold rem at ih ⊢
    rw [List.filter_cons, if_pos (bne_iff_ne.2 hb), ih hl]

theorem rem_cons_ne {α : Type} [DecidableEq α] {a b : α} (l : List α) (h : b ≠ a) :
    rem a (b :: l) = b :: rem a l := by
  unfold rem; rw [List.filter_cons, if_pos (bne_iff_ne.2 h)]

theorem rem_cons_self {α : Type} [DecidableEq α] (a : α) (l : List α) :
    rem a (a :: l) = rem a l := by
  unfold rem; rw [List.filter_cons, if_neg (by simp)]

theorem sx_rem {α : Type} [DecidableEq α] (g : α → Bool) {a : α} {l : List α}
    (hn : l.Nodup) (ha : a ∈ l) : sx l g = (g a ^^ sx (rem a l) g) := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.nodup_cons] at hn
    by_cases hb : b = a
    · subst hb
      rw [rem_cons_self, rem_of_not_mem hn.1]; rfl
    · have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm hb
        · exact e
      rw [rem_cons_ne l hb]
      show (g b ^^ sx l g) = (g a ^^ (g b ^^ sx (rem a l) g))
      rw [ih hn.2 ha']; cases g a <;> cases g b <;> cases sx (rem a l) g <;> rfl

theorem length_rem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hn : l.Nodup) (ha : a ∈ l) : (rem a l).length + 1 = l.length := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.nodup_cons] at hn
    by_cases hb : b = a
    · subst hb
      rw [rem_cons_self, rem_of_not_mem hn.1]; rfl
    · have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm hb
        · exact e
      rw [rem_cons_ne l hb, List.length_cons, ih hn.2 ha']; rfl

/-- Two duplicate-free lists with the same members have the same xor-sums. -/
theorem sx_same {α : Type} [DecidableEq α] (g : α → Bool) :
    ∀ {l l' : List α}, l.Nodup → l'.Nodup → (∀ x, x ∈ l ↔ x ∈ l') → sx l g = sx l' g
  | [], l', _, _, h => by
    cases l' with
    | nil => rfl
    | cons b l' => exact absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | a :: l, l', hn, hn', h => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l' := (h a).1 List.mem_cons_self
    rw [sx_rem g hn' ha]
    show (g a ^^ sx l g) = (g a ^^ sx (rem a l') g)
    rw [sx_same g hn.2 (nodup_rem a hn') (fun x => by
      rw [mem_rem]
      constructor
      · intro hx
        exact ⟨(h x).1 (List.mem_cons_of_mem a hx), fun e => hn.1 (e ▸ hx)⟩
      · rintro ⟨hx, hxa⟩
        rcases List.mem_cons.1 ((h x).2 hx) with e | e
        · exact absurd e hxa
        · exact e)]

/-- Two duplicate-free lists with the same members have the same length. -/
theorem length_same {α : Type} [DecidableEq α] :
    ∀ {l l' : List α}, l.Nodup → l'.Nodup → (∀ x, x ∈ l ↔ x ∈ l') → l.length = l'.length
  | [], l', _, _, h => by
    cases l' with
    | nil => rfl
    | cons b l' => exact absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | a :: l, l', hn, hn', h => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l' := (h a).1 List.mem_cons_self
    rw [← length_rem hn' ha, List.length_cons]
    congr 1
    exact length_same hn.2 (nodup_rem a hn') (fun x => by
      rw [mem_rem]
      constructor
      · intro hx
        exact ⟨(h x).1 (List.mem_cons_of_mem a hx), fun e => hn.1 (e ▸ hx)⟩
      · rintro ⟨hx, hxa⟩
        rcases List.mem_cons.1 ((h x).2 hx) with e | e
        · exact absurd e hxa
        · exact e)

/-- Sums over two duplicate-free lists agree if they contain the same nonzero terms. -/
theorem sx_support {α : Type} [DecidableEq α] (g : α → Bool) {l l' : List α}
    (hn : l.Nodup) (hn' : l'.Nodup) (h : ∀ x, g x = true → (x ∈ l ↔ x ∈ l')) :
    sx l g = sx l' g := by
  rw [sx_filter l g g (fun _ _ e => e), sx_filter l' g g (fun _ _ e => e)]
  refine sx_same g (hn.filter g) (hn'.filter g) (fun x => ?_)
  rw [List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨hx, hg⟩; exact ⟨(h x hg).1 hx, hg⟩
  · rintro ⟨hx, hg⟩; exact ⟨(h x hg).2 hx, hg⟩

/-- Picking out one coordinate. -/
theorem sx_pick {α : Type} [DecidableEq α] (g : α → Bool) (b : α) {l : List α}
    (hn : l.Nodup) (hb : b ∈ l) : sx l (fun a => g a && decide (b = a)) = g b := by
  rw [sx_rem _ hn hb, sx_zero (rem b l) _ (fun a ha => by
    have := (mem_rem.1 ha).2
    simp [Ne.symm this])]
  simp

theorem sx_pick_out {α : Type} [DecidableEq α] (g : α → Bool) (b : α) {l : List α}
    (hb : b ∉ l) : sx l (fun a => g a && decide (b = a)) = false :=
  sx_zero l _ (fun a ha => by
    have : b ≠ a := fun e => hb (e ▸ ha)
    simp [this])

/-- A duplicate-free list of length two containing two distinct elements. -/
theorem two_list {α : Type} {l : List α} (hn : l.Nodup) (hl : l.length = 2) {f g : α}
    (hf : f ∈ l) (hg : g ∈ l) (hfg : f ≠ g) :
    (∀ K : α → Bool, sx l K = (K f ^^ K g)) ∧ ∀ h ∈ l, h = f ∨ h = g := by
  match l, hl with
  | [x, y], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
    refine ⟨fun K => ?_, fun h hh => ?_⟩
    · show (K x ^^ (K y ^^ false)) = (K f ^^ K g)
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
      · exact absurd rfl hfg
      · cases K f <;> cases K g <;> rfl
      · cases K f <;> cases K g <;> rfl
      · exact absurd rfl hfg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
      · exact absurd rfl hfg
      · exact hh
      · exact hh.symm
      · exact absurd rfl hfg

/-- In a duplicate-free list of length two, every member has a different partner. -/
theorem two_other {α : Type} {l : List α} (hn : l.Nodup) (hl : l.length = 2) {f : α}
    (hf : f ∈ l) : ∃ g ∈ l, g ≠ f := by
  match l, hl with
  | [x, y], _ =>
    have hxy : x ≠ y := by
      intro e; subst e; simp at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨y, by simp, Ne.symm hxy⟩
    · exact ⟨x, by simp, hxy⟩

/-! ## `nub`: a choice-free dedup -/

/-- Boolean membership. -/
def memB {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | b :: l => decide (a = b) || memB a l

theorem memB_iff {α : Type} [DecidableEq α] (a : α) (l : List α) : memB a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons b l ih => simp [memB, ih]

/-- Order-preserving dedup (keeps last occurrences). -/
def nub {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if memB a (nub l) then nub l else a :: nub l

theorem mem_nub {α : Type} [DecidableEq α] (l : List α) : ∀ x, x ∈ nub l ↔ x ∈ l := by
  induction l with
  | nil => intro x; simp [nub]
  | cons a l ih =>
    intro x
    unfold nub
    split
    · rename_i h
      rw [memB_iff, ih] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact h
        · exact hx
    · rw [List.mem_cons, ih, List.mem_cons]

theorem nodup_nub {α : Type} [DecidableEq α] (l : List α) : (nub l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    unfold nub
    split
    · exact ih
    · rename_i h
      rw [List.nodup_cons]
      refine ⟨fun hm => h ?_, ih⟩
      rw [memB_iff]; exact hm

/-! ## finite choice -/

theorem fin_choice {α β : Type} [DecidableEq α] [Inhabited β] (P : α → β → Prop) :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) → ∃ f : α → β, ∀ a ∈ l, P a (f a)
  | [], _ => ⟨fun _ => default, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨f, hf⟩ := fin_choice P l (fun b hb => h b (List.mem_cons_of_mem a hb))
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    refine ⟨fun x => if x = a then b else f x, fun x hx => ?_⟩
    by_cases e : x = a
    · subst e; simp only [if_true]; exact hb
    · simp only [e, if_false]
      rcases List.mem_cons.1 hx with e' | e'
      · exact absurd e' e
      · exact hf x e'

/-! ## Faces -/

/-- A face: a sorted triple of vertex labels. -/
abbrev Face := Nat × Nat × Nat

/-- Vertex `x` lies on face `f`. -/
def memF (x : Nat) (f : Face) : Bool := decide (x = f.1) || decide (x = f.2.1) || decide (x = f.2.2)

/-- A well-formed face: strictly sorted. -/
def okF (f : Face) : Prop := f.1 < f.2.1 ∧ f.2.1 < f.2.2

/-- The face spanned by three labels (sorted). -/
def mk (a b c : Nat) : Face :=
  if a ≤ b then
    if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

theorem memF_mk (x a b c : Nat) : memF x (mk a b c) = (decide (x = a) || decide (x = b) || decide (x = c)) := by
  unfold mk
  split <;> split <;> (try split) <;> simp only [memF] <;>
    cases decide (x = a) <;> cases decide (x = b) <;> cases decide (x = c) <;> rfl

theorem okF_mk {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : okF (mk a b c) := by
  unfold mk okF
  split <;> split <;> (try split) <;> refine ⟨?_, ?_⟩ <;> simp only <;> omega

theorem memF_iff (x : Nat) (f : Face) : memF x f = true ↔ x = f.1 ∨ x = f.2.1 ∨ x = f.2.2 := by
  simp [memF, Bool.or_eq_true, or_assoc]

theorem face_ext {f g : Face} (hf : okF f) (hg : okF g) (h : ∀ x, memF x f = memF x g) :
    f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  unfold okF at hf hg
  simp only at hf hg
  have ha := (memF_iff a (a', b', c')).1 ((h a).symm ▸ (memF_iff a (a, b, c)).2 (Or.inl rfl))
  have hb := (memF_iff b (a', b', c')).1 ((h b).symm ▸ (memF_iff b (a, b, c)).2 (Or.inr (Or.inl rfl)))
  have hc := (memF_iff c (a', b', c')).1 ((h c).symm ▸ (memF_iff c (a, b, c)).2 (Or.inr (Or.inr rfl)))
  have ha' := (memF_iff a' (a, b, c)).1 ((h a') ▸ (memF_iff a' (a', b', c')).2 (Or.inl rfl))
  have hb' := (memF_iff b' (a, b, c)).1 ((h b') ▸ (memF_iff b' (a', b', c')).2 (Or.inr (Or.inl rfl)))
  have hc' := (memF_iff c' (a, b, c)).1 ((h c') ▸ (memF_iff c' (a', b', c')).2 (Or.inr (Or.inr rfl)))
  simp only at ha hb hc ha' hb' hc'
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  have e3 : c = c' := by omega
  rw [e1, e2, e3]

/-- A well-formed face is determined by its three (distinct) vertices. -/
theorem eq_mk {f : Face} (hf : okF f) {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x, memF x f = (decide (x = a) || decide (x = b) || decide (x = c))) : f = mk a b c :=
  face_ext hf (okF_mk hab hac hbc) (fun x => by rw [h, memF_mk])

theorem mk_eq_mk {a b c a' b' c' : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (h : ∀ x, (decide (x = a) || decide (x = b) || decide (x = c)) = (decide (x = a') || decide (x = b') || decide (x = c'))) :
    mk a b c = mk a' b' c' :=
  face_ext (okF_mk hab hac hbc) (okF_mk hab' hac' hbc') (fun x => by rw [memF_mk, memF_mk, h])

/-! ## Edges and boundary vectors -/

/-- The F₂ boundary of a face: indicator of its three normalised edges. -/
def bv (f : Face) (p : Nat × Nat) : Bool := decide (p.1 < p.2) && memF p.1 f && memF p.2 f

/-- The three normalised edges of a face. -/
def fe (f : Face) : List (Nat × Nat) := [(f.1, f.2.1), (f.1, f.2.2), (f.2.1, f.2.2)]

/-- The three vertices of a face. -/
def fv (f : Face) : List Nat := [f.1, f.2.1, f.2.2]

theorem mem_fv (x : Nat) (f : Face) : x ∈ fv f ↔ memF x f = true := by
  rw [memF_iff]; simp [fv]

theorem mem_fe {f : Face} (hf : okF f) (p : Nat × Nat) : p ∈ fe f ↔ bv f p = true := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨x, y⟩ := p
  unfold okF at hf
  simp only at hf
  obtain ⟨h1, h2⟩ := hf
  constructor
  · intro h
    simp only [fe, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    unfold bv memF
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : x < y := h1
      simp [this]
    · have : x < y := Nat.lt_trans h1 h2
      simp [this]
    · have : x < y := h2
      simp [this]
  · intro h
    simp only [bv, Bool.and_eq_true, decide_eq_true_eq, memF_iff] at h
    obtain ⟨⟨hxy, hx⟩, hy⟩ := h
    simp only [fe, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | exact (show False by omega).elim

theorem nodup_fe {f : Face} (hf : okF f) : (fe f).Nodup := by
  obtain ⟨a, b, c⟩ := f
  unfold okF at hf
  simp only at hf
  obtain ⟨h1, h2⟩ := hf
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨List.not_mem_nil,
    List.nodup_nil⟩⟩⟩
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    omega

/-- Normalised pair. -/
def np (x y : Nat) : Nat × Nat := if x < y then (x, y) else (y, x)

theorem bv_np (f : Face) {x y : Nat} (h : x ≠ y) : bv f (np x y) = (memF x f && memF y f) := by
  unfold np bv
  split
  · rename_i hxy; simp [hxy]
  · rename_i hxy
    have : y < x := by omega
    simp only [this, decide_true, Bool.true_and]
    cases memF x f <;> cases memF y f <;> rfl

theorem np_lt {x y : Nat} (h : x ≠ y) : (np x y).1 < (np x y).2 := by
  unfold np; split <;> simp only <;> omega

theorem bv_out {f : Face} {p : Nat × Nat} {w : Nat} (h : p.1 = w ∨ p.2 = w)
    (hw : memF w f = false) : bv f p = false := by
  unfold bv
  rcases h with h | h <;> rw [h, hw] <;> simp

/-- Boolean core of the tetrahedron identity. -/
theorem tet_bool : ∀ A B C D A' B' C' D' : Bool,
    (A && B) = false → (A && C) = false → (A && D) = false →
    (B && C) = false → (B && D) = false → (C && D) = false →
    (A' && B') = false → (A' && C') = false → (A' && D') = false →
    (B' && C') = false → (B' && D') = false → (C' && D') = false →
    (A && A') = false → (B && B') = false → (C && C') = false → (D && D') = false →
    ((((A || B || C) && (A' || B' || C')) ^^ ((A || B || D) && (A' || B' || D'))) ^^
      (((A || C || D) && (A' || C' || D')) ^^ ((B || C || D) && (B' || C' || D')))) = false := by
  decide

theorem dec_and_dec {x a b : Nat} (h : a ≠ b) : (decide (x = a) && decide (x = b)) = false := by
  by_cases h1 : x = a
  · subst h1; simp [h]
  · simp [h1]

theorem dec_and_dec' {x y a : Nat} (h : x ≠ y) : (decide (x = a) && decide (y = a)) = false := by
  by_cases h1 : x = a
  · subst h1; simp [Ne.symm h]
  · simp [h1]

/-- The boundary of the boundary of a tetrahedron vanishes: the four face boundaries of a
tetrahedron `abcd` sum to zero (mod 2). -/
theorem tet_bv {a b c d : Nat} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (p : Nat × Nat) :
    ((bv (mk a b c) p ^^ bv (mk a b d) p) ^^ (bv (mk a c d) p ^^ bv (mk b c d) p)) = false := by
  obtain ⟨x, y⟩ := p
  unfold bv
  simp only [memF_mk]
  by_cases hxy : x < y
  · have hne : x ≠ y := by omega
    simp only [hxy, decide_true, Bool.true_and]
    exact tet_bool _ _ _ _ _ _ _ _ (dec_and_dec hab) (dec_and_dec hac) (dec_and_dec had)
      (dec_and_dec hbc) (dec_and_dec hbd) (dec_and_dec hcd) (dec_and_dec hab) (dec_and_dec hac)
      (dec_and_dec had) (dec_and_dec hbc) (dec_and_dec hbd) (dec_and_dec hcd)
      (dec_and_dec' hne) (dec_and_dec' hne) (dec_and_dec' hne) (dec_and_dec' hne)
  · simp [hxy]

end TDLean.Topology2D
