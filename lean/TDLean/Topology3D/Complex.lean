/-
  TDLean.Topology3D.Complex -- list-coded simplicial complexes (milestone M2 of docs/poincare_scoping.md).

  A complex is a vertex bound `n` and a `List` of facets, each facet a strictly increasing `List Nat`.
  Everything is computed with `List`/`Bool` (no `Finset`/`Fintype`, whose `decide` instances and many lemmas
  pull in `Classical.choice`). Each Boolean check comes with a reflection lemma to its `Prop` meaning.

  Only Lean core is imported.
-/

namespace TDLean.Topology3D

/-! ### Basic list utilities -/

/-- Membership test on `List Nat` (structural, kernel-friendly). -/
def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => x == y || memN x ys

theorem memN_iff (x : Nat) (l : List Nat) : memN x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons y ys ih =>
    simp only [memN, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]

/-- `s ⊆ t` as a Boolean. -/
def subN (s t : List Nat) : Bool := s.all (fun x => memN x t)

theorem subN_iff (s t : List Nat) : subN s t = true ↔ ∀ x ∈ s, x ∈ t := by
  simp only [subN, List.all_eq_true, memN_iff]

/-- Equality test on `List Nat`. -/
def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && eqL xs ys
  | _, _ => false

theorem eqL_iff : ∀ (s t : List Nat), eqL s t = true ↔ s = t
  | [], [] => by simp [eqL]
  | [], _ :: _ => by simp [eqL]
  | _ :: _, [] => by simp [eqL]
  | x :: xs, y :: ys => by
    simp only [eqL, Bool.and_eq_true, beq_iff_eq, eqL_iff xs ys, List.cons.injEq]

/-- Membership of a simplex in a list of simplices. -/
def memL (s : List Nat) : List (List Nat) → Bool
  | [] => false
  | t :: ts => eqL s t || memL s ts

theorem memL_iff (s : List Nat) (l : List (List Nat)) : memL s l = true ↔ s ∈ l := by
  induction l with
  | nil => simp [memL]
  | cons t ts ih => simp only [memL, Bool.or_eq_true, eqL_iff, ih, List.mem_cons]

/-- Remove duplicates (keeps the first occurrence). -/
def dedupL : List (List Nat) → List (List Nat)
  | [] => []
  | s :: ss => if memL s ss then dedupL ss else s :: dedupL ss

theorem mem_dedupL (s : List Nat) (l : List (List Nat)) : s ∈ dedupL l ↔ s ∈ l := by
  induction l with
  | nil => simp [dedupL]
  | cons t ts ih =>
    unfold dedupL
    cases h : memL t ts with
    | true =>
      simp only [ite_true, ih, List.mem_cons]
      have ht : t ∈ ts := (memL_iff t ts).1 h
      constructor
      · intro hs; exact Or.inr hs
      · intro hs; cases hs with
        | inl e => exact e ▸ ht
        | inr e => exact e
    | false => simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]

/-- Remove duplicates from a `List Nat`. -/
def dedupN : List Nat → List Nat
  | [] => []
  | x :: xs => if memN x xs then dedupN xs else x :: dedupN xs

theorem mem_dedupN (x : Nat) (l : List Nat) : x ∈ dedupN l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupN]
  | cons y ys ih =>
    unfold dedupN
    cases h : memN y ys with
    | true =>
      simp only [ite_true, ih, List.mem_cons]
      have hy : y ∈ ys := (memN_iff y ys).1 h
      constructor
      · intro hs; exact Or.inr hs
      · intro hs; cases hs with
        | inl e => exact e ▸ hy
        | inr e => exact e
    | false => simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]

/-- Number of entries of `l` satisfying `p`. -/
def countP {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

/-- All `k`-element sublists (order preserved). On a strictly increasing list these are the
`k`-faces in increasing order. -/
def subs {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subs k xs).map (x :: ·) ++ subs (k + 1) xs

theorem length_of_mem_subs {α : Type} :
    ∀ (k : Nat) (l : List α) (s : List α), s ∈ subs k l → s.length = k
  | 0, _, s, h => by simp [subs] at h; subst h; rfl
  | _ + 1, [], s, h => by simp [subs] at h
  | k + 1, x :: xs, s, h => by
    simp only [subs, List.mem_append, List.mem_map] at h
    cases h with
    | inl h =>
      obtain ⟨u, hu, rfl⟩ := h
      simp only [List.length_cons, length_of_mem_subs k xs u hu]
    | inr h => exact length_of_mem_subs (k + 1) xs s h

theorem sub_of_mem_subs {α : Type} :
    ∀ (k : Nat) (l : List α) (s : List α), s ∈ subs k l → ∀ y ∈ s, y ∈ l
  | 0, _, s, h, y, hy => by simp [subs] at h; subst h; simp at hy
  | _ + 1, [], s, h, _, _ => by simp [subs] at h
  | k + 1, x :: xs, s, h, y, hy => by
    simp only [subs, List.mem_append, List.mem_map] at h
    cases h with
    | inl h =>
      obtain ⟨u, hu, rfl⟩ := h
      simp only [List.mem_cons] at hy ⊢
      cases hy with
      | inl e => exact Or.inl e
      | inr e => exact Or.inr (sub_of_mem_subs k xs u hu y e)
    | inr h => exact List.mem_cons_of_mem x (sub_of_mem_subs (k + 1) xs s h y hy)

/-- `[0, 1, …, n-1]`, structurally. -/
def rangeL : Nat → List Nat
  | 0 => []
  | n + 1 => rangeL n ++ [n]

theorem mem_rangeL (n x : Nat) : x ∈ rangeL n ↔ x < n := by
  induction n with
  | zero => simp [rangeL]
  | succ n ih =>
    simp only [rangeL, List.mem_append, ih, List.mem_singleton]
    exact ⟨fun h => h.elim (fun h => Nat.lt_succ_of_lt h) (fun h => h ▸ Nat.lt_succ_self n),
      fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inl Or.inr⟩

/-- Strictly increasing. -/
def incr : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => decide (x < y) && incr (y :: ys)

/-- Insert into an increasing list (keeps it increasing; duplicates kept). -/
def insN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insN x ys

/-- Insertion sort on `List Nat`. -/
def sortN : List Nat → List Nat
  | [] => []
  | x :: xs => insN x (sortN xs)

theorem mem_insN (x z : Nat) (l : List Nat) : z ∈ insN x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insN]
  | cons y ys ih =>
    unfold insN
    cases Nat.decLe x y with
    | isTrue h => simp only [h, ite_true, List.mem_cons]
    | isFalse h =>
      simp only [h, ite_false, List.mem_cons, ih]
      constructor
      · intro h'; cases h' with
        | inl e => exact Or.inr (Or.inl e)
        | inr e => cases e with
          | inl e => exact Or.inl e
          | inr e => exact Or.inr (Or.inr e)
      · intro h'; cases h' with
        | inl e => exact Or.inr (Or.inl e)
        | inr e => cases e with
          | inl e => exact Or.inl e
          | inr e => exact Or.inr (Or.inr e)

theorem mem_sortN (z : Nat) (l : List Nat) : z ∈ sortN l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih => simp only [sortN, mem_insN, ih, List.mem_cons]

/-- Lexicographic `≤` on `List Nat`. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x < y) || (x == y && lexLe xs ys)

/-- Insert a simplex into a lex-sorted list. -/
def insL (s : List Nat) : List (List Nat) → List (List Nat)
  | [] => [s]
  | t :: ts => if lexLe s t then s :: t :: ts else t :: insL s ts

/-- Insertion sort of a list of simplices. -/
def sortL : List (List Nat) → List (List Nat)
  | [] => []
  | s :: ss => insL s (sortL ss)

theorem mem_insL (s z : List Nat) (l : List (List Nat)) : z ∈ insL s l ↔ z = s ∨ z ∈ l := by
  induction l with
  | nil => simp [insL]
  | cons t ts ih =>
    unfold insL
    cases lexLe s t with
    | true => simp only [ite_true, List.mem_cons]
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]
      constructor
      · intro h'; cases h' with
        | inl e => exact Or.inr (Or.inl e)
        | inr e => cases e with
          | inl e => exact Or.inl e
          | inr e => exact Or.inr (Or.inr e)
      · intro h'; cases h' with
        | inl e => exact Or.inr (Or.inl e)
        | inr e => cases e with
          | inl e => exact Or.inl e
          | inr e => exact Or.inr (Or.inr e)

theorem mem_sortL (z : List Nat) (l : List (List Nat)) : z ∈ sortL l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortL]
  | cons x xs ih => simp only [sortL, mem_insL, ih, List.mem_cons]

/-- Remove every occurrence of `s` from a list of simplices. -/
def removeL (s : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | t :: ts => if eqL s t then removeL s ts else t :: removeL s ts

/-- Remove all simplices of `r` from `l`. -/
def removeAllL (r l : List (List Nat)) : List (List Nat) := l.filter (fun t => !memL t r)

/-- Erase a vertex from a simplex. -/
def eraseN (v : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == v then eraseN v xs else x :: eraseN v xs

/-! ### Complexes -/

/-- A list-coded complex: vertices are `0, …, n-1`; `facets` is a list of simplices, each a strictly
increasing list of vertices. For a 3-dimensional complex the facets are the tetrahedra. Faces are
implicit (closed under faces). -/
structure Cx where
  n : Nat
  facets : List (List Nat)

namespace Cx

/-- The `k`-element faces (i.e. the `(k-1)`-simplices) of the complex, without repetition. -/
def faces (K : Cx) (k : Nat) : List (List Nat) := dedupL (K.facets.flatMap (subs k))

/-- Edges (1-simplices), each a sorted pair. -/
def edges (K : Cx) : List (List Nat) := K.faces 2

/-- Triangles (2-simplices). -/
def triangles (K : Cx) : List (List Nat) := K.faces 3

/-- The vertices that actually occur in a facet. -/
def verts (K : Cx) : List Nat := dedupN K.facets.flatten

/-- Facets containing `v`. -/
def star (K : Cx) (v : Nat) : List (List Nat) := K.facets.filter (memN v)

/-- The link of vertex `v`: facets containing `v`, with `v` erased. -/
def link (K : Cx) (v : Nat) : Cx := ⟨K.n, (K.star v).map (eraseN v)⟩

/-- Number of facets containing a given simplex. -/
def degree (K : Cx) (s : List Nat) : Nat := countP (subN s) K.facets

end Cx

theorem mem_faces (K : Cx) (k : Nat) (s : List Nat) :
    s ∈ K.faces k ↔ ∃ t ∈ K.facets, s ∈ subs k t := by
  simp only [Cx.faces, mem_dedupL, List.mem_flatMap]

theorem mem_verts (K : Cx) (v : Nat) : v ∈ K.verts ↔ ∃ t ∈ K.facets, v ∈ t := by
  simp only [Cx.verts, mem_dedupN, List.mem_flatten]

theorem mem_star (K : Cx) (v : Nat) (t : List Nat) : t ∈ K.star v ↔ t ∈ K.facets ∧ v ∈ t := by
  simp only [Cx.star, List.mem_filter, memN_iff]

theorem mem_link (K : Cx) (v : Nat) (s : List Nat) :
    s ∈ (K.link v).facets ↔ ∃ t ∈ K.facets, v ∈ t ∧ eraseN v t = s := by
  simp only [Cx.link, List.mem_map, mem_star]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h1, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩

/-! ### Well-formedness -/

/-- Every facet is strictly increasing, has `d+1` vertices, all `< n`, and facets are distinct. -/
def wellFormed (K : Cx) (d : Nat) : Bool :=
  K.facets.all (fun t => incr t && t.length == d + 1 && t.all (fun x => decide (x < K.n))) &&
  (dedupL K.facets).length == K.facets.length

theorem wellFormed_facet {K : Cx} {d : Nat} (h : wellFormed K d = true) {t : List Nat}
    (ht : t ∈ K.facets) : incr t = true ∧ t.length = d + 1 ∧ ∀ x ∈ t, x < K.n := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h.1 t ht
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

end TDLean.Topology3D
