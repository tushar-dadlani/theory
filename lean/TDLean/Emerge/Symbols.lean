/-
  TDLean.Emerge.Symbols -- **S4: how many symbols distinction needs**.

  Words are lists over an alphabet. A code is *prefix-free* (self-delimiting) when no codeword is the beginning
  of another — so a reader can tell where an item ends without being told.
  **One symbol** (`Unit`): repetition alone.
  * `unary_no_delimit`: a prefix-free code over one symbol has **at most one** codeword — a single symbol cannot
    mark where one item ends and the next begins.
  * `unary_comm`: concatenation is commutative — a one-symbol channel keeps counts but **loses the order** of a
    succession of items (`unary_order_lost`).
  **Two symbols** (`Bool`): repetition plus a mark.
  * `code_split`, `code_prefix_free`: unary-with-terminator `1ⁿ0` is prefix-free, and sequences decode uniquely
    (`encSeq_inj`), so **order is preserved** (`order_preserved`).
  * `enc_split`, `enc_prefix_free`, `enc_inj`: **nesting** — binary trees (pairs of pairs …, the shape of
    definitions built from definitions) have a prefix-free two-symbol code (`1` = "pair", `0` = "atom").
  So, read as alphabet size: one symbol suffices for counting but not for delimitation or order; **two suffice
  for counting, delimitation, order and nesting**. The claim "three are needed" is **not** borne out in this
  reading; a third element appears only if the end of the word (the blank) is counted as a symbol.
-/

namespace TDLean.Emerge

variable {α ι : Type}

def IsPre (u v : List α) : Prop := ∃ w, u ++ w = v

def PrefixFree (c : ι → List α) : Prop := ∀ i j, IsPre (c i) (c j) → i = j

/-! ### One symbol -/

theorem unit_pre : ∀ u v : List Unit, u.length ≤ v.length → IsPre u v
  | [], v, _ => ⟨v, rfl⟩
  | () :: u, [], h => absurd h (by simp)
  | () :: u, () :: v, h => by
    obtain ⟨w, hw⟩ := unit_pre u v (by simp at h; omega)
    exact ⟨w, by rw [List.cons_append, hw]⟩

/-- **One symbol cannot delimit**: a prefix-free code over a single symbol identifies everything it codes. -/
theorem unary_no_delimit (c : ι → List Unit) (h : PrefixFree c) (i j : ι) : i = j := by
  cases Nat.le_total (c i).length (c j).length with
  | inl hl => exact h i j (unit_pre _ _ hl)
  | inr hl => exact (h j i (unit_pre _ _ hl)).symm

theorem unit_ext : ∀ u v : List Unit, u.length = v.length → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | () :: u, () :: v, h => by rw [unit_ext u v (Nat.succ.inj h)]

/-- **One symbol is commutative**: concatenation forgets order. -/
theorem unary_comm (u v : List Unit) : u ++ v = v ++ u :=
  unit_ext _ _ (by rw [List.length_append, List.length_append, Nat.add_comm])

/-- So no one-symbol encoding of items can tell `i, j` from `j, i`. -/
theorem unary_order_lost (c : ι → List Unit) (i j : ι) : c i ++ c j = c j ++ c i := unary_comm _ _

/-! ### Two symbols: delimitation and order -/

/-- Unary with a terminator: `1ⁿ0`. -/
def code : Nat → List Bool
  | 0 => [false]
  | n + 1 => true :: code n

theorem code_split : ∀ (m n : Nat) (r1 r2 : List Bool), code m ++ r1 = code n ++ r2 → m = n ∧ r1 = r2
  | 0, 0, r1, r2, h => ⟨rfl, List.cons.inj h |>.2⟩
  | 0, _ + 1, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | _ + 1, 0, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | m + 1, n + 1, r1, r2, h => by
    have := code_split m n r1 r2 (List.cons.inj h).2
    exact ⟨by rw [this.1], this.2⟩

/-- **Two symbols delimit**: the code is prefix-free. -/
theorem code_prefix_free : PrefixFree code := fun m n ⟨w, hw⟩ =>
  (code_split m n w [] (by rw [hw, List.append_nil])).1

/-- A succession of items, written one after another. -/
def encSeq : List Nat → List Bool
  | [] => []
  | n :: ns => code n ++ encSeq ns

theorem code_ne_nil (n : Nat) : code n ≠ [] := by cases n <;> simp [code]

/-- **Sequences decode uniquely.** -/
theorem encSeq_inj : ∀ xs ys : List Nat, encSeq xs = encSeq ys → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by
    simp only [encSeq] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (code_ne_nil y)
  | x :: _, [], h => by
    simp only [encSeq] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (code_ne_nil x)
  | x :: xs, y :: ys, h => by
    obtain ⟨e1, e2⟩ := code_split x y _ _ h
    rw [e1, encSeq_inj xs ys e2]

/-- **Two symbols preserve order.** -/
theorem order_preserved (m n : Nat) (h : encSeq [m, n] = encSeq [n, m]) : m = n := by
  have := encSeq_inj _ _ h
  exact (List.cons.inj this).1

/-! ### Two symbols: nesting -/

/-- Binary trees: atoms and pairs. -/
inductive BT where
  | leaf
  | node (l r : BT)

/-- Prefix (Łukasiewicz) code: `1` = pair, `0` = atom. -/
def enc : BT → List Bool
  | .leaf => [false]
  | .node l r => true :: (enc l ++ enc r)

theorem enc_split : ∀ (t1 t2 : BT) (r1 r2 : List Bool), enc t1 ++ r1 = enc t2 ++ r2 → t1 = t2 ∧ r1 = r2
  | .leaf, .leaf, r1, r2, h => ⟨rfl, (List.cons.inj h).2⟩
  | .leaf, .node _ _, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | .node _ _, .leaf, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | .node l r, .node l' r', r1, r2, h => by
    have h1 : enc l ++ (enc r ++ r1) = enc l' ++ (enc r' ++ r2) := by
      have := (List.cons.inj h).2
      change (enc l ++ enc r) ++ r1 = (enc l' ++ enc r') ++ r2 at this
      rw [List.append_assoc, List.append_assoc] at this; exact this
    obtain ⟨el, h2⟩ := enc_split l l' _ _ h1
    obtain ⟨er, h3⟩ := enc_split r r' _ _ h2
    exact ⟨by rw [el, er], h3⟩

/-- **Nesting with two symbols**: the tree code is prefix-free ... -/
theorem enc_prefix_free : PrefixFree enc := fun t1 t2 ⟨w, hw⟩ =>
  (enc_split t1 t2 w [] (by rw [hw, List.append_nil])).1

/-- ... and injective. -/
theorem enc_inj (t1 t2 : BT) (h : enc t1 = enc t2) : t1 = t2 :=
  (enc_split t1 t2 [] [] (by rw [List.append_nil, List.append_nil, h])).1

/-- With two symbols concatenation is not commutative. -/
theorem bool_noncomm : [true] ++ [false] ≠ [false] ++ [true] := by decide

end TDLean.Emerge
