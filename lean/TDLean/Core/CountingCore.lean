import TDLean.Core.ArithmeticCore

/-!
# Cardinality invariance for collections, without `Classical.choice`

`Bridge.count_eq_of_matching` ("matched collections have the same count") goes through mathlib's
`Fintype.card`, and mathlib's `Fin.fintype` already depends on `Classical.choice` (LEDGER §2,
"Where `Classical.choice` enters"). This module proves it again, importing no mathlib and using
no choice:

* `pigeonhole`: a map injective on `[0, n)` with values below `m` forces `n ≤ m`. Induction on
  `n`: drop the last point and shift the values above its image down by one -- no inverse is
  built.
* `enum A : Matching A.Point (Fin A.count)`: an explicit enumeration of the points, by offset for
  `join` and by `i · b + j` / divmod for `grid` (mathlib's `finSumFinEquiv`, `finProdFinEquiv`
  are not used).
* `count_eq_of_matching`, `matchOfCount`: cardinality invariance and its converse.
* `removal_count_eq`, `remainder_unique`, `removal_iff_lt`: the consequences for removal
  certificates (LIMITS items of the core), choice-free.

Tier: `propext` (from `omega`) and possibly `Quot.sound`, never `Classical.choice`; the guards
in `TDLean/Audit/CoreWave5.lean` assert this.
-/

namespace TDLean.Core.CountingCore

open TDLean.Core.ArithmeticCore

/-! ## Pigeonhole -/

/-- A map injective on `[0, n)` into `[0, m)` forces `n ≤ m`. -/
theorem pigeonhole : ∀ (n m : Nat) (f : Nat → Nat), (∀ i, i < n → f i < m) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ m
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, m, f, hb, hi => by
    have ha := hb n (Nat.lt_succ_self n)
    have hne : ∀ i, i < n → f i ≠ f n := fun i hi' h => by
      have := hi i n (by omega) (by omega) h; omega
    have := pigeonhole n (m - 1) (fun i => if f i < f n then f i else f i - 1)
      (fun i hi' => by
        have h1 := hb i (by omega); have h2 := hne i hi'
        dsimp only
        split <;> omega)
      (fun i j hi' hj' h => by
        have h1 := hne i hi'; have h2 := hne j hj'
        -- apply injectivity first: `omega` with an implication hypothesis in context
        -- (`f i = f j → i = j`) produces a proof using `Classical.choice`
        apply hi i j (by omega) (by omega)
        dsimp only at h
        split at h <;> split at h <;> omega)
    omega

/-- A matching `Fin n ≅ Fin m` forces `n ≤ m`. -/
theorem le_of_matching_fin {n m : Nat} (e : Matching (Fin n) (Fin m)) : n ≤ m :=
  pigeonhole n m (fun i => if h : i < n then (e.forward ⟨i, h⟩).val else 0)
    (fun i hi => by dsimp only; rw [dif_pos hi]; exact (e.forward ⟨i, hi⟩).isLt)
    (fun i j hi hj h => by
      dsimp only at h
      rw [dif_pos hi, dif_pos hj] at h
      have := congrArg e.backward (Fin.eq_of_val_eq h)
      rw [e.backward_forward, e.backward_forward] at this
      exact congrArg Fin.val this)

/-! ## Enumerating points without mathlib -/

/-- Matchings on both sides of a disjoint union. -/
def sumCongr {A A' B B' : Type} (e₁ : Matching A A') (e₂ : Matching B B') :
    Matching (Sum A B) (Sum A' B') where
  forward | .inl a => .inl (e₁.forward a) | .inr b => .inr (e₂.forward b)
  backward | .inl a => .inl (e₁.backward a) | .inr b => .inr (e₂.backward b)
  backward_forward
    | .inl a => congrArg Sum.inl (e₁.backward_forward a)
    | .inr b => congrArg Sum.inr (e₂.backward_forward b)
  forward_backward
    | .inl a => congrArg Sum.inl (e₁.forward_backward a)
    | .inr b => congrArg Sum.inr (e₂.forward_backward b)

/-- Matchings on both factors of a product. -/
def prodCongr {A A' B B' : Type} (e₁ : Matching A A') (e₂ : Matching B B') :
    Matching (A × B) (A' × B') where
  forward x := (e₁.forward x.1, e₂.forward x.2)
  backward x := (e₁.backward x.1, e₂.backward x.2)
  backward_forward x := by
    show (e₁.backward (e₁.forward x.1), e₂.backward (e₂.forward x.2)) = x
    rw [e₁.backward_forward, e₂.backward_forward]
  forward_backward x := by
    show (e₁.forward (e₁.backward x.1), e₂.forward (e₂.backward x.2)) = x
    rw [e₁.forward_backward, e₂.forward_backward]

/-- `Fin a ⊕ Fin b ≅ Fin (a + b)`, by offset. -/
def sumFin (a b : Nat) : Matching (Sum (Fin a) (Fin b)) (Fin (a + b)) where
  forward
    | .inl i => ⟨i.val, by have := i.isLt; omega⟩
    | .inr j => ⟨a + j.val, by have := j.isLt; omega⟩
  backward k := if h : k.val < a then .inl ⟨k.val, h⟩ else
    .inr ⟨k.val - a, by have := k.isLt; omega⟩
  backward_forward
    | .inl i => by
      show (if h : i.val < a then _ else _) = _
      rw [dif_pos i.isLt]
    | .inr j => by
      show (if h : a + j.val < a then _ else _) = _
      rw [dif_neg (by omega)]
      exact congrArg Sum.inr (Fin.eq_of_val_eq (by show a + j.val - a = j.val; omega))
  forward_backward k := by
    cases Nat.lt_or_ge k.val a with
    | inl h =>
      show (match (if h : k.val < a then _ else _ : Sum (Fin a) (Fin b)) with
        | .inl i => (⟨i.val, _⟩ : Fin (a + b)) | .inr j => ⟨a + j.val, _⟩) = k
      rw [dif_pos h]
    | inr h =>
      show (match (if h : k.val < a then _ else _ : Sum (Fin a) (Fin b)) with
        | .inl i => (⟨i.val, _⟩ : Fin (a + b)) | .inr j => ⟨a + j.val, _⟩) = k
      rw [dif_neg (by omega)]
      exact Fin.eq_of_val_eq (by show a + (k.val - a) = k.val; omega)

theorem pos_of_fin {b : Nat} (j : Fin b) : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt

theorem pos_right_of_lt_mul {k a b : Nat} (h : k < a * b) : 0 < b := by
  cases b with
  | zero => rw [Nat.mul_zero] at h; exact absurd h (Nat.not_lt_zero _)
  | succ b => exact Nat.succ_pos b

/-- `Fin a × Fin b ≅ Fin (a · b)`, by `(i, j) ↦ i · b + j` and divmod. -/
def prodFin (a b : Nat) : Matching (Fin a × Fin b) (Fin (a * b)) where
  forward x := ⟨x.1.val * b + x.2.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b x.1.isLt)⟩
  backward k :=
    (⟨k.val / b, (Nat.div_lt_iff_lt_mul (pos_right_of_lt_mul k.isLt)).2 k.isLt⟩,
     ⟨k.val % b, Nat.mod_lt _ (pos_right_of_lt_mul k.isLt)⟩)
  backward_forward x := by
    have hb := pos_of_fin x.2
    have h1 : (x.1.val * b + x.2.val) / b = x.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt x.2.isLt, Nat.add_zero]
    have h2 : (x.1.val * b + x.2.val) % b = x.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
    exact Prod.ext (Fin.eq_of_val_eq h1) (Fin.eq_of_val_eq h2)
  forward_backward k := Fin.eq_of_val_eq (by
    show k.val / b * b + k.val % b = k.val
    rw [Nat.mul_comm]; exact Nat.div_add_mod k.val b)

/-- An explicit enumeration of the points of any collection. -/
def enum : (A : Collection) → Matching A.Point (Fin A.count)
  | .line _ => Matching.refl _
  | .join A B => (sumCongr (enum A) (enum B)).trans (sumFin _ _)
  | .grid A B => (prodCongr (enum A) (enum B)).trans (prodFin _ _)

/-! ## Cardinality invariance -/

/-- **Cardinality invariance**: matched collections have the same count. -/
theorem count_eq_of_matching {A B : Collection} (e : Matching A.Point B.Point) :
    A.count = B.count :=
  let e' : Matching (Fin A.count) (Fin B.count) := (enum A).symm.trans (e.trans (enum B))
  Nat.le_antisymm (le_of_matching_fin e') (le_of_matching_fin e'.symm)

/-- `Fin n ≅ Fin m` when `n = m`. -/
def finCast {n m : Nat} (h : n = m) : Matching (Fin n) (Fin m) where
  forward i := ⟨i.val, h ▸ i.isLt⟩
  backward i := ⟨i.val, h ▸ i.isLt⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- The converse: equal counts give an explicit matching. -/
def matchOfCount {A B : Collection} (h : A.count = B.count) : Matching A.Point B.Point :=
  (enum A).trans ((finCast h).trans (enum B).symm)

theorem matching_nonempty_iff (A B : Collection) :
    Nonempty (Matching A.Point B.Point) ↔ A.count = B.count :=
  ⟨fun ⟨e⟩ => count_eq_of_matching e, fun h => ⟨matchOfCount h⟩⟩

/-! ## Removal -/

theorem count_pos : ∀ A : Collection, 0 < A.count
  | .line n => Nat.succ_pos n
  | .join A _ => Nat.add_pos_left (count_pos A) _
  | .grid A B => Nat.mul_pos (count_pos A) (count_pos B)

/-- A removal splits the count: `whole = part + remainder`. -/
theorem removal_count_eq {A B : Collection} (r : Removal A B) :
    A.count = B.count + r.remainder.count :=
  count_eq_of_matching (B := .join B r.remainder) r.split

/-- Any two removals of the same part leave matchable remainders, explicitly. -/
def remainderMatching {A B : Collection} (r₁ r₂ : Removal A B) :
    Matching r₁.remainder.Point r₂.remainder.Point :=
  matchOfCount (by have h₁ := removal_count_eq r₁; have h₂ := removal_count_eq r₂; omega)

/-- A removal of `B` from `A` exists iff `B` is strictly smaller (positivity). -/
theorem removal_iff_lt (A B : Collection) : Nonempty (Removal A B) ↔ B.count < A.count :=
  ⟨fun ⟨r⟩ => by have := removal_count_eq r; have := count_pos r.remainder; omega,
   fun h => ⟨⟨.line (A.count - B.count - 1),
     matchOfCount (B := .join B (.line (A.count - B.count - 1))) (by
       show A.count = B.count + (A.count - B.count - 1 + 1); omega)⟩⟩⟩

end TDLean.Core.CountingCore
