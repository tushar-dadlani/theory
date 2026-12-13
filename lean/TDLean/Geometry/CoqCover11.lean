/-
  TDLean.Geometry.CoqCover11 -- `geometry-metric/SDF.v`: the "SHA-256" injectivity axioms
  cannot hold for a fixed-width hash.

  `SDF.v` declares `Parameter hash_fn : nat -> list nat -> list nat -> nat` and the axioms

    hash_content_sensitive  : c1 <> c2   -> hash_fn t c1 ch <> hash_fn t c2 ch
    hash_children_sensitive : ch1 <> ch2 -> hash_fn t c ch1 <> hash_fn t c ch2

  saying they "model real SHA-256 properties" ("SHA-256 truncated to 96 bits"). With values
  in `nat` the axioms are satisfiable (`Geometry.CoqCover1.different_content_different_hash_independent`
  gives an injective model). For a real hash the values have a fixed width, and then both
  axioms are false, by pigeonhole: `list nat` is infinite, the codomain is finite.

  * `not_injective_of_infinite`: no map from an infinite type to a finite one is injective.
  * `content_collision`, `children_collision`: for EVERY `H : ℕ → List ℕ → List ℕ → Fin (2^w)`,
    every type byte and every child list (resp. content) there are two different contents
    (resp. child lists) with the same hash; `hash_content_sensitive_false`,
    `hash_children_sensitive_false` negate the axioms. Same for `BitVec w` values
    (`*_bitVec_false`) and for `hash_fn` truncated to `w` bits (`truncated_*_false`, the
    file's own "truncated to 96 bits").
  * `content_collision_bytes`: for 256-bit hashes a collision already occurs among contents
    of 33 bytes (`256^33 = 2^264 > 2^256`).
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

namespace TDLean.Geometry.CoqCover11

/-- Pigeonhole: a map from an infinite type to a finite type is not injective.
  ORACLE: geometry-metric/SDF.v -- auxiliary to this port -/
theorem not_injective_of_infinite {α β : Type*} [Infinite α] [Finite β] (f : α → β) :
    ¬ Function.Injective f := fun hf => by
  haveI := Finite.of_injective f hf
  exact not_finite α

/-- For every fixed-width hash, every type byte `t` and children list `ch`, two different
  contents collide.
  ORACLE: geometry-metric/SDF.v : hash_content_sensitive -/
theorem content_collision {β : Type*} [Finite β] (H : ℕ → List ℕ → List ℕ → β) (t : ℕ)
    (ch : List ℕ) : ∃ c1 c2 : List ℕ, c1 ≠ c2 ∧ H t c1 ch = H t c2 ch :=
  Finite.exists_ne_map_eq_of_infinite (fun c => H t c ch)

/-- ORACLE: geometry-metric/SDF.v : hash_children_sensitive -/
theorem children_collision {β : Type*} [Finite β] (H : ℕ → List ℕ → List ℕ → β) (t : ℕ)
    (c : List ℕ) : ∃ ch1 ch2 : List ℕ, ch1 ≠ ch2 ∧ H t c ch1 = H t c ch2 :=
  Finite.exists_ne_map_eq_of_infinite (fun ch => H t c ch)

/-- **`hash_content_sensitive` is false for every `w`-bit hash** (`Fin (2^w)` values).
  ORACLE: geometry-metric/SDF.v : hash_content_sensitive -/
theorem hash_content_sensitive_false (w : ℕ) (H : ℕ → List ℕ → List ℕ → Fin (2 ^ w)) :
    ¬ ∀ (t : ℕ) (c1 c2 ch : List ℕ), c1 ≠ c2 → H t c1 ch ≠ H t c2 ch := by
  intro h
  obtain ⟨c1, c2, hne, heq⟩ := content_collision H 0 []
  exact h 0 c1 c2 [] hne heq

/-- **`hash_children_sensitive` is false for every `w`-bit hash.**
  ORACLE: geometry-metric/SDF.v : hash_children_sensitive -/
theorem hash_children_sensitive_false (w : ℕ) (H : ℕ → List ℕ → List ℕ → Fin (2 ^ w)) :
    ¬ ∀ (t : ℕ) (c ch1 ch2 : List ℕ), ch1 ≠ ch2 → H t c ch1 ≠ H t c ch2 := by
  intro h
  obtain ⟨ch1, ch2, hne, heq⟩ := children_collision H 0 []
  exact h 0 [] ch1 ch2 hne heq

/-- ORACLE: geometry-metric/SDF.v -- auxiliary to this port -/
instance bitVec_finite (w : ℕ) : Finite (BitVec w) := Finite.of_equiv _ BitVec.equivFin.symm.toEquiv

/-- The same with `BitVec w` values (e.g. `w = 256`).
  ORACLE: geometry-metric/SDF.v : hash_content_sensitive, hash_children_sensitive -/
theorem hash_sensitive_bitVec_false (w : ℕ) (H : ℕ → List ℕ → List ℕ → BitVec w) :
    (¬ ∀ (t : ℕ) (c1 c2 ch : List ℕ), c1 ≠ c2 → H t c1 ch ≠ H t c2 ch) ∧
    (¬ ∀ (t : ℕ) (c ch1 ch2 : List ℕ), ch1 ≠ ch2 → H t c ch1 ≠ H t c ch2) := by
  constructor
  · intro h
    obtain ⟨c1, c2, hne, heq⟩ := content_collision H 0 []
    exact h 0 c1 c2 [] hne heq
  · intro h
    obtain ⟨ch1, ch2, hne, heq⟩ := children_collision H 0 []
    exact h 0 [] ch1 ch2 hne heq

/-- The file's own reading, "SHA-256 truncated to 96 bits": for ANY `nat`-valued `hash_fn`,
  its truncation to `w` bits violates both axioms.
  ORACLE: geometry-metric/SDF.v : hash_fn, hash_content_sensitive, hash_children_sensitive -/
theorem truncated_hash_sensitive_false (w : ℕ) (hashFn : ℕ → List ℕ → List ℕ → ℕ) :
    (¬ ∀ (t : ℕ) (c1 c2 ch : List ℕ), c1 ≠ c2 → hashFn t c1 ch % 2 ^ w ≠ hashFn t c2 ch % 2 ^ w) ∧
    (¬ ∀ (t : ℕ) (c ch1 ch2 : List ℕ), ch1 ≠ ch2 →
      hashFn t c ch1 % 2 ^ w ≠ hashFn t c ch2 % 2 ^ w) := by
  let H : ℕ → List ℕ → List ℕ → Fin (2 ^ w) :=
    fun t c ch => ⟨hashFn t c ch % 2 ^ w, Nat.mod_lt _ (Nat.pow_pos (by norm_num))⟩
  constructor
  · intro h
    obtain ⟨c1, c2, hne, heq⟩ := content_collision H 0 []
    exact h 0 c1 c2 [] hne (congrArg Fin.val heq)
  · intro h
    obtain ⟨ch1, ch2, hne, heq⟩ := children_collision H 0 []
    exact h 0 [] ch1 ch2 hne (congrArg Fin.val heq)

/-- **Quantitative pigeonhole.** For a 256-bit hash, two different contents of 33 bytes each
  (entries `< 256`) already collide, for every type byte and child list.
  ORACLE: geometry-metric/SDF.v : hash_content_sensitive -/
theorem content_collision_bytes (H : ℕ → List ℕ → List ℕ → Fin (2 ^ 256)) (t : ℕ)
    (ch : List ℕ) :
    ∃ c1 c2 : List ℕ, c1 ≠ c2 ∧ c1.length = 33 ∧ c2.length = 33 ∧
      (∀ x ∈ c1, x < 256) ∧ (∀ x ∈ c2, x < 256) ∧ H t c1 ch = H t c2 ch := by
  let toL : List.Vector (Fin 256) 33 → List ℕ := fun v => v.toList.map Fin.val
  have hcard : Fintype.card (Fin (2 ^ 256)) < Fintype.card (List.Vector (Fin 256) 33) := by
    simp only [Fintype.card_fin, card_vector]; norm_num
  obtain ⟨v1, v2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => H t (toL v) ch) hcard
  refine ⟨toL v1, toL v2, ?_, by simp [toL], by simp [toL], ?_, ?_, heq⟩
  · intro h
    apply hne
    apply List.Vector.eq
    exact List.map_injective_iff.2 Fin.val_injective h
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact y.isLt
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact y.isLt

end TDLean.Geometry.CoqCover11
