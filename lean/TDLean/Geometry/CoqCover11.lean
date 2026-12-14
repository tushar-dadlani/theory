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
import TDLean.Core.PigeonholeChoiceFree

namespace TDLean.Geometry.CoqCover11

/-- `Fin n` is finite through the identity equivalence (auxiliary; the instance found by
  default, `Finite.of_fintype`, goes through `Fin.fintype`, which uses choice). -/
private instance (priority := high) finite_fin (n : ℕ) : Finite (Fin n) :=
  Finite.intro (Equiv.refl _)

open TDLean.Core.PigeonholeChoiceFree in
/-- A map from lists of naturals to a finite type has a collision, already among the lists
  `[0, …, 0]` (auxiliary; mathlib's `Finite.exists_ne_map_eq_of_infinite` uses choice). -/
private theorem list_collision {β : Type*} [Finite β] (H : List ℕ → β) :
    ∃ c1 c2 : List ℕ, c1 ≠ c2 ∧ H c1 = H c2 := by
  obtain ⟨i, j, hij, he⟩ := exists_lt_eq_of_finite fun i => H (List.replicate i 0)
  refine ⟨List.replicate i 0, List.replicate j 0, fun h => ?_, he⟩
  have := congrArg List.length h
  rw [List.length_replicate, List.length_replicate] at this
  exact Nat.ne_of_lt hij this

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
  list_collision (fun c => H t c ch)

/-- ORACLE: geometry-metric/SDF.v : hash_children_sensitive -/
theorem children_collision {β : Type*} [Finite β] (H : ℕ → List ℕ → List ℕ → β) (t : ℕ)
    (c : List ℕ) : ∃ ch1 ch2 : List ℕ, ch1 ≠ ch2 ∧ H t c ch1 = H t c ch2 :=
  list_collision (fun ch => H t c ch)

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
instance bitVec_finite (w : ℕ) : Finite (BitVec w) := Finite.intro BitVec.equivFin.toEquiv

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
    fun t c ch => ⟨hashFn t c ch % 2 ^ w, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  constructor
  · intro h
    obtain ⟨c1, c2, hne, heq⟩ := content_collision H 0 []
    exact h 0 c1 c2 [] hne (congrArg Fin.val heq)
  · intro h
    obtain ⟨ch1, ch2, hne, heq⟩ := children_collision H 0 []
    exact h 0 [] ch1 ch2 hne (congrArg Fin.val heq)

/-- The `m` lowest base-256 digits of `k`, least significant first (auxiliary). -/
private def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, k => k % 256 :: digits m (k / 256)

private theorem length_digits : ∀ m k, (digits m k).length = m
  | 0, _ => rfl
  | m + 1, k => congrArg (· + 1) (length_digits m (k / 256))

private theorem digits_lt : ∀ m k, ∀ x ∈ digits m k, x < 256
  | 0, _, _, h => absurd h List.not_mem_nil
  | m + 1, k, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact digits_lt m (k / 256) x h

private theorem div256_lt {k P : ℕ} (h : k < P * 256) : k / 256 < P := by omega

private theorem digits_inj : ∀ m k k', k < 256 ^ m → k' < 256 ^ m → digits m k = digits m k' →
    k = k'
  | 0, k, k', hk, hk', _ => by rw [Nat.pow_zero] at hk hk'; omega
  | m + 1, k, k', hk, hk', h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [Nat.pow_succ] at hk hk'
    have h3 := digits_inj m (k / 256) (k' / 256) (div256_lt hk) (div256_lt hk') h2
    have := Nat.div_add_mod k 256
    have := Nat.div_add_mod k' 256
    clear hk hk' h h2
    omega

/-- **Quantitative pigeonhole.** For a 256-bit hash, two different contents of 33 bytes each
  (entries `< 256`) already collide, for every type byte and child list.
  ORACLE: geometry-metric/SDF.v : hash_content_sensitive -/
theorem content_collision_bytes (H : ℕ → List ℕ → List ℕ → Fin (2 ^ 256)) (t : ℕ)
    (ch : List ℕ) :
    ∃ c1 c2 : List ℕ, c1 ≠ c2 ∧ c1.length = 33 ∧ c2.length = 33 ∧
      (∀ x ∈ c1, x < 256) ∧ (∀ x ∈ c2, x < 256) ∧ H t c1 ch = H t c2 ch := by
  -- choice-free: the base-256 digit lists of `0, …, 2²⁵⁶` are distinct and two of them
  -- collide (`Fintype.exists_ne_map_eq_of_card_lt` and `card_vector` use choice)
  obtain ⟨i, j, hij, hj, he⟩ := TDLean.Core.PigeonholeChoiceFree.exists_lt_eq_of_lt (2 ^ 256)
    (fun k => (H t (digits 33 k) ch).val) (fun k _ => (H t (digits 33 k) ch).isLt)
  have hbound : 2 ^ 256 < 256 ^ 33 := by decide
  refine ⟨digits 33 i, digits 33 j, fun h => Nat.ne_of_lt hij ?_, length_digits _ _,
    length_digits _ _, digits_lt _ _, digits_lt _ _, Fin.ext he⟩
  exact digits_inj 33 i j (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_lt hij) hj) hbound)
    (Nat.lt_of_le_of_lt hj hbound) h

end TDLean.Geometry.CoqCover11
