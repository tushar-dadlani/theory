import Mathlib.Data.Finite.Defs

/-!
# The pigeonhole principle on `ℕ`, without `Classical.choice`

mathlib's pigeonhole lemmas (`Fintype.exists_ne_map_eq_of_card_lt`,
`Finite.exists_ne_map_eq_of_infinite`, `Finset.card_le_card_of_injOn`, ...) go through
`Fintype.card` or `Finset.range`, whose definitions use `Classical.choice` (`List.nodup_range`,
LEDGER §2). The statements here are about maps `ℕ → ℕ` restricted to an initial segment, proved
by induction with the decidable bounded search of core `Nat`; they are enough for the A2 rows of
`docs/constructive/README.md` (hash collisions, permutations of `[0, C)`).

* `exists_lt_eq_of_lt`: `n + 1` indices with values `< n` contain two that collide.
* `not_forall_exists_lt`: `n` sources cannot hit all of `n + 1` targets.
* `lt_of_forall_exists_lt`: a map that hits every element of `[0, C)` from `[0, C)` maps
  `[0, C)` into `[0, C)`.
* `exists_lt_eq_of_finite`: a map from `ℕ` to a `Finite` type is not injective, with an
  explicit collision.
-/

namespace TDLean.Core.PigeonholeChoiceFree

/-- Pigeonhole: among `f 0, …, f n`, all `< n`, two are equal. -/
theorem exists_lt_eq_of_lt : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, i ≤ n → f i < n) →
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, hf => by
    rcases (inferInstance : Decidable (∃ i, i < n + 1 ∧ f i = f (n + 1))) with h | h
    · -- `f (n + 1)` is not hit by `f 0, …, f n`: squeeze its value out and recurse
      have hne : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi e => h ⟨i, Nat.lt_succ_of_le hi, e⟩
      clear h
      have hlast := hf (n + 1) (Nat.le_refl _)
      obtain ⟨i, j, hij, hj, he⟩ := exists_lt_eq_of_lt n
        (fun i => if f i < f (n + 1) then f i else f i - 1) (fun i hi => by
          have h1 := hf i (Nat.le_succ_of_le hi)
          have h2 := hne i hi
          dsimp only
          split <;> omega)
      refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
      have hi1 := hne i (Nat.le_trans (Nat.le_of_lt hij) hj)
      have hj1 := hne j hj
      split at he <;> split at he <;> omega
    · obtain ⟨i, hi, he⟩ := h
      exact ⟨i, n + 1, hi, Nat.le_refl _, he⟩

/-- Pigeonhole, surjective form: `σ 0, …, σ (n - 1)` cannot take all the values `0, …, n`. -/
theorem not_forall_exists_lt : ∀ (n : ℕ) (σ : ℕ → ℕ), ¬ ∀ t, t < n + 1 → ∃ c, c < n ∧ σ c = t
  | 0, σ, h => by
    obtain ⟨c, hc, -⟩ := h 0 (Nat.zero_lt_one)
    exact Nat.not_lt_zero _ hc
  | n + 1, σ, h => by
    -- drop the source `n` and its value `v = σ n`; the other targets keep a preimage `< n`
    apply not_forall_exists_lt n (fun c => if σ c < σ n then σ c else σ c - 1)
    intro t ht
    have key : ∀ u, u < n + 2 → u ≠ σ n → ∃ c, c < n ∧ σ c = u := by
      intro u hu hv
      obtain ⟨c, hc, hcu⟩ := h u hu
      refine ⟨c, ?_, hcu⟩
      rcases Nat.lt_or_ge c n with h' | h'
      · exact h'
      · have : c = n := by omega
        subst this; exact absurd hcu.symm hv
    rcases Nat.lt_or_ge t (σ n) with htv | htv
    · obtain ⟨c, hc, hcu⟩ := key t (by omega) (by omega)
      refine ⟨c, hc, ?_⟩
      dsimp only
      rw [if_pos (by omega)]; exact hcu
    · obtain ⟨c, hc, hcu⟩ := key (t + 1) (by omega) (by omega)
      refine ⟨c, hc, ?_⟩
      dsimp only
      rw [if_neg (by omega)]; omega

/-- A map that takes every value `< C` on arguments `< C` sends `[0, C)` into `[0, C)`. -/
theorem lt_of_forall_exists_lt {C : ℕ} {σ : ℕ → ℕ} (hsurj : ∀ t, t < C → ∃ c, c < C ∧ σ c = t)
    {k : ℕ} (hk : k < C) : σ k < C := by
  rcases Nat.lt_or_ge (σ k) C with h | h
  · exact h
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, by omega⟩
    -- skip the argument `k`: the remaining `m` arguments still hit all `m + 1` targets
    apply not_forall_exists_lt m (fun c => if c < k then σ c else σ (c + 1))
    intro t ht
    obtain ⟨c, hc, hct⟩ := hsurj t ht
    have hck : c ≠ k := fun e => by subst e; omega
    rcases Nat.lt_or_ge c k with h' | h'
    · exact ⟨c, by omega, by rw [if_pos h']; exact hct⟩
    · refine ⟨c - 1, by omega, ?_⟩
      dsimp only
      rw [if_neg (by omega), show c - 1 + 1 = c by omega]
      exact hct

/-- A map from `ℕ` to a finite type has two arguments `i < j` with the same value. -/
theorem exists_lt_eq_of_finite {β : Sort*} [hβ : Finite β] (g : ℕ → β) :
    ∃ i j, i < j ∧ g i = g j := by
  obtain ⟨e⟩ := hβ
  rename_i n
  obtain ⟨i, j, hij, -, he⟩ := exists_lt_eq_of_lt n (fun i => (e (g i)).val)
    (fun i _ => (e (g i)).isLt)
  exact ⟨i, j, hij, e.injective (Fin.ext he)⟩

end TDLean.Core.PigeonholeChoiceFree
