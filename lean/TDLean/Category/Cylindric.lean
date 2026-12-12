/-
  TDLean.Category.Cylindric -- the grid files of `category-topos/`: a two-dimensional
  cylindric algebra, its symmetries, and the IfElse reconstruction.

  ORACLE: category-topos/CylindricAlgebra.v, category-topos/CategoryExtension.v,
          category-topos/SecondOrderExtension.v

  WHAT THE ROCQ FILES PROVE.
  * `CylindricAlgebra.v`: predicates `ℕ → ℕ → Bool` with bounded cylindrifications
    `c1 C P (r, c) = ∃ c' < C, P r c'`, `c0 R`, and the diagonal `d01`. The header says "all
    7 axioms C0–C7 hold"; but C2 (`P ≤ cᵢ P`) is proved only inside the bounds, and over all
    of `ℕ × ℕ` (which is the equality `pred_eq` used) it is **false** (`bounded_C2_false`).
    The honest structure is the full one: for any type `U`, `Set (U × U)` with
    `c0 X = {(a, b) | ∃ a', (a', b) ∈ X}`, `c1` symmetric and `d01` the diagonal is a
    two-dimensional cylindric algebra (`cylindric_axioms`, absent in Rocq as a whole).
  * `CategoryExtension.v`: grid maps act on predicates by pullback. `pullback_c1_naturality`
    (Admitted) is **true** (`pullback_c1_naturality`): a bijection of `[0, C)` does not
    change a bounded existential. Its D₄ table `d4_compose` is **not associative**
    (`d4_compose_not_assoc`; the header promises "we prove the group structure"), and the
    header's "D₄ acts by cylindric-algebra automorphisms" is **false**: the rotation does
    not preserve `d01` (`rot90_moves_diagonal`). What is true: the transpose fixes the
    diagonal and exchanges `c0` and `c1` (`transpose_swaps`).
  * `SecondOrderExtension.v:308 bridge_completeness` (Admitted) is **true**, and needs
    neither the distinctness of the colours nor the length condition: a nested IfElse chain
    over colour comprehensions reconstructs any extract whose colours all occur
    (`bridge_completeness`).
-/
import Mathlib.Data.Set.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.DeriveFintype

namespace TDLean.Category.Cylindric

/-! ## The cylindric algebra of binary relations -/

variable {U : Type*}

/-- Cylindrification along the first coordinate. -/
def c0 (X : Set (U × U)) : Set (U × U) := {p | ∃ a, (a, p.2) ∈ X}
/-- Cylindrification along the second coordinate. -/
def c1 (X : Set (U × U)) : Set (U × U) := {p | ∃ b, (p.1, b) ∈ X}
/-- The diagonal. -/
def d01 : Set (U × U) := {p | p.1 = p.2}

/-- **`Set (U × U)` is a cylindric algebra of dimension 2** (Henkin–Monk–Tarski C1–C7;
  C5 says `d00 = d11 = ⊤`, C6 is vacuous in dimension 2): `cᵢ ∅ = ∅`, `X ⊆ cᵢ X`,
  `cᵢ (X ∩ cᵢ Y) = cᵢ X ∩ cᵢ Y`, `c0 c1 = c1 c0`, and `cᵢ (d ∩ X) ∩ cᵢ (d ∩ Xᶜ) = ∅`.
  ORACLE: category-topos/CylindricAlgebra.v : C1_c1, C1_c0, C2_c1, C2_c0, C3_c1, C3_c0, C4,
  C7, build_witness -/
theorem cylindric_axioms (X Y : Set (U × U)) :
    c0 (∅ : Set (U × U)) = ∅ ∧ c1 (∅ : Set (U × U)) = ∅ ∧ X ⊆ c0 X ∧ X ⊆ c1 X ∧
    c0 (X ∩ c0 Y) = c0 X ∩ c0 Y ∧ c1 (X ∩ c1 Y) = c1 X ∩ c1 Y ∧ c0 (c1 X) = c1 (c0 X) ∧
    c0 (d01 ∩ X) ∩ c0 (d01 ∩ Xᶜ) = ∅ ∧ c1 (d01 ∩ X) ∩ c1 (d01 ∩ Xᶜ) = ∅ := by
  refine ⟨?_, ?_, fun p hp => ⟨p.1, hp⟩, fun p hp => ⟨p.2, hp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext p; simp [c0]
  · ext p; simp [c1]
  · ext ⟨a, b⟩; simp only [c0, Set.mem_setOf_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨a', h1, h2⟩ => ⟨⟨a', h1⟩, h2⟩, fun ⟨⟨a', h1⟩, h2⟩ => ⟨a', h1, h2⟩⟩
  · ext ⟨a, b⟩; simp only [c1, Set.mem_setOf_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨b', h1, h2⟩ => ⟨⟨b', h1⟩, h2⟩, fun ⟨⟨b', h1⟩, h2⟩ => ⟨b', h1, h2⟩⟩
  · ext ⟨a, b⟩; simp only [c0, c1, Set.mem_setOf_eq]
    exact ⟨fun ⟨a', b', h⟩ => ⟨b', a', h⟩, fun ⟨b', a', h⟩ => ⟨a', b', h⟩⟩
  · ext ⟨a, b⟩
    simp only [c0, d01, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨a', rfl, h1⟩ ⟨a'', rfl, h2⟩; exact h2 h1
  · ext ⟨a, b⟩
    simp only [c1, d01, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨b', rfl, h1⟩ ⟨b'', h, h2⟩; exact h2 (h ▸ h1)

/-- ORACLE: category-topos/CylindricAlgebra.v : bexists -/
def bexists : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f k || bexists k f

theorem bexists_iff (n : ℕ) (f : ℕ → Bool) : bexists n f = true ↔ ∃ k < n, f k = true := by
  induction n with
  | zero => simp [bexists]
  | succ k ih =>
    simp only [bexists, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      exacts [⟨k, by omega, h⟩, ⟨j, by omega, h⟩]
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [Or.inr ⟨j, hj, h⟩, Or.inl h]

/-- ORACLE: category-topos/CylindricAlgebra.v : c1 -/
def bc1 (C : ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun r _ => bexists C (P r)

/-- **The header's "C0–C7 hold" is false for C2**: with `C = 1` and `P r c := (c = 1)`,
  `P 0 1` holds but `c1 1 P 0 1 = P 0 0` does not. Rocq's `C2_c1` assumes `c < C`.
  ORACLE: category-topos/CylindricAlgebra.v : C2_c1, C2_c0 -/
theorem bounded_C2_false : ¬ ∀ (C : ℕ) (P : ℕ → ℕ → Bool) r c, P r c = true → bc1 C P r c = true :=
  fun h => absurd (h 1 (fun _ c => c == 1) 0 1 rfl) (by decide)

/-! ## Symmetries -/

/-- The transpose fixes the diagonal and exchanges the two cylindrifications.
  ORACLE: category-topos/CategoryExtension.v : reflD_involution, pullback_compose -/
theorem transpose_swaps (X : Set (U × U)) :
    Prod.swap ⁻¹' (d01 : Set (U × U)) = d01 ∧ Prod.swap ⁻¹' c0 X = c1 (Prod.swap ⁻¹' X) := by
  refine ⟨?_, ?_⟩
  · ext ⟨a, b⟩; simp [d01, eq_comm]
  · ext ⟨a, b⟩; simp [c0, c1]

/-- ORACLE: category-topos/CategoryExtension.v : D4 -/
inductive D4 | id | rot90 | rot180 | rot270 | reflH | reflV | reflD | reflAD
  deriving DecidableEq

/-- **`d4_compose` is not associative**: its entries (verbatim) `ReflH · ReflH = Id`,
  `Rot90 · Id = Rot90`, `Rot90 · ReflH = ReflD`, `ReflD · ReflH = Rot270` give
  `Rot90 · (ReflH · ReflH) = Rot90 ≠ Rot270 = (Rot90 · ReflH) · ReflH`. Stated for any table
  with these four entries, so the other 60 need not be transcribed. Hence it is not the
  group D₄ that `d4_map` realises.
  ORACLE: category-topos/CategoryExtension.v : d4_compose -/
theorem d4_compose_not_assoc (op : D4 → D4 → D4) (h1 : op .reflH .reflH = .id)
    (h2 : op .rot90 .id = .rot90) (h3 : op .rot90 .reflH = .reflD)
    (h4 : op .reflD .reflH = .rot270) :
    op .rot90 (op .reflH .reflH) ≠ op (op .rot90 .reflH) .reflH := by
  rw [h1, h2, h3, h4]; decide

/-- ORACLE: category-topos/CategoryExtension.v : d4_map (the rotation) -/
def rot90 (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.2, p.1)

/-- **D₄ does not act by cylindric-algebra automorphisms**: the pullback of the diagonal
  along the rotation is not the diagonal (`N = 2`, cell `(0, 0)`).
  ORACLE: category-topos/CategoryExtension.v : d4_map, pullback_compose -/
theorem rot90_moves_diagonal :
    (rot90 2 (0, 0)).1 ≠ (rot90 2 (0, 0)).2 ∧ (0, 0).1 = (0, 0).2 := by decide

/-- **`pullback_c1_naturality` (Admitted in Rocq) holds**: if `σ` maps `[0, C)` injectively
  and onto `[0, C)`, then `∃ k < C, P (σ k) ↔ ∃ k < C, P k`.
  ORACLE: category-topos/CategoryExtension.v : pullback_c1_naturality -/
theorem pullback_c1_naturality (C : ℕ) (σ : ℕ → ℕ) (P : ℕ → Bool)
    (hsurj : ∀ k < C, ∃ c < C, σ c = k)
    (hinj : ∀ c₁ c₂, c₁ < C → c₂ < C → c₁ ≠ c₂ → σ c₁ ≠ σ c₂) :
    bexists C (fun k => P (σ k)) = bexists C P := by
  have himg : (Finset.range C).image σ = Finset.range C := by
    refine (Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_).symm
    · obtain ⟨c, hc, rfl⟩ := hsurj k (Finset.mem_range.1 hk)
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hc)
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      by_contra hne
      exact hinj a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hne hab
  apply Bool.eq_iff_iff.2
  rw [bexists_iff, bexists_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    have : σ k ∈ Finset.range C := himg ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)
    exact ⟨σ k, Finset.mem_range.1 this, h⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨c, hc, rfl⟩ := hsurj k hk
    exact ⟨c, hc, h⟩

/-! ## The IfElse chain -/

/-- ORACLE: category-topos/SecondOrderExtension.v : choice_function, choice_step -/
def choiceFunction : List ((ℕ → ℕ → Bool) × ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
  | [], d => d
  | (P, c) :: rest, d => fun r col => if P r col then c else choiceFunction rest d r col

/-- **`bridge_completeness` (Admitted in Rocq) holds**, without its distinctness and length
  hypotheses: if each `Pᵢ` is a comprehension for its colour (`Pᵢ r c ↔ F r c = cᵢ`) and
  every value of `F` is one of the colours, the IfElse chain is `F`. (The first predicate
  that fires names `F`'s own colour.)
  ORACLE: category-topos/SecondOrderExtension.v : bridge_completeness,
  choice_function_fires -/
theorem bridge_completeness (F : ℕ → ℕ → ℕ) (d : ℕ → ℕ → ℕ) :
    ∀ pairs : List ((ℕ → ℕ → Bool) × ℕ),
      (∀ pc ∈ pairs, ∀ r col, pc.1 r col = true ↔ F r col = pc.2) →
      ∀ r col, (∃ pc ∈ pairs, F r col = pc.2) → choiceFunction pairs d r col = F r col
  | [], _, _, _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | (P, c) :: rest, hcomp, r, col, ⟨pc, hpc, hF⟩ => by
    simp only [choiceFunction]
    split_ifs with hP
    · exact ((hcomp (P, c) (by simp) r col).1 hP).symm
    · rcases List.mem_cons.1 hpc with rfl | hpc
      · exact absurd ((hcomp _ (by simp) r col).2 hF) hP
      · exact bridge_completeness F d rest (fun q hq => hcomp q (by simp [hq])) r col ⟨pc, hpc, hF⟩

end TDLean.Category.Cylindric
