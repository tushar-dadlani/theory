/-
  TDLean.Category.CoqCover20 -- the unnamed results of `category-topos/FormalCategory.v`,
  `ComputationCategory.v` and `DiffFunctor.v` (phase 2 of the Coq migration).

  * `FormalCategory.v`, `ComputationCategory.v`: the "category of formal systems" is the
    monoid of functions `FormalSystem → FormalSystem` under composition (laws by `rfl`); the
    tower is `tower_step` iterated. `ComputationCategory.v` re-declares `FormalSystem`,
    `tower_step`, `tower` verbatim; both are the `Spectral.EigenSystem` port.
    Because `kernel ⊆ domain`, one tower step empties the kernel
    (`FormalTower.tower_step_kernel_empty`), so every "halts"/"reaches a fixed point"
    statement holds at depth 1 for every system, with no finiteness hypothesis.
  * `FormalCategory.v : FORMAL_CATEGORY_IS_FORMAL_SYSTEM` is FALSE: one conjunct is
    `∀ M, self_referential M → meta_kernel M` (from the inconsistent `Axiom godel_sentence`),
    and `GodelianOne` is self-referential with empty kernel (`formal_category_false`).
    `coq_is_incomplete` itself is (trivially) TRUE: the system whose domain and kernel are
    everything is self-referential with nonempty kernel (`coq_is_incomplete_holds`); this has
    nothing to do with Gödel.
  * `DiffFunctor.v`: the certified-diff results hold under the file's axioms, but
    `sound_diff_preserves_layer` already forces sound diffs to act as the identity
    (`FormalTower.sound_diffs_trivial`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import TDLean.Category.FormalTower

namespace TDLean.Category.CoqCover20

open TDLean.Spectral.EigenSystem (FormalSystem tower_step tower tower_limit tower_domain
  tower_kernel_succ)
open TDLean.Category.FormalTower (SelfReferential ReachesFixedPoint tower_step_kernel_empty
  passesTower sound_diffs_trivial)

/-! ### `FormalCategory.v` -/

/-- The category laws of `FSMorphism := FormalSystem → FormalSystem` (function composition)
  and the tower as an iterate; `meta_tower_progress` is `TowerConstruction.vanishing_unit`;
  `godelian_at_depth_zero`; `spectral_limit` is `limit_is_fixed_point`.
  ORACLE: category-topos/FormalCategory.v : fs_left_id fs_right_id fs_assoc tower_is_iteration meta_tower_progress godelian_at_depth_zero spectral_limit -/
theorem formalCategory_facts :
    (∀ (f : FormalSystem → FormalSystem) F, (id ∘ f) F = f F) ∧
    (∀ (f : FormalSystem → FormalSystem) F, (f ∘ id) F = f F) ∧
    (∀ (f g h : FormalSystem → FormalSystem) F, (f ∘ (g ∘ h)) F = ((f ∘ g) ∘ h) F) ∧
    (∀ F n, tower F n = Nat.iterate tower_step n F) ∧
    (∀ (F : FormalSystem) p, F.kernel p → (tower_step F).domain p) ∧
    ReachesFixedPoint TDLean.Spectral.TowerConstruction.GodelianOne 0 ∧
    (∀ F0 p, ¬ (tower_limit F0).kernel p) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, fun _ _ h => Or.inr h,
    fun _ h => h, fun _ _ h => h⟩
  intro F n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- `meta_step_to_domain` and `meta_monotone`, strengthened: the hypotheses are not needed,
  since the tower step always empties the kernel (every system reaches its fixed point at
  depth 1). `decidability_boundary` likewise: every system halts, finite kernel or not.
  ORACLE: category-topos/FormalCategory.v : meta_step_to_domain meta_monotone decidability_boundary -/
theorem meta_facts :
    (∀ F : FormalSystem, ∀ p, ¬ (tower_step F).kernel p) ∧
    (∀ F n, ReachesFixedPoint F (n + 1)) ∧
    (∀ F : FormalSystem, ∃ n, ReachesFixedPoint F n) :=
  ⟨tower_step_kernel_empty, fun F n p => tower_kernel_succ F n p,
    fun F => ⟨1, fun p => tower_kernel_succ F 0 p⟩⟩

/-- **`coq_is_incomplete` holds, for a trivial reason**: domain = kernel = everything is a
  self-referential formal system with a nonempty kernel. (Rocq derives it from the
  inconsistent `godel_sentence`.)
  ORACLE: category-topos/FormalCategory.v : coq_is_incomplete -/
theorem coq_is_incomplete_holds : ∃ C : FormalSystem, SelfReferential C ∧ ∃ p, C.kernel p :=
  ⟨⟨fun _ => True, fun _ => True, fun _ h => h⟩, fun _ => Or.inl trivial, 0, trivial⟩

/-- **`FORMAL_CATEGORY_IS_FORMAL_SYSTEM` is false**: its eighth conjunct says every
  self-referential system has a nonempty kernel; `GodelianOne` (domain everything, kernel
  empty) is self-referential.
  ORACLE: category-topos/FormalCategory.v : FORMAL_CATEGORY_IS_FORMAL_SYSTEM -/
theorem formal_category_false :
    ¬ ∀ M : FormalSystem, SelfReferential M → ∃ p, M.kernel p := fun h => by
  obtain ⟨p, hp⟩ := h TDLean.Spectral.TowerConstruction.GodelianOne (fun _ => Or.inl trivial)
  exact hp

/-! ### `ComputationCategory.v` (same `FormalSystem`, re-declared) -/

/-- `COMPUTATION_IS_CATEGORY` and its parts. `np_reduces_to_kernel`: a depth-0 kernel
  element is in the depth-1 domain (`is_NP p F0 := ∃ n, (tower F0 n).domain p`; nothing about
  NP). `conservation_of_information` is strengthened: past depth 0 the kernel is empty.
  `information_accounted` is the field `kernel_in_domain`; `information_never_lost` is
  `domain_monotone`.
  ORACLE: category-topos/ComputationCategory.v : cat_left_id cat_right_id cat_assoc tower_is_iteration np_reduces_to_kernel information_accounted information_never_lost conservation_of_information information_fully_resolved COMPUTATION_IS_CATEGORY -/
theorem computation_category :
    (∀ (f : FormalSystem → FormalSystem) F, (id ∘ f) F = f F) ∧
    (∀ (f : FormalSystem → FormalSystem) F, (f ∘ id) F = f F) ∧
    (∀ (f g h : FormalSystem → FormalSystem) F, (f ∘ (g ∘ h)) F = ((f ∘ g) ∘ h) F) ∧
    (∀ F n, tower F n = Nat.iterate tower_step n F) ∧
    (∀ F0 p, (tower F0 0).kernel p → ∃ n, (tower F0 n).domain p) ∧
    (∀ (F : FormalSystem) p, F.kernel p → F.domain p) ∧
    (∀ F0 n p, (tower F0 n).domain p → (tower F0 (n + 1)).domain p) ∧
    (∀ F0 (B n : ℕ), (∀ p, (tower F0 0).kernel p → p < B) →
      ∀ p, (tower F0 n).kernel p → p < B) ∧
    (∀ F0 p, (tower F0 0).kernel p →
      (tower_limit F0).domain p ∧ ¬ (tower_limit F0).kernel p) ∧
    (∀ F0 n p, ¬ (tower F0 (n + 1)).kernel p) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := formalCategory_facts
  refine ⟨h1, h2, h3, h4, fun F0 p h => ⟨1, Or.inr h⟩, fun F p h => F.kernel_in_domain p h,
    fun _ _ _ h => Or.inl h, ?_, fun F0 p h => ⟨⟨1, Or.inr h⟩, fun h => h⟩,
    fun F0 n p => tower_kernel_succ F0 n p⟩
  intro F0 B n hB p hk
  cases n with
  | zero => exact hB p hk
  | succ n => exact absurd hk (tower_kernel_succ F0 n p)

/-! ### `DiffFunctor.v` -/

section Diff

variable {State Diff : Type*} (apply : State → Diff → State) (compose : Diff → Diff → Diff)
  (inSpan : Diff → Prop)

/-- `certified_diff_preserves_tower`, `certified_diff_compose` under the file's axioms
  (`sound_diff_preserves_layer`, `diff_compose`, `compose_preserves_span`); the first one is
  immediate because a sound diff acts as the identity (`FormalTower.sound_diffs_trivial`).
  ORACLE: category-topos/DiffFunctor.v : certified_diff_preserves_tower certified_diff_compose -/
theorem certified_diff_facts
    (hlayer : ∀ (T : ℕ → State → Prop) n s d, inSpan d → T n s → T n (apply s d))
    (hcomp : ∀ s d₁ d₂, apply (apply s d₁) d₂ = apply s (compose d₁ d₂))
    (hspan : ∀ d₁ d₂, inSpan d₁ → inSpan d₂ → inSpan (compose d₁ d₂)) :
    (∀ d, inSpan d → ∀ T n s, passesTower T s n → passesTower T (apply s d) n) ∧
    (∀ d₁ d₂, inSpan d₁ → inSpan d₂ →
      ∃ d₃, inSpan d₃ ∧ ∀ s, apply (apply s d₁) d₂ = apply s d₃) := by
  refine ⟨fun d hd T n s h => ?_,
    fun d₁ d₂ h₁ h₂ => ⟨_, hspan d₁ d₂ h₁ h₂, fun s => hcomp s d₁ d₂⟩⟩
  rw [sound_diffs_trivial apply inSpan hlayer s d hd]
  exact h

end Diff

end TDLean.Category.CoqCover20
