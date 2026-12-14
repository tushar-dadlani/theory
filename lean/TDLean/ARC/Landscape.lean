/-
  TDLean.ARC.Landscape -- the "located observer" and the "order trick" of `arc-agi/`.

  ORACLE: arc-agi/ARCLandscape.v, arc-agi/ARC_LANDSCAPE.v, arc-agi/OrderTrick.v

  WHAT THE ROCQ FILES PROVE.
  * `ARCLandscape.v` and `ARC_LANDSCAPE.v` are the same file (the second lacks only the
    `PROOF STATUS` comment). A `FormalSystem` is a pair of predicates `kernel ⊆ domain` on ℕ;
    `inference_step F task` adds `task` to the domain and removes it from the kernel. The
    "theorems" are that this step does what its definition says, that `P → P`
    (`frozen_kernel_is_permanent`, `scale_does_not_resolve_kernel`), and an order of seven
    rational literals called coordinates of the Millennium problems and ARC-2. `is_frozen`
    is `True`.
  * `OrderTrick.v` claims "random order is exponentially slower than tower order" and
    that solving in "dependency order" is required. Its `absorb` is the same step, and the
    dependency relation `depends_on` is never used by any theorem. `order_dominates` and
    `ordered_by_depth_is_minimal` both have the form `nA < nB → nA < nB`.

  HERE. The step as defined, plus two corrections:
  * absorption is order-independent: absorbing `A` then `B` gives the same system as `B` then
    `A` (`absorb_comm`), so there is no "order trick" in the model;
  * `task_depth` is not a function of the task: a task in a kernel with another element has
    depth 0 and depth 1 at once (`task_depth_not_unique`), so it is no "coordinate".
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

namespace TDLean.ARC.Landscape

/-! ## The formal system and one inference step -/

/-- ORACLE: arc-agi/ARCLandscape.v : FormalSystem -/
structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  k_in_d : ∀ p, kernel p → domain p

/-- `inference_step` (`ARCLandscape.v`) and `absorb` (`OrderTrick.v`) are the same map; the
  proof that `task` is in the kernel is not used.
  ORACLE: arc-agi/ARCLandscape.v : inference_step
  ORACLE: arc-agi/OrderTrick.v : absorb -/
def absorb (F : FormalSystem) (t : ℕ) : FormalSystem where
  domain q := F.domain q ∨ q = t
  kernel q := F.kernel q ∧ q ≠ t
  k_in_d q h := Or.inl (F.k_in_d q h.1)

/-- The step puts the task in the domain and out of the kernel.
  ORACLE: arc-agi/ARCLandscape.v : located_observer_fires_vanishing_unit, arc_is_constructible
  ORACLE: arc-agi/OrderTrick.v : absorbed_not_kernel, ordered_absorption_decreases_entropy_by_one,
    depth_zero_solvable -/
theorem absorb_spec (F : FormalSystem) (t : ℕ) :
    (absorb F t).domain t ∧ ¬ (absorb F t).kernel t :=
  ⟨Or.inr rfl, fun h => h.2 rfl⟩

/-- ORACLE: arc-agi/ARCLandscape.v : scale_does_not_resolve_kernel, frozen_kernel_is_permanent -/
theorem kernel_mono (F G : FormalSystem) (t : ℕ) (h : F.kernel t)
    (hsub : ∀ p, F.kernel p → G.kernel p) : G.kernel t := hsub t h

/-- ORACLE: arc-agi/ARCLandscape.v : mutual_visibility, mutual_visibility_solves_arc -/
theorem mutual_visibility_solves (A B : FormalSystem) (t : ℕ)
    (h : (∀ p, B.kernel p → A.domain p) ∧ (∀ p, A.kernel p → B.domain p))
    (ht : B.kernel t) : A.domain t := h.1 t ht

/-- The step keeps every other kernel element.
  ORACLE: arc-agi/OrderTrick.v : disordered_blocks, wrong_order_wastes_step -/
theorem absorb_keeps (F : FormalSystem) {a b : ℕ} (ha : F.kernel a) (hne : a ≠ b) :
    (absorb F b).kernel a := ⟨ha, hne⟩

/-- ORACLE: arc-agi/OrderTrick.v : ordered_solves_both -/
theorem absorb_two (F : FormalSystem) (a b : ℕ) :
    (absorb (absorb F a) b).domain a ∧ (absorb (absorb F a) b).domain b :=
  ⟨Or.inl (Or.inr rfl), Or.inr rfl⟩

/-- **Correction.** Absorption commutes: the order in which two tasks are absorbed is
  irrelevant, so the "order trick" ("random order is exponentially slower") has no content in
  the model. ORACLE: arc-agi/OrderTrick.v : ORDER_TRICK, order_dominates -/
theorem absorb_comm (F : FormalSystem) (a b : ℕ) :
    (absorb (absorb F a) b).domain = (absorb (absorb F b) a).domain ∧
      (absorb (absorb F a) b).kernel = (absorb (absorb F b) a).kernel := by
  constructor <;> funext q <;> simp only [absorb] <;> apply propext <;>
    first | exact or_right_comm | exact and_right_comm

/-! ## Depth -/

/-- ORACLE: arc-agi/OrderTrick.v : task_depth -/
inductive TaskDepth : ℕ → ℕ → FormalSystem → Prop
  | base (t : ℕ) (F : FormalSystem) : F.kernel t → TaskDepth 0 t F
  | step (n t p : ℕ) (F : FormalSystem) : F.kernel p → p ≠ t → TaskDepth n t (absorb F p) →
      TaskDepth (n + 1) t F

/-- ORACLE: arc-agi/OrderTrick.v : depth_zero_directly_kernel -/
theorem depth_zero_kernel {t : ℕ} {F : FormalSystem} (h : TaskDepth 0 t F) : F.kernel t := by
  cases h; assumption

/-- Every depth witness keeps the task in the kernel.
  ORACLE: arc-agi/OrderTrick.v -- auxiliary to this port -/
theorem depth_kernel : ∀ {n t : ℕ} {F : FormalSystem}, TaskDepth n t F → F.kernel t
  | _, _, _, .base _ _ h => h
  | _, _, _, .step _ _ _ _ _ _ h => (depth_kernel h).1

/-- **Correction.** Depth is not a function of the task: with kernel `{0, 1}`, task `0` has
  depth 0 and depth 1. So "this depth IS the coordinate in our Gödelian space" fails.
  ORACLE: arc-agi/OrderTrick.v : task_depth, ordered_by_depth_is_minimal -/
theorem task_depth_not_unique :
    ∃ F : FormalSystem, TaskDepth 0 0 F ∧ TaskDepth 1 0 F := by
  refine ⟨⟨fun p => p ≤ 1, fun p => p ≤ 1, fun _ h => h⟩, .base _ _ (by decide), ?_⟩
  exact .step 0 0 1 _ (by decide) (by decide) (.base _ _ ⟨by decide, by decide⟩)

/-! ## The coordinates -/

/-- ORACLE: arc-agi/ARCLandscape.v : coord_Poincare, coord_NS, coord_YM, coord_RH,
  coord_Hodge, coord_ARC2, coord_PvsNP -/
def coords : List ℚ := [0, 178 / 1000, 1 / 3, 1 / 2, 618 / 1000, 3 / 4, 1]

/-- Seven literals in increasing order; nothing relates them to the problems they name.
  ORACLE: arc-agi/ARCLandscape.v : solution_order_with_arc, arc_between_hodge_and_pnp -/
theorem coords_sorted : coords.Pairwise (· < ·) := by
  simp only [coords, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, List.Pairwise.nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

end TDLean.ARC.Landscape
