/-
  TDLean.AIML.Memory -- the "human memory spectral triple" (`ai-ml/MemoryTriple.v`), with its
  cosine axioms tested against the real cosine of an inner-product space.

  ORACLE: ai-ml/MemoryTriple.v

  WHAT THE ROCQ FILE DOES. 24 `Parameter`s (`RVec`, `cosine_sim`, `commutator_bound`,
  `mem_read`, ..., `centroid_residual`), 17 `Axiom`s, 2 `Admitted` (`generators_bounded`,
  `override_label_in_algebra`). `cosine_sim` is abstract with axioms "in `[0,1]`",
  `D = 1 - cos ≥ 0`, `D(v,v) = 0`; labels are axiomatically constant on every
  `D < threshold` neighbourhood; the "tower" is the one of `AgentInvariant.v`.

  The axiom set is consistent: `RVec := Unit`, `rv_norm_sq := 0`, `cosine_sim := 0`,
  `commutator_bound := 0`, every operation the identity, `in_span := True`,
  `mem_label_override := fun _ => mem_label` satisfies every axiom (those guarded by
  `rv_norm_sq v > 0` vacuously; `running_average_converges` and `override_reconverges` are
  theorems, see below). The findings are about what the axioms say of the real cosine.

  FINDINGS.
  * `MemoryTriple.v:130 Axiom cosine_sim_well_defined` (`0 ≤ cos ≤ 1`) is **false** for the
    real cosine on any nonzero real inner-product space: `cos(v, -v) = -1`
    (`cosine_sim_well_defined_false`). True version: `-1 ≤ cos ≤ 1`, so
    `0 ≤ D ≤ 2` (`cosine_mem_Icc`, `dirac_nonneg`), and `D(v,v) = 0` (`dirac_self`).
  * `MemoryTriple.v:401 Axiom label_is_stable_section` (taken at threshold `1`, which the
    record `Threshold` allows) **forces the label to be constant** on all nonzero vectors
    once the space has dimension `≥ 2`: `D(v,v') < 1` iff `⟪v,v'⟫ > 0`, and any two nonzero
    vectors are joined by a chain of at most three such steps (`label_stable_forces_constant`).
    The "auto-label" can then distinguish nothing.
  * `generators_bounded` (Admitted at `:292`, the composition case "needs uniform
    boundedness") is trivially true for any bound function: `∃ B ≥ 0, x ≤ B` holds for every
    rational `x` (`generators_bounded`); likewise `read_commutator_bounded`.
  * `running_average_converges` (`:627`, Axiom) and `override_reconverges` (`:493`, Axiom) are
    theorems: the tower kernel is empty from level 1 on, and the limit domain is by
    definition the union of the levels (`running_average_converges`,
    `override_reconverges`).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Ring.Rat
import TDLean.AIML.Agents

namespace TDLean.AIML.Memory

open Agents

/-! ## The real cosine and the Dirac residual -/

section Cosine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The cosine similarity `⟪v,w⟫ / (‖v‖ ‖w‖)` (the quantity `cosine_sim` stands for). -/
noncomputable def cosine (v w : E) : ℝ := ⟪v, w⟫ / (‖v‖ * ‖w‖)

/-- The Dirac residual `D(v,w) = 1 - cos(v,w)` (`dirac`). -/
noncomputable def dirac (v w : E) : ℝ := 1 - cosine v w

/-- **`cosine_sim_well_defined` is false for the real cosine**: `cos(v, -v) = -1`.
  ORACLE: ai-ml/MemoryTriple.v : cosine_sim_well_defined -/
theorem cosine_sim_well_defined_false {v : E} (hv : v ≠ 0) :
    ¬ ∀ v₁ v₂ : E, v₁ ≠ 0 → v₂ ≠ 0 → 0 ≤ cosine v₁ v₂ ∧ cosine v₁ v₂ ≤ 1 := fun h => by
  have h1 := (h v (-v) hv (neg_ne_zero.2 hv)).1
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : cosine v (-v) = -1 := by
    rw [cosine, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    field_simp
  linarith

/-- True version: `-1 ≤ cos ≤ 1` (Cauchy–Schwarz).
  ORACLE: ai-ml/MemoryTriple.v : cosine_sim_well_defined -/
theorem cosine_mem_Icc (v w : E) : -1 ≤ cosine v w ∧ cosine v w ≤ 1 :=
  abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one v w)

/-- `dirac_nonneg` (an Axiom in Rocq) is a theorem, with the upper bound `2`.
  ORACLE: ai-ml/MemoryTriple.v : dirac_nonneg -/
theorem dirac_nonneg (v w : E) : 0 ≤ dirac v w ∧ dirac v w ≤ 2 := by
  have := cosine_mem_Icc v w
  constructor <;> simp only [dirac] <;> linarith

/-- `dirac_vanishes_at_fixed` (an Axiom in Rocq) is a theorem.
  ORACLE: ai-ml/MemoryTriple.v : dirac_vanishes_at_fixed -/
theorem dirac_self {v : E} (hv : v ≠ 0) : dirac v v = 0 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [dirac, cosine, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem dirac_lt_one_iff {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) : dirac v w < 1 ↔ 0 < ⟪v, w⟫ := by
  have hp : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
  rw [dirac, cosine, sub_lt_self_iff, div_pos_iff_of_pos_right hp]

/-- **`label_is_stable_section` at threshold `1` forces a constant label** (dimension
  `≥ 2`, expressed as: every vector has a nonzero orthogonal vector). The hypothesis `hstable`
  is the axiom specialised to threshold `1`.
  ORACLE: ai-ml/MemoryTriple.v : label_is_stable_section, label_stable,
  auto_label_is_section, summary_is_stable_section, auto_summary_is_section -/
theorem label_stable_forces_constant {L : Type*} (label : E → L)
    (hstable : ∀ v v' : E, v ≠ 0 → v' ≠ 0 → dirac v v' < 1 → label v = label v')
    (hperp : ∀ u : E, ∃ y : E, y ≠ 0 ∧ ⟪u, y⟫ = 0) :
    ∀ u w : E, u ≠ 0 → w ≠ 0 → label u = label w := by
  have pos : ∀ u w : E, u ≠ 0 → w ≠ 0 → 0 < ⟪u, w⟫ → label u = label w :=
    fun u w hu hw h => hstable u w hu hw ((dirac_lt_one_iff hu hw).2 h)
  have nonneg : ∀ u w : E, u ≠ 0 → w ≠ 0 → 0 ≤ ⟪u, w⟫ → label u = label w := by
    intro u w hu hw h
    rcases h.lt_or_eq with h | h
    · exact pos u w hu hw h
    · have h1 : 0 < ⟪u, u + w⟫ := by
        rw [inner_add_right, ← h, add_zero, real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.2 hu) 2
      have h2 : 0 < ⟪u + w, w⟫ := by
        rw [inner_add_left, ← h, zero_add, real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.2 hw) 2
      have hm : u + w ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at h1; exact lt_irrefl _ h1
      exact (pos u _ hu hm h1).trans (pos _ w hm hw h2)
  intro u w hu hw
  by_cases huw : 0 ≤ ⟪u, w⟫
  · exact nonneg u w hu hw huw
  obtain ⟨y, hy, huy⟩ := hperp u
  by_cases hyw : 0 ≤ ⟪y, w⟫
  · exact (nonneg u y hu hy huy.ge).trans (nonneg y w hy hw hyw)
  · have hy' : -y ≠ 0 := neg_ne_zero.2 hy
    refine (nonneg u (-y) hu hy' ?_).trans (nonneg (-y) w hy' hw ?_)
    · rw [inner_neg_right, huy, neg_zero]
    · rw [inner_neg_left]; linarith

end Cosine

/-! ## Commutator bounds -/

/-- **`generators_bounded` (Admitted) holds for every bound function**: any rational is
  below some nonnegative rational. The same witness proves `read_commutator_bounded`.
  ORACLE: ai-ml/MemoryTriple.v : generators_bounded, read_commutator_bounded,
  commutator_bound_nonneg -/
theorem generators_bounded {Op V : Type*} (bound : Op → V → ℚ) (op : Op) (v : V) :
    (∃ B : ℚ, 0 ≤ B ∧ bound op v ≤ B) ∧ (∃ B : ℚ, 0 < B ∧ bound op v ≤ B) :=
  ⟨⟨max 0 (bound op v), le_max_left _ _, le_max_right _ _⟩,
    ⟨max 1 (bound op v), lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_right _ _⟩⟩

/-- The memory algebra: closure of a generating set of maps under composition
  (`in_memory_algebra`). -/
inductive InAlgebra {V : Type*} (gen : (V → V) → Prop) : (V → V) → Prop
  | gen {f} : gen f → InAlgebra gen f
  | comp {f g} : InAlgebra gen f → InAlgebra gen g → InAlgebra gen (f ∘ g)

/-- `memory_algebra_closed` (confirmed, by construction).
  ORACLE: ai-ml/MemoryTriple.v : memory_algebra_closed -/
theorem memory_algebra_closed {V : Type*} {gen : (V → V) → Prop} {f g : V → V}
    (hf : InAlgebra gen f) (hg : InAlgebra gen g) : InAlgebra gen (f ∘ g) :=
  .comp hf hg

/-! ## The tower axioms are theorems -/

/-- **`running_average_converges` (Axiom) is a theorem**, with `N = 1` for every `F0`.
  ORACLE: ai-ml/MemoryTriple.v : running_average_converges, mem_vanishing_unit,
  graph_is_tower -/
theorem running_average_converges {α : Type*} (F0 : FormalSys α) :
    ∃ N, ∀ p, ¬ (tower F0 N).kernel p :=
  ⟨1, tower_kernel_succ_empty F0 0⟩

/-- **`override_reconverges` (Axiom) is a theorem**: the limit domain is by definition the
  union of the levels (and every level has the domain of `F0`).
  ORACLE: ai-ml/MemoryTriple.v : override_reconverges, mem_limit_subsumes,
  mem_domain_monotone -/
theorem override_reconverges {α : Type*} (F0 : FormalSys α) (p : α) :
    (∃ n, (tower F0 n).domain p) ↔ ∃ N, (tower F0 N).domain p ∧ F0.domain p :=
  ⟨fun ⟨n, h⟩ => ⟨n, h, (tower_domain_iff F0 n p).1 h⟩, fun ⟨N, h, _⟩ => ⟨N, h⟩⟩

end TDLean.AIML.Memory
