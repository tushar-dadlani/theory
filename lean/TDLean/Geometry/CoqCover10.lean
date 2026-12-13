/-
  TDLean.Geometry.CoqCover10 -- the unnamed results of the small files of `geometry-metric/`:
  `three_rays_unit_metric.v`, `metricwalk.v`, `hilbert_space_filling.v`, `Flow.v`, `Zone.v`,
  `Grid.v` (phase 2 of the Coq migration). (`Section.v`'s two results are vacuous and recorded
  in the disposition file only.)

  * `three_rays_unit_metric.v`: entries of a 3 × 3 table `g_metric` (TABLE). The table is
    not the Gram matrix of the three rays (`Geometry.Euclid.three_rays_gram`).
  * `metricwalk.v`: entries of the `SymbolTables.fieldOp` table (TABLE).
  * `hilbert_space_filling.v`: "Hilbert complete" is *defined* as "empty kernel" for the
    `FormalSystem` tower (`Spectral.EigenSystem`); no Hilbert space occurs. Ported.
  * `Flow.v`: `tower n = 1/(n+1)` is decreasing and `< 1`; `1 − d` vanishes at `1` and is
    positive below it. Ported over ℚ (the flow itself is in `Geometry.Flow`).
  * `Zone.v`, `Grid.v`: two record-field projections and decidable colour equality, ported.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Geometry.SymbolTables
import TDLean.Spectral.EigenSystem
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

namespace TDLean.Geometry.CoqCover10

/-! ### `three_rays_unit_metric.v` -/

namespace TR

inductive Ray | I | N | G deriving DecidableEq
inductive MetricVal | one | zero | omega deriving DecidableEq

def rayUnit : Ray → ℕ | .I => 1 | .N => 1 | .G => 1

def gMetric : Ray → Ray → MetricVal
  | .I, .I => .one | .N, .N => .one | .G, .G => .one
  | .I, .G => .zero | .G, .I => .zero | .N, .G => .zero | .G, .N => .zero
  | .I, .N => .omega | .N, .I => .omega

/-- ORACLE: geometry-metric/three_rays_unit_metric.v : rays_distinct unit_is_invariant g_sym g_diagonal gaussian_mediates -/
theorem three_rays_table :
    (Ray.I ≠ .N ∧ Ray.N ≠ .G ∧ Ray.I ≠ .G) ∧ (rayUnit .I = rayUnit .N ∧ rayUnit .N = rayUnit .G) ∧
    (∀ a b, gMetric a b = gMetric b a) ∧ (∀ r, gMetric r r = .one) ∧
    (gMetric .G .I = .zero ∧ gMetric .G .N = .zero ∧ gMetric .I .N = .omega) := by
  refine ⟨by decide, ⟨rfl, rfl⟩, ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · intro a b; cases a <;> cases b <;> rfl
  · intro r; cases r <;> rfl

end TR

/-! ### `metricwalk.v` (`field_op` = `SymbolTables.fieldOp`; witnesses `N`, `I`) -/

open TDLean.Geometry.SymbolTables in
/-- ORACLE: geometry-metric/metricwalk.v : two_fields_distinct witness1_is_mobile witness2_is_stable walk_lands_on_witness2 METRIC_WALK -/
theorem metricwalk_table :
    Sym3.N ≠ Sym3.I ∧ fieldOp .N .N ≠ .N ∧ fieldOp .I .I = .I ∧ fieldOp .N .N = .I := by decide

/-! ### `hilbert_space_filling.v` -/

namespace HS

open TDLean.Spectral.EigenSystem

def HilbertComplete (F : FormalSystem) : Prop := ∀ p, ¬ F.kernel p
def IsBasisVector (F0 : FormalSystem) (p : ℕ) : Prop := F0.domain p ∧ ¬ F0.kernel p
def spectralGap : ℕ := 1

/-- ORACLE: geometry-metric/hilbert_space_filling.v : tower_limit_is_hilbert_complete -/
theorem tower_limit_is_hilbert_complete (F0 : FormalSystem) : HilbertComplete (tower_limit F0) :=
  fun _ => id

/-- ORACLE: geometry-metric/hilbert_space_filling.v : dirac_step_absorbs_null_space -/
theorem dirac_step_absorbs_null_space (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + 1)).domain p := Or.inr h

/-- ORACLE: geometry-metric/hilbert_space_filling.v : spectral_gap_is_one -/
theorem spectral_gap_is_one (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + spectralGap)).domain p := Or.inr h

/-- ORACLE: geometry-metric/hilbert_space_filling.v : domain_minus_kernel_is_basis -/
theorem domain_minus_kernel_is_basis (F0 : FormalSystem) (p : ℕ) (h1 : F0.domain p)
    (h2 : ¬ F0.kernel p) : IsBasisVector F0 p := ⟨h1, h2⟩

/-- ORACLE: geometry-metric/hilbert_space_filling.v : ML_IS_HILBERT_COMPLETION -/
theorem ML_IS_HILBERT_COMPLETION (F0 : FormalSystem) :
    HilbertComplete (tower_limit F0) ∧
    (∀ p, (tower_limit F0).domain p → IsBasisVector (tower_limit F0) p) ∧
    (∀ n p, (tower F0 n).kernel p → (tower F0 (n + spectralGap)).domain p) ∧
    (∀ p, ¬ (tower_limit F0).kernel p) :=
  ⟨tower_limit_is_hilbert_complete F0, fun _ h => ⟨h, id⟩, spectral_gap_is_one F0,
    fun _ => id⟩

end HS

/-! ### `Flow.v` (`tower n = 1/(n+1)` from `packages/GHS/Triple.v`, `n` positive) -/

namespace FL

def towerDepth (n : ℕ) : ℚ := 1 / (n + 1)

/-- ORACLE: geometry-metric/Flow.v : tower_depth_increasing -/
theorem tower_depth_increasing (n m : ℕ) (h : m < n) : towerDepth n < towerDepth m := by
  unfold towerDepth
  have : (m : ℚ) < n := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- ORACLE: geometry-metric/Flow.v : tower_below_disc -/
theorem tower_below_disc (n : ℕ) (hn : 0 < n) : towerDepth n < 1 := by
  unfold towerDepth
  have : (0 : ℚ) < n := by exact_mod_cast hn
  rw [div_lt_one (by positivity)]; linarith

def hopfVF (d : ℚ) : ℚ := 1 - d

/-- ORACLE: geometry-metric/Flow.v : hopf_vf_vanishes_at_fixed_point -/
theorem hopf_vf_vanishes_at_fixed_point : hopfVF 1 = 0 := by norm_num [hopfVF]

/-- ORACLE: geometry-metric/Flow.v : hopf_vf_positive_below -/
theorem hopf_vf_positive_below (d : ℚ) (h : d < 1) : 0 < hopfVF d := by
  unfold hopfVF; linarith

end FL

/-! ### `Zone.v` -/

namespace ZN

structure ZonePartition (r c : ℕ) where
  cause : Fin r → Fin c → Bool
  observer : Fin r → Fin c → Bool
  effect : Fin r → Fin c → Bool
  kernel : Fin r → Fin c → Bool
  ax1_disjoint : ∀ i j, cause i j = true → effect i j = false
  ax2_boundary : ∀ i j, observer i j = true → cause i j = false ∧ effect i j = false
  ax3_covers : ∀ i j, cause i j = true ∨ observer i j = true ∨ effect i j = true
  ax6_kernel : ∀ i j, kernel i j = true → cause i j = true

/-- ORACLE: geometry-metric/Zone.v : observer_disjoint_cause -/
theorem observer_disjoint_cause (r c : ℕ) (zp : ZonePartition r c) (i : Fin r) (j : Fin c)
    (h : zp.observer i j = true) : zp.cause i j = false := (zp.ax2_boundary i j h).1

/-- ORACLE: geometry-metric/Zone.v : observer_disjoint_effect -/
theorem observer_disjoint_effect (r c : ℕ) (zp : ZonePartition r c) (i : Fin r) (j : Fin c)
    (h : zp.observer i j = true) : zp.effect i j = false := (zp.ax2_boundary i j h).2

end ZN

/-! ### `Grid.v` -/

namespace GR

inductive Color | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 deriving DecidableEq

def colorEqb (a b : Color) : Bool := if a = b then true else false

/-- ORACLE: geometry-metric/Grid.v : color_eqb_refl -/
theorem color_eqb_refl (c : Color) : colorEqb c c = true := by simp [colorEqb]

/-- ORACLE: geometry-metric/Grid.v : color_eqb_eq -/
theorem color_eqb_eq (a b : Color) : colorEqb a b = true ↔ a = b := by
  unfold colorEqb; split <;> simp_all

end GR

end TDLean.Geometry.CoqCover10
