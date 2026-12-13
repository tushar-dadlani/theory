/-
  TDLean.Geometry.CoqCover8 -- the unnamed results of `geometry-metric/triadic_geometry.v`,
  `geometry-metric/metricpole.v` and `geometry-metric/AffineTransformBetweenSpaces.v`
  (phase 2 of the Coq migration), on the definitions of `Geometry.SymbolTables` (`Sym3`,
  `fieldOp`, `tensorStep`, `Affine`, `applyAffine`, `composeAffine`).

  * `triadic_geometry.v` (inconsistent: `A1_self_identity` is false): `inv` and `lim` are
    *defined* as the identity, and `angle a b` is the constant pair `(0, 90)`, so the "axioms"
    A2, A3 and the angle lemmas are restatements of definitions. `all_axioms` contains A1 and
    is **false** (`all_axioms_false`, at `Inverse`).
  * `metricpole.v` (inconsistent: `equator_is_attractor` is false): the "metric" is a second
    3 × 3 table (`metric` below); its table entries are checked. The three Admitted
    statements that contain `tensor_step I_s = I_s` are **false**
    (`tensor_determines_attractor_false`, `complete_sphere_structure_false`,
    `MetricPoleAttractorTheorem_false`; `tensor_step I = N`).
  * `AffineTransformBetweenSpaces.v`: maps `(rank, axis) ↦ (a·rank + b, phase · axis)`; the
    unnamed lemmas are ported on `SymbolTables.Affine`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Geometry.SymbolTables

namespace TDLean.Geometry.CoqCover8

open TDLean.Geometry.SymbolTables
open TDLean.Geometry.SymbolTables.Sym3

/-! ### `triadic_geometry.v` (`Symbol` = `Sym3`, `op` = `fieldOp`) -/

/-- ORACLE: geometry-metric/triadic_geometry.v : symbol_eq_dec -/
def symbolEqDec (a b : Sym3) : Decidable (a = b) := inferInstance

/-- `triadic_geometry.v : angle` (constant). -/
def angle (_a _b : Sym3) : ℕ × ℕ := (0, 90)

/-- The angle lemmas: `angle` is the constant `(0, 90)`.
  ORACLE: geometry-metric/triadic_geometry.v : angle_is_zero angle_is_ninety angle_is_dual angle_self_dual angle_symmetric triadic_triangle -/
theorem angle_table :
    (∀ a b, (angle a b).1 = 0) ∧ (∀ a b, (angle a b).2 = 90) ∧
    (∀ a b, (angle a b).1 = 0 ∧ (angle a b).2 = 90) ∧ (∀ s, (angle s s).1 = 0 ∧ (angle s s).2 = 90) ∧
    (∀ a b, angle a b = angle b a) ∧
    (((angle I N).1 = 0 ∧ (angle I N).2 = 90) ∧ ((angle N F).1 = 0 ∧ (angle N F).2 = 90) ∧
      ((angle I F).1 = 0 ∧ (angle I F).2 = 90)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- `all_axioms : ∀ s, op s s = s ∧ inv s = s ∧ lim s = s` is false (`op Inverse Inverse =
  Identity`).
  ORACLE: geometry-metric/triadic_geometry.v : all_axioms -/
theorem all_axioms_false : ¬ ∀ s : Sym3, fieldOp s s = s ∧ id s = s ∧ id s = s :=
  fun h => absurd (h N).1 (by decide)

/-! ### `metricpole.v` (`field_op` = `fieldOp`, `tensor_step` = `tensorStep`) -/

/-- `metricpole.v : metric` (same phase ↦ `I`, otherwise `F`). -/
def metric : Sym3 → Sym3 → Sym3
  | F, _ => F
  | _, F => F
  | I, I => I
  | N, N => I
  | I, N => F
  | N, I => F

/-- The table facts of `metricpole.v`.
  ORACLE: geometry-metric/metricpole.v : metric_determines_pole pole_is_self_confirming same_phase_metric_is_equator pole_absorbs_not_attracts surface_not_yet_attractor no_interior pole_on_sphere_not_interior pole_metric_characterization -/
theorem metricpole_table :
    (metric I N = F ∧ metric N I = F) ∧ metric F F = F ∧ (metric N N = I ∧ metric I I = I) ∧
    tensorStep F = F ∧ tensorStep N = I ∧ (∀ s : Sym3, s = I ∨ s = N ∨ s = F) ∧
    (F = I ∨ F = N ∨ F = F) ∧ (∀ s, metric F s = F ∧ metric s F = F) := by
  refine ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, Or.inr (Or.inr rfl), ?_⟩ <;>
    intro s <;> cases s <;> decide

/-- ORACLE: geometry-metric/metricpole.v : tensor_determines_attractor -/
theorem tensor_determines_attractor_false :
    ¬ (tensorStep N = I ∧ tensorStep I = I ∧ tensorStep F = F) :=
  fun h => absurd h.2.1 (by decide)

/-- ORACLE: geometry-metric/metricpole.v : complete_sphere_structure -/
theorem complete_sphere_structure_false :
    ¬ (metric I N = F ∧ tensorStep N = I ∧ (∀ s : Sym3, s = I ∨ s = N ∨ s = F) ∧
      (tensorStep F = F ∧ tensorStep I = I)) :=
  fun h => absurd h.2.2.2.2 (by decide)

/-- ORACLE: geometry-metric/metricpole.v : MetricPoleAttractorTheorem -/
theorem MetricPoleAttractorTheorem_false :
    ¬ (metric I N = F ∧ tensorStep N = I ∧ (∀ s : Sym3, s = I ∨ s = N ∨ s = F) ∧
      (tensorStep I = I ∧ tensorStep I = I)) :=
  fun h => absurd h.2.2.2.1 (by decide)

/-- The true version: the fixed set of `tensor_step` is `{F}`, `N ↦ I ↦ N` is a 2-cycle. -/
theorem tensor_step_true : tensorStep N = I ∧ tensorStep I = N ∧ tensorStep F = F := by decide

/-! ### `AffineTransformBetweenSpaces.v` (`Phase` = `Sym3`) -/

def idAffine : Affine := ⟨1, 0, I⟩
def halfStepAffine : Affine := ⟨1, 0, N⟩

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : id_affine_acts_id -/
theorem id_affine_acts_id (p : TPoint) : applyAffine idAffine p = p := by
  obtain ⟨r, x⟩ := p; simp [applyAffine, idAffine, phaseAct]

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : half_step_flips_axis -/
theorem half_step_flips_axis (p : TPoint) : (applyAffine halfStepAffine p).axis ≠ p.axis := by
  obtain ⟨r, x⟩ := p; cases x <;> simp [applyAffine, halfStepAffine, phaseAct]

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : half_step_self_inverse -/
theorem half_step_self_inverse (p : TPoint) :
    applyAffine halfStepAffine (applyAffine halfStepAffine p) = p := by
  obtain ⟨r, x⟩ := p; cases x <;> simp [applyAffine, halfStepAffine, phaseAct]

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : compose_phase_N_N -/
theorem compose_phase_N_N : fieldOp N N = I := rfl

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : compose_id_right -/
theorem compose_id_right (T : Affine) : composeAffine T idAffine = T := by
  obtain ⟨a, b, φ⟩ := T; cases φ <;> simp [composeAffine, idAffine, fieldOp]

theorem compose_id_left_aux (T : Affine) : composeAffine idAffine T = T := by
  obtain ⟨a, b, φ⟩ := T; cases φ <;> simp [composeAffine, idAffine, fieldOp]

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : rank_composition -/
theorem rank_composition (T S : Affine) (r : ℕ) :
    T.coef * (S.coef * r + S.offset) + T.offset =
      T.coef * S.coef * r + (T.coef * S.offset + T.offset) := by ring

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : affine_phase_trichotomy -/
theorem affine_phase_trichotomy (T : Affine) : T.phase = I ∨ T.phase = N ∨ T.phase = F := by
  cases T.phase <;> simp

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : two_flips_make_a_keep -/
theorem two_flips_make_a_keep (T S : Affine) (hT : T.phase = N) (hS : S.phase = N) :
    (composeAffine T S).phase = I := by
  show fieldOp T.phase S.phase = I; rw [hT, hS]; rfl

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : drop_absorbs_left -/
theorem drop_absorbs_left (T S : Affine) (h : T.phase = F) : (composeAffine T S).phase = F := by
  show fieldOp T.phase S.phase = F; rw [h]; cases S.phase <;> rfl

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : drop_absorbs_right -/
theorem drop_absorbs_right (T S : Affine) (h : S.phase = F) : (composeAffine T S).phase = F := by
  show fieldOp T.phase S.phase = F; rw [h]; cases T.phase <;> rfl

/-- ORACLE: geometry-metric/AffineTransformBetweenSpaces.v : triadic_affine_transform -/
theorem triadic_affine_transform (T S : Affine) :
    composeAffine idAffine T = T ∧ composeAffine T idAffine = T ∧
    (∀ r, T.coef * (S.coef * r + S.offset) + T.offset =
      T.coef * S.coef * r + (T.coef * S.offset + T.offset)) ∧
    (T.phase = N → S.phase = N → (composeAffine T S).phase = I) ∧
    (T.phase = F → (composeAffine T S).phase = F) ∧
    (S.phase = F → (composeAffine T S).phase = F) :=
  ⟨compose_id_left_aux T, compose_id_right T, rank_composition T S, two_flips_make_a_keep T S,
    drop_absorbs_left T S, drop_absorbs_right T S⟩

end TDLean.Geometry.CoqCover8
