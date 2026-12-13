/-
  TDLean.ARC.CoqCover40 -- re-read of the arc-agi rows pre-named by ORACLE continuation lines
  of the §3.12 wave (`docs/migration/wave_unnamed_arc.md`, section "Re-read").

  Each theorem below states a Coq result in the form Rocq states it, where the Lean
  declaration that had been named for it states something weaker or different: a membership
  instead of the equation (`d4_closed` vs `rot_180_flip_h_in_d4`), a distinctness of
  permutation tables instead of distinct actions on the test grid, a special rule
  (`deriveNRule g g`) instead of every rule of the family, a `demoToTransform` value that
  identifies three families instead of the detector's own answer, a generic lemma that only
  implies the concrete Coq instance after a commutation step, and so on. All are proved in
  the generality of the Coq statement.
-/
import TDLean.ARC.Fiber
import TDLean.ARC.Grammar
import TDLean.ARC.BenchCompositional
import TDLean.ARC.Homomorphism
import TDLean.ARC.CoqCover1
import TDLean.ARC.Geometry
import TDLean.ARC.Kleisli
import TDLean.ARC.ComponentRules
import TDLean.ARC.Soundness
import TDLean.ARC.Reader
import TDLean.ARC.TaskCategory
import TDLean.ARC.Categorical
import TDLean.ARC.Landscape

namespace TDLean.ARC.CoqCover40

open TDLean.ARC

/-! ## `ARC2_FiberMorphisms.v` -/

section Fiber
open TDLean.ARC.Fiber

/-- The five products Rocq checks, as equalities of fibre matrices (`M₁ ⊙ M₂`: first `M₁`).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : flip_h_transpose_in_d4, flip_v_transpose_in_d4,
  rot_180_flip_h_in_d4, rot_180_transpose_in_d4, rot_90_flip_h_in_d4 -/
theorem d4_products :
    fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pTranspose) = fiberOfPerm pRot270 ∧
    fiberCompose (fiberOfPerm pFlipV) (fiberOfPerm pTranspose) = fiberOfPerm pRot90 ∧
    fiberCompose (fiberOfPerm pRot180) (fiberOfPerm pFlipH) = fiberOfPerm pFlipV ∧
    fiberCompose (fiberOfPerm pRot180) (fiberOfPerm pTranspose) = fiberOfPerm pAntiDiag ∧
    fiberCompose (fiberOfPerm pRot90) (fiberOfPerm pFlipH) = fiberOfPerm pTranspose := by
  simp only [fiberOfPerm_compose]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact congrArg fiberOfPerm (tbl_injective (by decide))

/-- Rocq's `test_grid` (`1..9` row by row), as a function of the position.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : test_grid -/
def testGrid (p : Pos) : Nat := 3 * p.1.val + p.2.val + 1

/-- Rocq's `apply_fiber`: the value at `d` is the value at the first source `s` (in
  `all_positions` order) with `M s d`, and `0` if there is none.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : apply_fiber -/
def applyFiber (M : FiberMatrix) (G : Pos → Nat) (d : Pos) : Nat :=
  match allPositions.find? (fun s => M s d) with
  | some s => G s
  | none => 0

/-- Any two distinct elements of the eight act differently on `test_grid` (Rocq: ten pairs).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : id_ne_flip_h_action, id_ne_flip_v_action,
  id_ne_rot_180_action, id_ne_transpose_action, id_ne_rot_90_action, id_ne_rot_270_action,
  id_ne_anti_diag_action, flip_h_ne_flip_v_action, flip_h_ne_transpose_action,
  rot_90_ne_rot_270_action -/
theorem d4_actions_faithful : ∀ f ∈ Fiber.d4, ∀ g ∈ Fiber.d4, f ≠ g →
    applyFiber (fiberOfPerm f) testGrid ≠ applyFiber (fiberOfPerm g) testGrid := by
  intro f hf g hg hne heq
  have h := congrArg (fun A => allPositions.map A) heq
  simp only [Fiber.d4, List.mem_cons, List.not_mem_nil, or_false] at hf hg
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact hne rfl
    | exact absurd h (by decide)

end Fiber

/-! ## `ARC2_Grammar.v`, `ARC2_ComposeGrammar.v`, `ARC2_CategoricalStructure.v` -/

/-- ORACLE: arc-agi/ARC2_Grammar.v : row_to_sentential_terminals -/
theorem row_to_sentential_terminals (r : List Nat) :
    Grammar.allTerminals (Grammar.rowToSentential r) = true := by
  simp [Grammar.allTerminals, Grammar.rowToSentential, Grammar.isTerminal]

/-- `arc_compose` on `GridMor = Grid → Grid` is function composition: the category laws.
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : arc_id_left, arc_id_right, arc_compose_assoc -/
theorem arc_category_laws (f g h : Grid → Grid) :
    (fun x => (fun y : Grid => y) (f x)) = f ∧ (fun x => f ((fun y : Grid => y) x)) = f ∧
      (fun x => f ((fun y => g (h y)) x)) = (fun x => (fun y => f (g y)) (h x)) :=
  ⟨rfl, rfl, rfl⟩

/-- `three_step = (rotate_90 ∘ flip_h) ∘ id`.
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : three_step_simplifies, three_step -/
theorem three_step_simplifies :
    Grammar.eval (.compose (.compose .rotate90 .flipH) .identity) =
      Grammar.eval .rotate90 ∘ Grammar.eval .flipH := rfl

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : image_of_sigma_closed_under_round_trip -/
theorem image_of_sigma_closed_under_round_trip (g : CGrid) :
    Categorical.InImage (serializeGrid g) := ⟨g, rfl⟩

/-! ## Benchmark files -/

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : compose_list_three -/
theorem compose_list_three (t1 t2 t3 : Bench.Transform) :
    Bench.composeList [t1, t2, t3] = .compose t1 (.compose t2 t3) := rfl

/-- For every detector (Rocq: `demo_to_transform` of the file).
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : multi_demo_two_transforms -/
theorem multi_demo_two_transforms (det : Grid → Grid → Bench.Transform) (g1 g1' g2 g2' : Grid) :
    Bench.multiPlan det [(g1, g1'), (g2, g2')] = .compose (det g1 g1') (det g2 g2') := rfl

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : multi_demo_empty -/
theorem multi_demo_empty (det : Grid → Grid → Bench.Transform) :
    Bench.multiPlan det [] = .id := rfl

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : transpose_squared_cost_bound -/
def transposeSquaredCostBound (n m : Nat) : Nat := n * m * n * m

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : empirical_speedup_at_300x300 -/
def empiricalSpeedup300 : Nat := 20

/-- Rocq's master theorem, every conjunct (the sizes 5-50 from the general
  `Bench.shifted_transpose_transpose`; the 30 × 30 detector calls evaluated).
  ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : PERFORMANCE_BENCHMARK_OK -/
theorem performance_benchmark_ok :
    ARC.transpose (ARC.transpose (Bench.shiftedGrid 5 5)) = Bench.shiftedGrid 5 5 ∧
    ARC.transpose (ARC.transpose (Bench.shiftedGrid 10 10)) = Bench.shiftedGrid 10 10 ∧
    ARC.transpose (ARC.transpose (Bench.shiftedGrid 30 30)) = Bench.shiftedGrid 30 30 ∧
    ARC.transpose (ARC.transpose (Bench.shiftedGrid 50 50)) = Bench.shiftedGrid 50 50 ∧
    ARC.flipH (ARC.flipH (Bench.shiftedGrid 30 30)) = Bench.shiftedGrid 30 30 ∧
    ARC.flipV (ARC.flipV (Bench.shiftedGrid 30 30)) = Bench.shiftedGrid 30 30 ∧
    Bench.detectGeo (Bench.shiftedGrid 30 30) Bench.cascadeOut = .id ∧
    Bench.detectGeo (Bench.shiftedGrid 30 30) (ARC.flipH (Bench.shiftedGrid 30 30)) = .flipH ∧
    (∀ g : Grid, (ARC.flipH g).length = g.length) ∧
    (∀ g : Grid, (ARC.flipV g).length = g.length) ∧
    transposeSquaredCostBound 5 5 = 625 ∧
    (∀ n, transposeSquaredCostBound n n = n * n * n * n) ∧
    empiricalSpeedup300 = 20 :=
  ⟨Bench.shifted_transpose_transpose 5 5 (by norm_num),
    Bench.shifted_transpose_transpose 10 10 (by norm_num),
    Bench.shifted_transpose_transpose 30 30 (by norm_num),
    Bench.shifted_transpose_transpose 50 50 (by norm_num),
    flipH_flipH _, flipV_flipV _, Bench.cascade_out_eq.2, Bench.cascade_flipH,
    fun g => by simp [ARC.flipH], fun g => by simp [ARC.flipV], rfl, fun _ => rfl, rfl⟩

/-! ## `ARC2_FullHomomorphism.v` -/

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : serialize_demos_app -/
theorem serialize_demos_app (A B : List Demo) :
    serializeDemos (A ++ B) = serializeDemos A ++ serializeDemos B := by
  simp [serializeDemos]

/-! ## Demo lookup (`irule_lookup`, `demo_lookup`, `I_apply`) -/

/-- Rocq's `irule_lookup` (`ARC2_FunctionDerivation.v`) and `demo_lookup`
  (`ARC2_IntegratedSolver.v`) are `TDLean.ARC.demoLookup`.
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : irule_lookup_head
  ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_lookup_head_match -/
theorem demoLookup_head (gi go : Grid) (rest : List NatDemo) :
    demoLookup ((gi, go) :: rest) gi = some go := by
  simp [demoLookup, gridEqb_refl]

/-! ## `ARC2_NAxisFunctionDerivation.v` -/

/-- Every rule of the `Preserve` family fires everywhere (Lean's `applyNRule_self` covers only
  `derive_N_rule g g`).
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : N_preserve_fires_anywhere -/
theorem N_preserve_fires_anywhere (gIn gOut g : Grid)
    (h : (Derivation.deriveNRule gIn gOut).family = .preserve) :
    Derivation.applyNRule (Derivation.deriveNRule gIn gOut) g = some g := by
  unfold Derivation.applyNRule; rw [h]

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : demo_input_takes_I_path -/
theorem demo_input_takes_I_path (gIn gOut : Grid) :
    gridEqb gIn (CoqCover1.NA.deriveSeven gIn gOut).iIn.1 = true := gridEqb_refl gIn

/-! ## `ARC2_GeometricTransforms.v` -/

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : detect_flip_h_when_not_palindrome -/
theorem detect_flip_h_when_not_palindrome (g : Grid) (h : gridEqb (ARC.flipH g) g = false) :
    Geometry.detectGeometric g (ARC.flipH g) = .flipH := by
  simp [Geometry.detectGeometric, h, gridEqb_refl]

/-! ## `ARC2_KleisliSearch.v`, `ARC2_TriadicCategory.v` -/

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : zip_rows_diag -/
theorem zip_rows_diag (r : List Nat) : Kleisli.zipRows r r = r.map (fun c => (c, c)) := by
  simpa using Kleisli.zipRows_map id r

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : zip_grids_diag -/
theorem zip_grids_diag (g : Grid) :
    Kleisli.zipGrids g g = g.flatMap (fun r => r.map (fun c => (c, c))) := by
  simpa using Kleisli.zipGrids_map id g

/-- `TF unit` is `list unit`: every length occurs.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : TF_unit_unbounded, TF_neq_TN_witness -/
theorem TF_unit_unbounded : (∀ n : Nat, ∃ l : List Unit, l.length = n) ∧
    ∃ l : List Unit, l.length = 2 :=
  ⟨fun n => ⟨List.replicate n (), List.length_replicate⟩, ⟨[(), ()], rfl⟩⟩

/-! ## `ARC2_NAxisComponents.v` -/

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : pos_insert_preserves -/
theorem pos_insert_preserves (p q : Components.Pos) (xs : List Components.Pos)
    (h : Components.posInList p xs = true) :
    Components.posInList p (Components.posInsert q xs) = true := by
  rw [Components.posInList_iff] at h ⊢
  exact Components.mem_posInsert.2 (Or.inr h)

/-- For all row and column index lists (Lean's `allPositions_length` is the case
  `rs = range rows`, `cs = range cols`).
  ORACLE: arc-agi/ARC2_NAxisComponents.v : flat_map_row_length -/
theorem flat_map_row_length (rs cs : List Nat) :
    (rs.flatMap (fun r => cs.map (fun c => (r, c)))).length = rs.length * cs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Rocq's `size_invariant`, an option-valued comparison of size signatures.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : size_invariant -/
def sizeInvariant (gIn gOut : Grid) : Option (List Nat) :=
  if Components.sizeSignature gIn = Components.sizeSignature gOut then
    some (Components.sizeSignature gIn) else none

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : size_invariant_refl -/
theorem size_invariant_refl (g : Grid) : sizeInvariant g g = some (Components.sizeSignature g) := by
  simp [sizeInvariant]

/-! ## `ARC2_ComponentRules.v` -/

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : apply_count_to_color_dims -/
theorem apply_count_to_color_dims (g : Grid) :
    ∃ g', ComponentRules.applyComponentRule .countToColor g 0 = some g' ∧
      gridRows g' = 1 ∧ gridCols g' = 1 :=
  ⟨_, rfl, ComponentRules.countToColor_dims g⟩

/-- `default_color = 0`.
  ORACLE: arc-agi/ARC2_ComponentRules.v : apply_fill_background_default_is_id -/
theorem apply_fill_background_default_is_id (g : Grid) :
    ComponentRules.applyComponentRule .fillBackground g 0 = some g := by
  simp [ComponentRules.applyComponentRule, ComponentRules.fillBackground_zero]

/-! ## `ARC2_SolverSoundness.v` -/

/-- The detector itself returns `Preserve` (Lean's `self_and_flipH` states only the image
  under `family_to_transform`, which also sends `Identity` and `Unknown` to the identity).
  ORACLE: arc-agi/ARC2_SolverSoundness.v : detect_left_inverse_preserve -/
theorem detect_left_inverse_preserve (g : Grid) : Soundness.detect g g = .preserve := by
  simp [Soundness.detect, gridEqb_refl]

/-! ## `ARC2_TaskReader.v` -/

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_row_singleton, parse_row_some,
  parse_row_none_means_bad -/
theorem parse_row_facts :
    (∀ xs : List Nat, (Reader.parseRow xs).isSome ↔ ∀ x ∈ xs, x < 10) ∧
    (∀ n, n < 10 → ∃ c, Reader.parseRow [n] = some [c]) ∧
    (∀ xs cs, Reader.parseRow xs = some cs → ∀ x ∈ xs, x < 10) ∧
    (∀ xs, Reader.parseRow xs = none → ∃ x ∈ xs, 10 ≤ x) := by
  have iff : ∀ xs : List Nat, (Reader.parseRow xs).isSome ↔ ∀ x ∈ xs, x < 10 := by
    intro xs
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨cs, h⟩ x hx
      rw [← (Reader.parseRow_eq_some_iff _ _).1 h] at hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
      exact toNat_lt c
    · intro h
      refine ⟨xs.map natToColorTotal, (Reader.parseRow_eq_some_iff _ _).2 ?_⟩
      rw [List.map_map]
      conv_rhs => rw [← List.map_id xs]
      exact List.map_congr_left (fun x hx => toNat_natToColorTotal (h x hx))
  refine ⟨iff, fun n hn => ⟨natToColorTotal n, (Reader.parseRow_eq_some_iff _ _).2 ?_⟩,
    fun xs cs h => (iff xs).1 (by rw [h]; rfl), fun xs h => ?_⟩
  · simp [toNat_natToColorTotal hn]
  · by_contra hc
    have : ∀ x ∈ xs, x < 10 := fun x hx => by
      by_contra hx'
      exact hc ⟨x, hx, Nat.le_of_not_lt hx'⟩
    have hs := (iff xs).2 this
    rw [h] at hs
    exact Bool.false_ne_true hs

/-- ORACLE: arc-agi/ARC2_TaskReader.v : valid_demo_parses -/
theorem valid_demo_parses (rd : Reader.RawDemo) (h : Reader.Valid rd.1 ∧ Reader.Valid rd.2) :
    ∃ d, Reader.parseDemo rd = some d := by
  obtain ⟨g1, e1⟩ := Option.isSome_iff_exists.1 ((Reader.parseGrid_isSome_iff _).2 h.1)
  obtain ⟨g2, e2⟩ := Option.isSome_iff_exists.1 ((Reader.parseGrid_isSome_iff _).2 h.2)
  exact ⟨(g1, g2), by simp [Reader.parseDemo, e1, e2]⟩

/-! ## `ARC2_TaskConcat.v`: the concrete instances, as Rocq states them -/

section TaskConcat
open TDLean.ARC.TaskCategory

/-- ORACLE: arc-agi/ARC2_TaskConcat.v : n_axis_flip_h_flip_v_factors,
  n_axis_transpose_flip_h_factors, task_morphism_concat_factors_flip_h_double,
  flip_h_transpose_dont_commute_under_concat -/
theorem task_concat_instances :
    nAxis (flipHTask ++ flipVTask) base = nAxis flipVTask (nAxis flipHTask base) ∧
    nAxis (transposeTask ++ flipHTask) base = nAxis transposeTask (nAxis flipHTask base) ∧
    taskMorphism (flipHTask ++ flipHTask) [[.C7, .C8], [.C9, .C0]] =
      taskMorphism flipHTask (taskMorphism flipHTask [[.C7, .C8], [.C9, .C0]]) ∧
    taskMorphism (flipHTask ++ transposeTask) base ≠
      taskMorphism (transposeTask ++ flipHTask) base := by
  decide

end TaskConcat

/-! ## `OrderTrick.v` -/

/-- ORACLE: arc-agi/OrderTrick.v : depth_zero_solvable -/
theorem depth_zero_solvable (t : Nat) (F : Landscape.FormalSystem)
    (h : Landscape.TaskDepth 0 t F) : F.kernel t ∧ (Landscape.absorb F t).domain t :=
  ⟨Landscape.depth_zero_kernel h, (Landscape.absorb_spec F t).1⟩

end TDLean.ARC.CoqCover40
