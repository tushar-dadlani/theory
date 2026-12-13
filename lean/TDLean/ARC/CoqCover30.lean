/-
  TDLean.ARC.CoqCover30 -- the unnamed results of `arc-agi/ARC2_CategoricalStructure.v`,
  restated on the shared `TDLean.ARC.Grid` objects and proved from `TDLean.ARC.Categorical`.

  Honest summary. The "category laws" of `∘n`/`∘c` are function composition (`rfl`); the
  "functoriality" of `bind_morphism` needs the inner map to preserve the image of the
  serialisation (`Categorical.bind_comp`; refuted without, `Categorical.bind_comp_false`);
  `bind_round_trip_is_identity` does not need its hypothesis; `3 + 1 + 3 = 7` is a literal.
-/
import TDLean.ARC.Categorical

namespace TDLean.ARC.CoqCover30

open TDLean.ARC TDLean.ARC.Categorical

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : nat_to_color_total_round_trip -/
theorem nat_to_color_total_round_trip (c : Color10) : natToColorTotal c.toNat = c :=
  natToColorTotal_toNat c

/-- Row and grid round trips.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : deserialize_serialize_row deserialize_serialize_grid -/
theorem deserialize_serialize_row_grid :
    (∀ r : List Color10, (r.map Color10.toNat).map natToColorTotal = r) ∧
    (∀ g : CGrid, deserializeGrid (serializeGrid g) = g) := by
  refine ⟨fun r => ?_, deserialize_serialize⟩
  have := deserialize_serialize [r]
  simpa [deserializeGrid, serializeGrid] using this

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : image_of_sigma_closed_under_round_trip -/
theorem image_of_sigma_closed_under_round_trip (g : CGrid) : InImage (serializeGrid g) :=
  ⟨g, rfl⟩

/-- The category laws for `nat` and colour morphisms are those of function composition.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : nat_id_left nat_id_right nat_compose_assoc color_id_left color_id_right color_compose_assoc -/
theorem compose_laws :
    (∀ f : Grid → Grid, id ∘ f = f) ∧ (∀ f : Grid → Grid, f ∘ id = f) ∧
    (∀ f1 f2 f3 : Grid → Grid, f1 ∘ (f2 ∘ f3) = (f1 ∘ f2) ∘ f3) ∧
    (∀ f : CGrid → CGrid, id ∘ f = f) ∧ (∀ f : CGrid → CGrid, f ∘ id = f) ∧
    (∀ f1 f2 f3 : CGrid → CGrid, f1 ∘ (f2 ∘ f3) = (f1 ∘ f2) ∘ f3) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : identity_preserves_image -/
theorem identity_preserves_image : PreservesImage id := fun _ h => h

/-- The Rocq statement assumes `f` preserves the image too; only `g` is needed.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_functorial_on_preserving flip_h_compose_flip_v_functorial -/
theorem bind_functorial_on_preserving {f g : Grid → Grid} (_hf : PreservesImage f)
    (hg : PreservesImage g) : bindMorphism (f ∘ g) = bindMorphism f ∘ bindMorphism g ∧
    bindMorphism (flipH ∘ flipV) = bindMorphism flipH ∘ bindMorphism flipV :=
  ⟨bind_comp hg, bind_comp flipV_preservesImage⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_compose_pointwise -/
theorem bind_compose_pointwise (f g : Grid → Grid) (x : CGrid)
    (h : InImage (g (serializeGrid x))) :
    bindMorphism (f ∘ g) x = (bindMorphism f ∘ bindMorphism g) x := by
  simp only [bindMorphism, Function.comp_apply, serialize_deserialize_of_inImage h]

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_solver_empty_demos -/
theorem bind_solver_empty_demos (ns : List NatDemo → Grid → Grid) (test : CGrid) :
    bindSolver ns [] test = deserializeGrid (ns [] (serializeGrid test)) := rfl

/-- A literal. ORACLE: arc-agi/ARC2_CategoricalStructure.v : seven_symbol_arity_concrete -/
theorem seven_symbol_arity_concrete : 3 + 1 + 3 = 7 := rfl

/-- True for every `f`: the Rocq hypothesis is unused.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_round_trip_is_identity -/
theorem bind_round_trip_is_identity (f : Grid → Grid) (x : CGrid) :
    deserializeGrid (serializeGrid (bindMorphism f x)) = bindMorphism f x :=
  deserialize_serialize _

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_demos_independent -/
theorem bind_demos_independent (ns : List NatDemo → Grid → Grid)
    (h : ∀ d1 d2 t, ns d1 t = ns d2 t) (d1 d2 : List Demo) (t : CGrid) :
    bindSolver ns d1 t = bindSolver ns d2 t := by
  simp only [bindSolver, h (serializeDemos d1) (serializeDemos d2)]

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : flip_h_twice_is_identity bind_flip_h_twice_is_identity -/
theorem flip_h_twice :
    (∀ g, (flipH ∘ flipH) g = g) ∧ bindMorphism (flipH ∘ flipH) = id := by
  refine ⟨flipH_flipH, funext fun x => ?_⟩
  simp only [bindMorphism, Function.comp_apply, flipH_flipH, deserialize_serialize, id]

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_flip_h_compose_flip_v_concrete -/
theorem bind_flip_h_compose_flip_v_concrete :
    bindMorphism (flipH ∘ flipV) [[.C1, .C2], [.C3, .C4]] =
      (bindMorphism flipH ∘ bindMorphism flipV) [[.C1, .C2], [.C3, .C4]] := by
  decide

end TDLean.ARC.CoqCover30
