/-
  TDLean.ARC.Categorical -- `bind_solver` as conjugation by the colour serialisation.

  ORACLE: arc-agi/ARC2_CategoricalStructure.v

  WHAT THE ROCQ FILE PROVES. `bind_morphism f := deserialize ∘ f ∘ serialize` sends
  maps on `nat` grids to maps on `Color10` grids. It proves the identity law, and the
  composition law under the hypothesis that the inner map preserves the image of
  `serialize` (`bind_preserves_composition_conditional`); the category laws of function
  composition; image preservation for `flip_h`, `flip_v`; concrete instances by
  `reflexivity`. The banner calls `bind_morphism` "an inner automorphism of the morphism
  monoid"; Part 15 checks `3 + 1 + 3 = 7`.

  HERE.
  * The image of `serialize` is exactly the grids with entries `< 10` (`inImage_iff`).
  * The composition law is false without the hypothesis (`bind_comp_false`), so the
    honest statement is a monoid homomorphism on the submonoid of image-preserving maps
    (`bindHom`).
  * `bind_morphism` is not an automorphism of anything: it is surjective onto all colour
    maps (`bind_surjective`) and not injective (`bind_not_injective`); it is a retraction.
  * Every entry-preserving map preserves the image (`preservesImage_of_entries`); so do all
    the D₄ transforms, transpose included (`transpose_preservesImage`), which Rocq never shows.
-/
import TDLean.ARC.Grid
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Defs

namespace TDLean.ARC.Categorical

open TDLean.ARC

/-- Conjugation of a `nat`-grid map by the serialisation.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_morphism -/
def bindMorphism (f : Grid → Grid) : CGrid → CGrid :=
  fun g => deserializeGrid (f (serializeGrid g))

/-- Functor law 1.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_preserves_identity, concrete_bind_id -/
theorem bind_id : bindMorphism id = id := funext deserialize_serialize

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : in_image_of_sigma -/
def InImage (g : Grid) : Prop := ∃ c : CGrid, g = serializeGrid c

/-- The image of `serialize` is the set of grids with every entry `< 10`. Absent in Rocq.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : serialize_deserialize_on_image,
  image_of_sigma_closed_under_round_trip -/
theorem inImage_iff (g : Grid) : InImage g ↔ ∀ r ∈ g, ∀ x ∈ r, x < 10 := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (serialize_deserialize_iff _).1 (by rw [deserialize_serialize])
  · intro h
    exact ⟨deserializeGrid g, ((serialize_deserialize_iff g).2 h).symm⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : serialize_deserialize_on_image -/
theorem serialize_deserialize_of_inImage {g : Grid} (h : InImage g) :
    serializeGrid (deserializeGrid g) = g := by
  obtain ⟨c, rfl⟩ := h; rw [deserialize_serialize]

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : preserves_image_of_sigma -/
def PreservesImage (f : Grid → Grid) : Prop := ∀ g, InImage g → InImage (f g)

/-- Functor law 2 under the Rocq hypothesis.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_preserves_composition_conditional,
  bind_functorial_on_preserving -/
theorem bind_comp {f g : Grid → Grid} (hg : PreservesImage g) :
    bindMorphism (f ∘ g) = bindMorphism f ∘ bindMorphism g := by
  funext x
  simp only [bindMorphism, Function.comp_apply]
  rw [serialize_deserialize_of_inImage (hg _ ⟨x, rfl⟩)]

/-- Without the hypothesis, composition is not preserved: `g` writes the colour `10`, which
  the round trip turns into `0`. ORACLE: arc-agi/ARC2_CategoricalStructure.v :
  bind_preserves_composition_conditional -/
theorem bind_comp_false :
    ∃ f g : Grid → Grid, bindMorphism (f ∘ g) ≠ bindMorphism f ∘ bindMorphism g := by
  refine ⟨fun h => if h = [[10]] then [[1]] else [[2]], fun _ => [[10]], fun h => ?_⟩
  have := congrFun h []
  revert this
  decide

/-- The image-preserving maps form a submonoid of `Function.End Grid`.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : image_preservation_closed_under_compose,
  identity_preserves_image -/
def preserving : Submonoid (Function.End Grid) where
  carrier := {f | PreservesImage f}
  one_mem' := fun _ h => h
  mul_mem' := fun hf hg _ hx => hf _ (hg _ hx)

/-- The honest form of "bind is a functor": a monoid homomorphism from the image-preserving
  maps to `Function.End CGrid`.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : CATEGORICAL_STRUCTURE_OK -/
def bindHom : preserving →* Function.End CGrid where
  toFun f := bindMorphism f.1
  map_one' := bind_id
  map_mul' _ g := bind_comp g.2

/-- Every colour map is a bound map, by an image-preserving `nat` map.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_morphism -/
theorem bind_surjective (φ : CGrid → CGrid) :
    PreservesImage (serializeGrid ∘ φ ∘ deserializeGrid) ∧
      bindMorphism (serializeGrid ∘ φ ∘ deserializeGrid) = φ := by
  refine ⟨fun g _ => ⟨_, rfl⟩, funext fun x => ?_⟩
  simp [bindMorphism, deserialize_serialize]

/-- `bind_morphism` is not injective, so it is no automorphism ("inner automorphism of the
  morphism monoid" in the banner): maps that differ off the image are identified.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_morphism -/
theorem bind_not_injective : ¬ Function.Injective bindMorphism := by
  intro hinj
  have h : bindMorphism (fun h => if h = [[10]] then [] else h) = bindMorphism id := by
    funext x
    have hx : serializeGrid x ≠ [[10]] := by
      intro e
      have : InImage [[10]] := ⟨x, e.symm⟩
      have := (inImage_iff _).1 this [10] (by simp) 10 (by simp)
      omega
    simp [bindMorphism, hx]
  have := congrFun (hinj h) [[10]]
  simp at this

/-! ## Entry-preserving maps preserve the image -/

/-- Every entry of `f g` is an entry of `g`.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v -- auxiliary to this port -/
def EntryPreserving (f : Grid → Grid) : Prop :=
  ∀ g, ∀ r ∈ f g, ∀ x ∈ r, ∃ s ∈ g, x ∈ s

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v -- auxiliary to this port -/
theorem preservesImage_of_entries {f : Grid → Grid} (hf : EntryPreserving f) :
    PreservesImage f := by
  intro g hg
  rw [inImage_iff] at hg ⊢
  intro r hr x hx
  obtain ⟨s, hs, hxs⟩ := hf g r hr x hx
  exact hg s hs x hxs

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v -- auxiliary to this port -/
theorem mem_heads : ∀ {g : Grid} {x : Nat}, x ∈ heads g → ∃ s ∈ g, x ∈ s
  | [], _, h => by simp [heads] at h
  | [] :: rs, x, h => by
      obtain ⟨s, hs, hx⟩ := mem_heads (g := rs) (by simpa [heads] using h)
      exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩
  | (c :: r) :: rs, x, h => by
      simp only [heads, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨c :: r, by simp, by simp [h]⟩
      · obtain ⟨s, hs, hx⟩ := mem_heads h
        exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v -- auxiliary to this port -/
theorem mem_tails : ∀ {g : Grid} {t : List Nat}, t ∈ tails g → ∃ s ∈ g, ∀ x ∈ t, x ∈ s
  | [], _, h => by simp [tails] at h
  | [] :: rs, t, h => by
      obtain ⟨s, hs, hx⟩ := mem_tails (g := rs) (by simpa [tails] using h)
      exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩
  | (c :: r) :: rs, t, h => by
      simp only [tails, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨c :: t, by simp, fun x hx => by simp [hx]⟩
      · obtain ⟨s, hs, hx⟩ := mem_tails h
        exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v -- auxiliary to this port -/
theorem mem_transposeAux : ∀ (k : Nat) (g : Grid), ∀ r ∈ transposeAux k g, ∀ x ∈ r,
    ∃ s ∈ g, x ∈ s
  | 0, _, r, hr, _, _ => by simp [transposeAux] at hr
  | _ + 1, [], r, hr, _, _ => by simp [transposeAux] at hr
  | k + 1, a :: g, r, hr, x, hx => by
      unfold transposeAux at hr
      split_ifs at hr with h0
      · simp at hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact mem_heads hx
        · obtain ⟨t, ht, hxt⟩ := mem_transposeAux k _ r hr x hx
          obtain ⟨s, hs, hts⟩ := mem_tails ht
          exact ⟨s, hs, hts x hxt⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : flip_h_preserves_image -/
theorem flipH_preservesImage : PreservesImage flipH :=
  preservesImage_of_entries fun g r hr x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact ⟨s, hs, List.mem_reverse.1 hx⟩

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : flip_v_preserves_image -/
theorem flipV_preservesImage : PreservesImage flipV :=
  preservesImage_of_entries fun _ r hr _ hx => ⟨r, List.mem_reverse.1 hr, hx⟩

/-- Absent in Rocq (which treats only the flips).
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : flip_h_preserves_image -/
theorem transpose_preservesImage : PreservesImage transpose :=
  preservesImage_of_entries fun g r hr x hx => mem_transposeAux _ g r hr x hx

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v -- auxiliary to this port -/
theorem rotate180_preservesImage : PreservesImage rotate180 :=
  fun g h => flipV_preservesImage _ (flipH_preservesImage g h)

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_flip_h_compose_flip_v_value -/
theorem bind_flipH_flipV_value :
    bindMorphism (flipH ∘ flipV) [[.C1, .C2], [.C3, .C4]] = [[.C4, .C3], [.C2, .C1]] := by
  decide

/-- `bind_solver` at fixed demos is `bind_morphism`.
  ORACLE: arc-agi/ARC2_CategoricalStructure.v : bind_solver_is_fiberwise_bind_morphism,
  bind_identity_solver -/
theorem bindSolver_fiberwise (ns : List NatDemo → Grid → Grid) (ds : List Demo) :
    bindSolver ns ds = bindMorphism (ns (serializeDemos ds)) := rfl

end TDLean.ARC.Categorical
