/-
  TDLean.ARC.CoqCover33 -- the unnamed results of `arc-agi/ARC2_SoundnessLifting.v`, on the
  objects of `TDLean.ARC.Lifting`.

  Honest summary. The consistency facts are definitional (`rfl`).
  `transform_consistent_demo_recovery` never uses its consistency hypothesis: it is the demo
  lookup (`Lifting.demo_recovery_soundness`). The master conjunction `SOUNDNESS_LIFTING_OK` is
  true; its clause (6) ("bind inverts") is only the unfolding of `bind_solver`, while the
  stronger converse a reader may take from the comment is false (`Lifting.bind_converse_false`).
-/
import TDLean.ARC.Lifting

namespace TDLean.ARC.CoqCover33

open TDLean.ARC TDLean.ARC.Lifting

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : nat_to_color_total_round_trip deserialize_serialize_row deserialize_serialize_grid -/
theorem round_trips :
    (∀ c : Color10, natToColorTotal c.toNat = c) ∧
    (∀ r : List Color10, (r.map Color10.toNat).map natToColorTotal = r) ∧
    (∀ g : CGrid, deserializeGrid (serializeGrid g) = g) := by
  refine ⟨natToColorTotal_toNat, fun r => ?_, deserialize_serialize⟩
  have := deserialize_serialize [r]
  simpa [deserializeGrid, serializeGrid] using this

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : nat_consistent_identity_self nat_consistent_flip_h_self nat_consistent_compose transform_solver_sound compose_consistency -/
theorem consistency_defs (t1 t2 : Transform) (g : Grid) (gi go : CGrid) :
    NatConsistent .identity (g, g) ∧ NatConsistent .flipH (g, ARC.flipH g) ∧
    NatConsistent (.compose t1 t2) (g, eval t1 (eval t2 g)) ∧
    transformSolver t1 [] g = eval t1 g ∧
    (eval t1 (eval t2 (serializeGrid gi)) = serializeGrid go →
      ColorConsistent (.compose t1 t2) (gi, go)) :=
  ⟨rfl, rfl, rfl, rfl, id⟩

/-- The hypothesis is unused: this is the demo lookup.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : transform_consistent_demo_recovery -/
theorem transform_consistent_demo_recovery (t : Transform) (gi go : CGrid) (rest : List Demo)
    (_h : ColorConsistent t (gi, go)) : kleisliColor ((gi, go) :: rest) gi = go :=
  demo_recovery_soundness gi go rest

/-- The master conjunction, assembled from `TDLean.ARC.Lifting`.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : SOUNDNESS_LIFTING_OK -/
theorem soundness_lifting_ok :
    (∀ g : CGrid, deserializeGrid (serializeGrid g) = g) ∧
    (∀ g1 g2 : CGrid, serializeGrid g1 = serializeGrid g2 → g1 = g2) ∧
    (∀ t gi go, ColorConsistent t (gi, go) ↔
      NatConsistent t (serializeGrid gi, serializeGrid go)) ∧
    (∀ gi go rest, kleisliColor ((gi, go) :: rest) gi = go) ∧
    (∀ g rest, kleisliColor ((g, g) :: rest) g = g) ∧
    (∀ (ns : List NatDemo → Grid → Grid) ds test expected,
      ns (serializeDemos ds) (serializeGrid test) = serializeGrid expected →
      bindSolver ns ds test = expected) ∧
    (∀ (ns : List NatDemo → Grid → Grid) ds gi go, bindSolver ns ds gi = go →
      deserializeGrid (ns (serializeDemos ds) (serializeGrid gi)) = go) ∧
    (∀ t gi go, ColorConsistent t (gi, go) → bindSolver (transformSolver t) [] gi = go) ∧
    (∀ g, bindSolver (transformSolver .identity) [] g = g) ∧
    (∀ g, bindSolver (transformSolver .flipH) [] g = deserializeGrid (ARC.flipH (serializeGrid g))) ∧
    (∀ g, bindSolver (transformSolver .flipV) [] g = deserializeGrid (ARC.flipV (serializeGrid g))) ∧
    (∀ g, bindSolver (transformSolver .rotate180) [] g =
      deserializeGrid (ARC.rotate180 (serializeGrid g))) ∧
    (∀ g, bindSolver (transformSolver .transpose) [] g =
      deserializeGrid (ARC.transpose (serializeGrid g))) ∧
    (∀ t1 t2 g, bindSolver (transformSolver (.compose t1 t2)) [] g =
      deserializeGrid (eval t1 (eval t2 (serializeGrid g)))) ∧
    (∀ g, bindSolver (transformSolver (.compose .flipH .flipH)) [] g = g) ∧
    (∀ g, bindSolver (transformSolver (.compose .flipV .flipV)) [] g = g) ∧
    kleisliColor [([[.C1, .C2]], [[.C1, .C2]])] [[.C1, .C2]] = [[.C1, .C2]] ∧
    kleisliColor [([[.C1, .C2]], [[.C2, .C1]])] [[.C1, .C2]] = [[.C2, .C1]] ∧
    bindSolver (transformSolver .flipH) [] [[.C1, .C2, .C3]] = [[.C3, .C2, .C1]] ∧
    bindSolver (transformSolver .rotate180) [] [[.C1, .C2], [.C3, .C4]] =
      [[.C4, .C3], [.C2, .C1]] ∧
    bindSolver (transformSolver (.compose .flipH .rotate180)) [] [[.C1, .C2], [.C3, .C4]] =
      [[.C3, .C4], [.C1, .C2]] := by
  obtain ⟨c1, c2, c3, _, c5, _, c7⟩ := concrete_checks
  refine ⟨deserialize_serialize, fun _ _ h => serializeGrid_inj.1 h,
    color_consistent_iff_nat_consistent, demo_recovery_soundness,
    fun g rest => demo_recovery_soundness g g rest, soundness_lifts_general,
    fun _ _ _ _ h => h, soundness_lifts_for_transform_solver,
    fun g => soundness_lifts_for_transform_solver _ g g rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun g => (involutions_lift g).1, fun g => (involutions_lift g).2, c1, c2, c3, c5, c7⟩

end TDLean.ARC.CoqCover33
