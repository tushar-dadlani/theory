/-
  TDLean.ARC.Lifting -- `arc-agi/ARC2_SoundnessLifting.v` and `arc-agi/ARC2_TaskRunner.v`:
  binding a `nat`-grid solver to `Color10` grids by `deserialize ∘ ns ∘ serialize`.

  ORACLE: arc-agi/ARC2_SoundnessLifting.v, arc-agi/ARC2_TaskRunner.v

  WHAT THE ROCQ FILES PROVE. Both files re-declare the same binding (`bind_solver`) and the
  same bound solver (`kleisli_color` = `kleisli_color_solver` = `bind_solver
  demo_lookup_solver`, whose fallback is the identity). Their content is
  `deserialize ∘ serialize = id`: if `ns` outputs `serialize go`, the bound solver outputs
  `go` (`soundness_lifts_general`, `bind_solver_commutes_on_color_image`). Everything else is
  that law instantiated, `reflexivity` on 2×2 grids, or unfolding:
  * `nat_sound_for t ns` is `∀ …, ns demos test = go ∨ True`, so it holds of every solver.
  * `bind_solver_inverts` (the "bidirectional conjugation") is the definition of
    `bind_solver` read backwards. The comment above it, "when bind returns go, the underlying
    ns must have produced serialize go", is false (`bind_converse_false`).
  * `ARC2_TaskRunner.v`'s banner says the bound solver is the integrated solver
    ("the actual integrated solver … conforms"); it binds `demo_lookup_solver` only. It also
    claims "matching the i-th demo input returns the i-th demo output", which is false when
    two demos share an input (`ith_demo_recovery_false`); the lookup returns the first.
    Its banner item 5 ("the seven-symbol invariant") is never stated.

  HERE.
  * `kleisliColor_eq`: the bound lookup solver in closed form (first demo with that input,
    else the test itself). Absent in Rocq, which proves only the head-demo case.
  * `bind_transform_exact`: for every transform of the file's language, the conjugation is
    EXACT: `serialize (bind (eval t) g) = eval t (serialize g)`, because every transform only
    moves cells (`eval_entries`). Rocq proves only `bind … = deserialize (eval t (serialize g))`,
    which is the definition.
  * `bind_converse_false`, `ith_demo_recovery_false`, `natSoundFor_vacuous`.
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Lifting

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate180 | transpose
  | compose (t₁ t₂ : Transform)
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : eval, arc_compose -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rotate180 => ARC.rotate180
  | .transpose => ARC.transpose
  | .compose t₁ t₂ => eval t₁ ∘ eval t₂

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : nat_consistent -/
def NatConsistent (t : Transform) (d : NatDemo) : Prop := eval t d.1 = d.2

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : color_consistent -/
def ColorConsistent (t : Transform) (d : Demo) : Prop :=
  eval t (serializeGrid d.1) = serializeGrid d.2

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : color_consistent_iff_nat_consistent,
  nat_to_color_consistency, color_to_nat_consistency -/
theorem color_consistent_iff_nat_consistent (t : Transform) (gi go : CGrid) :
    ColorConsistent t (gi, go) ↔ NatConsistent t (serializeGrid gi, serializeGrid go) :=
  Iff.rfl

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : serialize_grid_injective;
  arc-agi/ARC2_TaskRunner.v : serialize_grid_injective -/
theorem serializeGrid_inj {a b : CGrid} : serializeGrid a = serializeGrid b ↔ a = b :=
  ⟨fun h => by rw [← deserialize_serialize a, h, deserialize_serialize], congrArg _⟩

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : demo_lookup_solver;
  arc-agi/ARC2_TaskRunner.v : demo_lookup_solver -/
def demoLookupSolver (ds : List NatDemo) (test : Grid) : Grid := (demoLookup ds test).getD test

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : kleisli_color;
  arc-agi/ARC2_TaskRunner.v : kleisli_color_solver -/
def kleisliColor : Solver := bindSolver demoLookupSolver

/-- The bound lookup solver in closed form: the output of the FIRST demo whose input is the
  test, else the test itself.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : demo_recovery_soundness, demo_lookup_serialize_head,
  identity_demo_soundness, demo_lookup_soundness_recovery;
  arc-agi/ARC2_TaskRunner.v : kleisli_color_solver_recovers_first_demo -/
theorem kleisliColor_eq (ds : List Demo) (g : CGrid) :
    kleisliColor ds g = ((ds.find? (fun d => decide (d.1 = g))).map Prod.snd).getD g := by
  induction ds with
  | nil => simp [kleisliColor, bindSolver, demoLookupSolver, demoLookup, serializeDemos,
      deserialize_serialize]
  | cons d ds ih =>
      obtain ⟨gi, go⟩ := d
      simp only [kleisliColor, bindSolver, demoLookupSolver, serializeDemos, List.map_cons,
        demoLookup, gridEqb_eq_decide, serializeGrid_inj] at ih ⊢
      by_cases h : g = gi
      · subst h; simp [deserialize_serialize]
      · have h' : ¬ gi = g := Ne.symm h
        simp only [h, decide_false, Bool.false_eq_true, if_false, List.find?_cons, h',
          decide_false]
        exact ih

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : demo_recovery_soundness;
  arc-agi/ARC2_TaskRunner.v : kleisli_color_solver_recovers_first_demo -/
theorem demo_recovery_soundness (gi go : CGrid) (rest : List Demo) :
    kleisliColor ((gi, go) :: rest) gi = go := by
  simp [kleisliColor_eq]

/-- **Recovery of the i-th demo is false** (`ARC2_TaskRunner.v` banner: "matching the i-th
  demo input returns the i-th demo output"): two demos with input `[[C1]]`.
  ORACLE: arc-agi/ARC2_TaskRunner.v : kleisli_color_solver_recovers_first_demo -/
theorem ith_demo_recovery_false :
    kleisliColor [([[.C1]], [[.C2]]), ([[.C1]], [[.C3]])] [[.C1]] ≠ [[.C3]] := by decide

/-- The general lifting law (the one real statement of both files).
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : soundness_lifts_general, bind_solver_color_image,
  bind_demo_lookup_consistent_with_demo;
  arc-agi/ARC2_TaskRunner.v : bind_solver_commutes_on_color_image, bind_solver_returns_test -/
theorem soundness_lifts_general (ns : List NatDemo → Grid → Grid) (ds : List Demo)
    (test expected : CGrid)
    (h : ns (serializeDemos ds) (serializeGrid test) = serializeGrid expected) :
    bindSolver ns ds test = expected := by
  simp [bindSolver, h, deserialize_serialize]

/-- **The converse is false** (comment at `bind_solver_inverts`: "when bind returns go, the
  underlying ns must have produced serialize go"): `ns` may output a `10`, read back as `C0`.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : bind_solver_inverts -/
theorem bind_converse_false :
    ¬ ∀ (ns : List NatDemo → Grid → Grid) ds test go, bindSolver ns ds test = go →
      ns (serializeDemos ds) (serializeGrid test) = serializeGrid go := by
  intro h
  have := h (fun _ _ => [[10]]) [] [] [[.C0]] (by decide)
  revert this; decide

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : nat_sound_for -/
def NatSoundFor (t : Transform) (ns : List NatDemo → Grid → Grid) : Prop :=
  ∀ ds test go, NatConsistent t (test, go) → ns ds test = go ∨ True

/-- `nat_sound_for` holds of every solver (its body ends in `∨ True`).
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : nat_sound_for -/
theorem natSoundFor_vacuous (t : Transform) (ns : List NatDemo → Grid → Grid) :
    NatSoundFor t ns := fun _ _ _ _ => Or.inr trivial

/-! ## Transforms only move cells -/

/-- Every entry of `f g` is an entry of `g`.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v -- auxiliary to this port -/
def MovesCells (f : Grid → Grid) : Prop := ∀ g, ∀ r ∈ f g, ∀ x ∈ r, ∃ s ∈ g, x ∈ s

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v -- auxiliary to this port -/
theorem heads_mem : ∀ {g : Grid} {x : Nat}, x ∈ heads g → ∃ s ∈ g, x ∈ s
  | [], _, h => by simp [heads] at h
  | [] :: rs, x, h => by
      obtain ⟨s, hs, hx⟩ := heads_mem (g := rs) h
      exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩
  | (c :: r) :: rs, x, h => by
      simp only [heads, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
      · obtain ⟨s, hs, hx⟩ := heads_mem h
        exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v -- auxiliary to this port -/
theorem tails_mem : ∀ {g : Grid} {r : List Nat}, r ∈ tails g → ∃ s ∈ g, ∀ x ∈ r, x ∈ s
  | [], _, h => by simp [tails] at h
  | [] :: rs, r, h => by
      obtain ⟨s, hs, hx⟩ := tails_mem (g := rs) h
      exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩
  | (c :: r') :: rs, r, h => by
      simp only [tails, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx⟩
      · obtain ⟨s, hs, hx⟩ := tails_mem h
        exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v -- auxiliary to this port -/
theorem transposeAux_mem : ∀ (k : Nat) (g : Grid), ∀ r ∈ transposeAux k g, ∀ x ∈ r,
    ∃ s ∈ g, x ∈ s
  | 0, _, _, h, _, _ => by simp [transposeAux] at h
  | _ + 1, [], _, h, _, _ => by simp [transposeAux] at h
  | k + 1, a :: g, r, h, x, hx => by
      rw [transposeAux] at h
      split_ifs at h
      · simp at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact heads_mem hx
        · obtain ⟨s, hs, hxs⟩ := transposeAux_mem k _ r h x hx
          obtain ⟨s', hs', hss'⟩ := tails_mem hs
          exact ⟨s', hs', hss' x hxs⟩

/-- Every transform of the file's language only moves cells.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v -- auxiliary to this port -/
theorem eval_entries : ∀ t : Transform, MovesCells (eval t)
  | .identity, g, r, h, x, hx => ⟨r, h, hx⟩
  | .flipH, g, r, h, x, hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨s, hs, List.mem_reverse.1 hx⟩
  | .flipV, g, r, h, x, hx => ⟨r, List.mem_reverse.1 h, hx⟩
  | .rotate180, g, r, h, x, hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
      exact ⟨s, hs, List.mem_reverse.1 hx⟩
  | .transpose, g, r, h, x, hx => transposeAux_mem _ g r h x hx
  | .compose t₁ t₂, g, r, h, x, hx => by
      obtain ⟨s, hs, hxs⟩ := eval_entries t₁ (eval t₂ g) r h x hx
      exact eval_entries t₂ g s hs x hxs

/-- ORACLE: arc-agi/ARC2_SoundnessLifting.v : transform_solver -/
def transformSolver (t : Transform) : List NatDemo → Grid → Grid := fun _ test => eval t test

/-- **The conjugation is exact** for every transform: the bound solver's output serialises
  to `eval t` of the serialised input. Rocq proves only the definitional unfolding.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : bind_transform_solver_round_trip,
  bind_transform_solver_color_consistent, soundness_lifts_for_transform_solver,
  flip_h_color_soundness, flip_v_color_soundness, rotate_180_color_soundness,
  transpose_color_soundness, bind_transform_solver_compose, identity_color_soundness -/
theorem bind_transform_exact (t : Transform) (ds : List Demo) (g : CGrid) :
    serializeGrid (bindSolver (transformSolver t) ds g) = eval t (serializeGrid g) := by
  simp only [bindSolver, transformSolver]
  rw [serialize_deserialize_iff]
  intro r hr x hx
  obtain ⟨s, hs, hxs⟩ := eval_entries t _ r hr x hx
  obtain ⟨s', _, rfl⟩ := List.mem_map.1 hs
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hxs
  exact toNat_lt c

/-- Color-consistency suffices for the bound transform solver.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : soundness_lifts_for_transform_solver -/
theorem soundness_lifts_for_transform_solver (t : Transform) (gi go : CGrid)
    (h : ColorConsistent t (gi, go)) : bindSolver (transformSolver t) [] gi = go :=
  serializeGrid_inj.1 (by rw [bind_transform_exact]; exact h)

/-- Involutions lift: `flip_h ∘ flip_h` and `flip_v ∘ flip_v` bind to the identity.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : flip_h_self_inverse_color, flip_v_self_inverse_color -/
theorem involutions_lift (g : CGrid) :
    bindSolver (transformSolver (.compose .flipH .flipH)) [] g = g ∧
      bindSolver (transformSolver (.compose .flipV .flipV)) [] g = g := by
  constructor <;> exact soundness_lifts_for_transform_solver _ _ _
    (by simp [ColorConsistent, eval, flipH_flipH, flipV_flipV])

/-- The concrete Rocq checks, by evaluation.
  ORACLE: arc-agi/ARC2_SoundnessLifting.v : concrete_identity_soundness, concrete_demo_recovery,
  concrete_flip_h_soundness, concrete_flip_v_soundness, concrete_rotate_180_soundness,
  concrete_transpose_soundness, concrete_compose_soundness -/
theorem concrete_checks :
    kleisliColor [([[.C1, .C2]], [[.C1, .C2]])] [[.C1, .C2]] = [[.C1, .C2]] ∧
    kleisliColor [([[.C1, .C2]], [[.C2, .C1]])] [[.C1, .C2]] = [[.C2, .C1]] ∧
    bindSolver (transformSolver .flipH) [] [[.C1, .C2, .C3]] = [[.C3, .C2, .C1]] ∧
    bindSolver (transformSolver .flipV) [] [[.C1, .C2], [.C3, .C4], [.C5, .C6]] =
      [[.C5, .C6], [.C3, .C4], [.C1, .C2]] ∧
    bindSolver (transformSolver .rotate180) [] [[.C1, .C2], [.C3, .C4]] =
      [[.C4, .C3], [.C2, .C1]] ∧
    bindSolver (transformSolver .transpose) [] [[.C1, .C2], [.C3, .C4]] =
      [[.C1, .C3], [.C2, .C4]] ∧
    bindSolver (transformSolver (.compose .flipH .rotate180)) [] [[.C1, .C2], [.C3, .C4]] =
      [[.C3, .C4], [.C1, .C2]] := by
  decide

/-! ## `ARC2_TaskRunner.v` -/

/-- Binding the identity `nat` solver gives the identity.
  ORACLE: arc-agi/ARC2_TaskRunner.v : bind_identity_solver, bind_identity_eq_identity_solver -/
theorem bind_identity (ds : List Demo) (test : CGrid) :
    bindSolver (fun _ g => g) ds test = test := deserialize_serialize test

/-- ORACLE: arc-agi/ARC2_TaskRunner.v : run_task_length -/
theorem runTask_length (solve : Solver) (t : Task) : (runTask solve t).length = t.test.length := by
  simp [runTask]

/-- ORACLE: arc-agi/ARC2_TaskRunner.v : run_task_recovers_demo_test -/
theorem runTask_recovers_demo_test (gi go : CGrid) (rest : List Demo) (tests : List CGrid) :
    runTask kleisliColor ⟨(gi, go) :: rest, gi :: tests⟩ =
      go :: runTask kleisliColor ⟨(gi, go) :: rest, tests⟩ := by
  simp [runTask, demo_recovery_soundness]

end TDLean.ARC.Lifting
