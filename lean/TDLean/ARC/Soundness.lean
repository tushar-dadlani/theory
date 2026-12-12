/-
  TDLean.ARC.Soundness -- `arc-agi/ARC2_SolverSoundness.v`: what the detector's "soundness"
  says, and the generalisation theorem its banner promises but never proves.

  ORACLE: arc-agi/ARC2_SolverSoundness.v

  WHAT THE ROCQ FILE PROVES.
  * `detection_is_sound`: if `detect_unified g_in g_out` returns a family other than
    `NR_Unknown`, the matching transform maps `g_in` to `g_out`. This is true and is the
    file's only real content: the detector is a chain of equality tests, and each branch
    certifies the equality it tested.
  * Banner item 3 ("SOUNDNESS THEOREM: when demos are t-consistent for an atomic … t, the
    integrated solver agrees with `eval t` on every grid") and item 5 ("GENERALIZATION")
    are never proved. `consensus_generalizes` is `x = x`; `consensus_test_correct` assumes
    the test pair already detects to the same family, i.e. assumes its conclusion.
    `consensus_transform` reads only the FIRST demo and ignores the rest.
  * Five of the thirteen "atomic" transforms (`keep_largest_op`, `keep_smallest_op`,
    `recolor_by_size_op`, `fill_background_op`, `recolor_only_op`) are `fun g => g`.

  HERE.
  * `detection_is_sound` (confirmed), with `detect_never` (the detector never returns six of
    its fifteen families).
  * `ground_truth_generalization_false`: the banner's soundness theorem is FALSE. A demo
    consistent with `flip_h` whose input is a palindrome detects as `Preserve`, and the
    solver then answers the identity on a non-palindromic test.
  * `identifiable_recovers`, `identifiable_generalizes`: the TRUE version. If the eight
    candidate images of the demo input are pairwise distinct, detection returns exactly the
    ground-truth transform, so the solver agrees with it on every grid. On a rectangular
    grid this hypothesis is decidable and holds, e.g., on `[[1,2],[3,4]]`.
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Soundness

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : count_to_color_op -/
def countToColor (g : Grid) : Grid := [[g.length]]

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose
  | keepLargest | keepSmallest | recolorBySize | countToColor | fillBackground | recolorOnly
  | compose (t₁ t₂ : Transform)
  deriving DecidableEq, Repr

/-- The stubs are the identity, as in Rocq.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : eval, keep_largest_op, keep_smallest_op,
  recolor_by_size_op, fill_background_op, recolor_only_op -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rotate90 => ARC.rotate90
  | .rotate180 => ARC.rotate180
  | .rotate270 => ARC.rotate270
  | .transpose => ARC.transpose
  | .keepLargest => id
  | .keepSmallest => id
  | .recolorBySize => id
  | .countToColor => Soundness.countToColor
  | .fillBackground => id
  | .recolorOnly => id
  | .compose t₁ t₂ => eval t₁ ∘ eval t₂

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : NRuleFamily -/
inductive Family
  | identity | preserve | recolorOnly | flipH | flipV | rotate90 | rotate180 | rotate270
  | transpose | keepLargest | keepSmallest | recolorBySize | countToColor | fillBackground
  | unknown
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : family_to_transform -/
def familyToTransform : Family → Transform
  | .identity => .identity
  | .preserve => .identity
  | .recolorOnly => .recolorOnly
  | .flipH => .flipH
  | .flipV => .flipV
  | .rotate90 => .rotate90
  | .rotate180 => .rotate180
  | .rotate270 => .rotate270
  | .transpose => .transpose
  | .keepLargest => .keepLargest
  | .keepSmallest => .keepSmallest
  | .recolorBySize => .recolorBySize
  | .countToColor => .countToColor
  | .fillBackground => .fillBackground
  | .unknown => .identity

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : detect_unified -/
def detect (gi go : Grid) : Family :=
  if gridEqb go gi then .preserve
  else if gridEqb go (ARC.flipH gi) then .flipH
  else if gridEqb go (ARC.flipV gi) then .flipV
  else if gridEqb go (ARC.rotate180 gi) then .rotate180
  else if gridEqb go (ARC.transpose gi) then .transpose
  else if gridEqb go (ARC.rotate90 gi) then .rotate90
  else if gridEqb go (ARC.rotate270 gi) then .rotate270
  else if gridEqb go (Soundness.countToColor gi) then .countToColor
  else .unknown

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : demo_to_transform -/
def demoToTransform (d : Grid × Grid) : Transform := familyToTransform (detect d.1 d.2)

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : demo_consistent -/
def DemoConsistent (t : Transform) (d : Grid × Grid) : Prop := eval t d.1 = d.2

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : solve_single -/
def solveSingle (d : Grid × Grid) : Grid → Grid := eval (demoToTransform d)

/-- When detection succeeds, the detected transform reproduces the demo.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : detection_is_sound, detect_correct_preserve,
  detect_correct_flip_h, detect_correct_flip_v, detect_correct_rotate_180,
  detect_correct_transpose, detect_correct_rotate_90, detect_correct_rotate_270,
  detect_correct_count_to_color, demo_to_transform_consistent, solve_single_recovers_demo -/
theorem detection_is_sound (gi go : Grid) (h : detect gi go ≠ .unknown) :
    eval (familyToTransform (detect gi go)) gi = go := by
  unfold detect at *
  simp only [gridEqb_eq_decide, decide_eq_true_eq] at *
  split_ifs at * with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    first | exact absurd rfl h | (subst_vars; rfl)

/-- The detector never returns six of its fifteen families (Rocq discharges these cases
  one by one inside `detection_is_sound`).
  ORACLE: arc-agi/ARC2_SolverSoundness.v : detection_is_sound -/
theorem detect_never (gi go : Grid) :
    detect gi go ∉ [.identity, .recolorOnly, .keepLargest, .keepSmallest, .recolorBySize,
      .fillBackground] := by
  unfold detect
  split_ifs <;> decide

/-- Two demos with the same detected family are both consistent with it.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : two_demos_consensus_sound -/
theorem two_demos_consensus_sound {g₁ g₁' g₂ g₂' : Grid} {f : Family}
    (h₁ : detect g₁ g₁' = f) (h₂ : detect g₂ g₂' = f) (hf : f ≠ .unknown) :
    eval (familyToTransform f) g₁ = g₁' ∧ eval (familyToTransform f) g₂ = g₂' := by
  subst h₁
  exact ⟨detection_is_sound _ _ hf, h₂ ▸ detection_is_sound _ _ (h₂ ▸ hf)⟩

/-- Self-demos detect as the identity; non-palindromic `flip_h` demos detect as `flip_h`.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : solver_sound_for_identity, solver_sound_for_flip_h,
  detect_left_inverse_preserve -/
theorem self_and_flipH (g : Grid) :
    demoToTransform (g, g) = .identity ∧
      (ARC.flipH g ≠ g → demoToTransform (g, ARC.flipH g) = .flipH) := by
  refine ⟨by simp [demoToTransform, detect, gridEqb_refl, familyToTransform], fun h => ?_⟩
  have : gridEqb (ARC.flipH g) g = false := by simpa [gridEqb_eq_decide] using h
  simp [demoToTransform, detect, this, gridEqb_refl, familyToTransform]

/-- **The banner's soundness theorem is false.** "When demos are t-consistent for an atomic
  family-detected transform t, the integrated solver agrees with eval t on every grid":
  the demo `([[1,1]], [[1,1]])` is consistent with `flip_h`, detection succeeds (as
  `Preserve`), and on the test `[[1,2]]` the solver answers `[[1,2]]`, not `[[2,1]]`.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : consensus_generalizes, consensus_test_correct -/
theorem ground_truth_generalization_false :
    ¬ ∀ (t : Transform) (gi go test : Grid), DemoConsistent t (gi, go) →
      detect gi go ≠ .unknown → solveSingle (gi, go) test = eval t test := by
  intro h
  have := h .flipH [[1, 1]] [[1, 1]] [[1, 2]] (by show eval .flipH [[1, 1]] = [[1, 1]]; decide)
    (by decide)
  revert this; decide

/-- The eight candidate images, in the detector's order.
  ORACLE: arc-agi/ARC2_SolverSoundness.v -- auxiliary to this port -/
def candidates (g : Grid) : List Grid :=
  [g, ARC.flipH g, ARC.flipV g, ARC.rotate180 g, ARC.transpose g, ARC.rotate90 g,
    ARC.rotate270 g, Soundness.countToColor g]

/-- The transforms the detector can name, in the same order.
  ORACLE: arc-agi/ARC2_SolverSoundness.v -- auxiliary to this port -/
def detectable : List Transform :=
  [.identity, .flipH, .flipV, .rotate180, .transpose, .rotate90, .rotate270, .countToColor]

/-- **Identifiability (absent in Rocq).** If the eight candidate images of the demo input are
  pairwise distinct, detection returns exactly the ground-truth transform.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : demo_to_transform, detect_unified -/
theorem identifiable_recovers {g : Grid} (hg : (candidates g).Nodup) {t : Transform}
    (ht : t ∈ detectable) : demoToTransform (g, eval t g) = t := by
  simp only [candidates, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hg
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b2, b3, b4, b5, b6, b7⟩, ⟨c3, c4, c5, c6, c7⟩,
    ⟨d4, d5, d6, d7⟩, ⟨e5, e6, e7⟩, ⟨f6, f7⟩, g7⟩ := hg
  simp only [detectable, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [demoToTransform, detect, eval, familyToTransform, gridEqb_eq_decide,
      Ne.symm, *]

/-- **The true generalisation theorem.** Under identifiability, a demo consistent with `t`
  makes the single-demo solver equal to `eval t` on EVERY test grid.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : SOUNDNESS_OK -/
theorem identifiable_generalizes {g : Grid} (hg : (candidates g).Nodup) {t : Transform}
    (ht : t ∈ detectable) (test : Grid) : solveSingle (g, eval t g) test = eval t test := by
  rw [solveSingle, identifiable_recovers hg ht]

/-- The identifiability hypothesis is met, e.g., by `[[1,2],[3,4]]`.
  ORACLE: arc-agi/ARC2_SolverSoundness.v -- auxiliary to this port -/
theorem identifiable_example : (candidates [[1, 2], [3, 4]]).Nodup := by decide

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : is_atomic -/
def IsAtomic : Transform → Bool
  | .compose _ _ => false
  | _ => true

/-- ORACLE: arc-agi/ARC2_SolverSoundness.v : atomic_classification -/
theorem atomic_classification (t : Transform) (h : IsAtomic t = true) : ∀ a b, t ≠ .compose a b := by
  intro a b e; subst e; simp [IsAtomic] at h

/-- Five of the thirteen atomic transforms are the identity function.
  ORACLE: arc-agi/ARC2_SolverSoundness.v : keep_largest_op, keep_smallest_op,
  recolor_by_size_op, fill_background_op, recolor_only_op -/
theorem stubs_are_identity :
    ∀ t ∈ [Transform.keepLargest, .keepSmallest, .recolorBySize, .fillBackground,
      .recolorOnly], eval t = id := by
  simp [eval]

end TDLean.ARC.Soundness
