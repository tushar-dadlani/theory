/-
  TDLean.Biology.Spectral -- the five "spectral biology" axioms, the stability calculus, and an
  actual Gershgorin certificate.

  ORACLE: biology/bio_spectral_axioms.v

  WHAT THE ROCQ FILE PROVES.
  * Five `Axiom`s. Four are provable and say almost nothing: `SequenceSpace` (take
    `[0, N)`), `PhysicochemicalObservable` (take `h = 0`), `DiracOperator` (take `R = 100`;
    no operator appears), `SpectralTripleWellFormed` ("satisfies Connes' axioms" is rendered
    as `∃ c, c > 0`). The fifth, `SelfReferentiality`, asks for a FINITE list containing every
    natural `i` with `stability i ≤ 0`; for `stability = 0` that is all of ℕ. So it is false,
    and the axiom set is inconsistent (`selfReferentiality_false`). Nothing downstream uses
    the axioms.
  * `stability h R := h − R`; the theorems T1–T4 ("Gershgorin certificate", "K-theory index",
    "epistasis") are linear facts about one integer subtraction. No matrix, eigenvalue or
    index appears.

  HERE. The four provable axioms as theorems, the fifth refuted together with its honest
  bounded form (`selfReferentiality_bounded`), the linear facts in one bundle, and the actual
  Gershgorin certificate that the names cite (absent in Rocq): if every diagonal entry of a
  real matrix exceeds its off-diagonal row sum, every real eigenvalue is positive
  (`gershgorin_certificate`, from mathlib's `eigenvalue_mem_ball`).
-/
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace TDLean.Biology.Spectral

/-! ## The five axioms -/

/-- ORACLE: biology/bio_spectral_axioms.v:47 SequenceSpace -/
theorem sequenceSpace (N : ℕ) (_ : 0 < N) :
    ∃ l : List ℕ, l.length = N ∧ ∀ i ∈ l, i < N :=
  ⟨List.range N, List.length_range, fun _ h => List.mem_range.1 h⟩

/-- ORACLE: biology/bio_spectral_axioms.v:56 PhysicochemicalObservable -/
theorem physicochemicalObservable (aa : ℕ) (_ : aa < 20) : ∃ h : ℤ, -4500 ≤ h ∧ h ≤ 4500 :=
  ⟨0, by decide, by decide⟩

/-- ORACLE: biology/bio_spectral_axioms.v:64 DiracOperator -/
theorem diracOperator (N : ℕ) (h : ℕ → ℤ) (_ : 0 < N)
    (_ : ∀ i < N, -4500 ≤ h i ∧ h i ≤ 4500) :
    ∃ R : ℕ → ℤ, ∀ i < N, 100 ≤ R i ∧ R i ≤ 280 :=
  ⟨fun _ => 100, fun _ _ => ⟨Int.le_refl _, (by decide : (100 : ℤ) ≤ 280)⟩⟩

/-- ORACLE: biology/bio_spectral_axioms.v:84 SpectralTripleWellFormed -/
theorem spectralTripleWellFormed (N : ℕ) (_ : 0 < N) : ∃ c : ℤ, c > 0 := ⟨1, by decide⟩

/-- ORACLE: biology/bio_spectral_axioms.v -- auxiliary to this port -/
theorem le_sum_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | _ :: _, _, List.Mem.head _ => by rw [List.sum_cons]; exact Nat.le_add_right _ _
  | y :: _, _, List.Mem.tail _ h => by have := le_sum_of_mem h; rw [List.sum_cons]; omega

/-- `SelfReferentiality` is false: for `stability = 0` the "binding interface" would be a
  finite list of all naturals. The five axioms are therefore inconsistent.
  ORACLE: biology/bio_spectral_axioms.v:76 SelfReferentiality -/
theorem selfReferentiality_false :
    ¬ ∀ stability : ℕ → ℤ, ∃ l : List ℕ, ∀ i, i ∈ l ↔ stability i ≤ 0 := by
  intro h
  obtain ⟨l, hl⟩ := h (fun _ => 0)
  have := le_sum_of_mem ((hl (l.sum + 1)).2 (Int.le_refl _))
  omega

/-- The honest version, over the residues `[0, N)` of a protein.
  ORACLE: biology/bio_spectral_axioms.v:76 SelfReferentiality -/
theorem selfReferentiality_bounded (N : ℕ) (stability : ℕ → ℤ) :
    ∃ l : List ℕ, ∀ i, i ∈ l ↔ i < N ∧ stability i ≤ 0 :=
  ⟨(List.range N).filter (fun i => decide (stability i ≤ 0)), fun i => by simp⟩

/-! ## The stability calculus -/

/-- ORACLE: biology/bio_spectral_axioms.v : stability -/
def stability (h R : ℤ) : ℤ := h - R

/-- ORACLE: biology/bio_spectral_axioms.v : kindex -/
def kindex (h R : ℤ) : ℤ := if R < h then 1 else 0

/-- All of T1–T4: facts about `h − R`.
  ORACLE: biology/bio_spectral_axioms.v : GershgorinCertificate, GershgorinCertificate_conv,
  TransitionIffNonPositive, OrderedTransitionExclusive, GoF_MutationTopology,
  LoF_MutationTopology, Neutral_MutationTopology_ordered, Neutral_MutationTopology_transition,
  Monotonicity, StabilityDeltaEqualsHydroDelta, HydroToHydrophilicReducesStability,
  EpistasisPropagation, EpistasisBound, EpistasisTransition, OrderedSiteRobust -/
theorem stability_calculus (h h' R R' δ : ℤ) :
    (0 < stability h R ↔ R < h) ∧
    (h ≤ R → R < h' → kindex h' R - kindex h R = 1) ∧
    (R < h → h' ≤ R → kindex h' R - kindex h R = -1) ∧
    stability h' R - stability h R = h' - h ∧
    (R ≠ R' → stability h R ≠ stability h R') ∧
    stability h (R + δ) - stability h R = -δ ∧
    (stability h R = 0 → 0 < δ → stability h (R + δ) < 0) ∧
    (δ < stability h R → 0 ≤ δ → 0 < stability h (R + δ)) := by
  unfold stability kindex
  refine ⟨⟨fun _ => by omega, fun _ => by omega⟩, fun h1 h2 => ?_, fun h1 h2 => ?_, by ring,
    by omega, by ring, by omega,
    by omega⟩
  · rw [if_pos h2, if_neg (by omega)]; rfl
  · rw [if_neg (by omega), if_pos h1]; rfl

/-! ## The actual Gershgorin certificate -/

/-- If every diagonal entry of a real square matrix exceeds the sum of the absolute values of
  the other entries in its row, every real eigenvalue is positive. This is what the name
  `GershgorinCertificate` promises; absent in Rocq.
  ORACLE: biology/bio_spectral_axioms.v : GershgorinCertificate -/
theorem gershgorin_certificate {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hdom : ∀ k, ∑ j ∈ Finset.univ.erase k, ‖A k j‖ < A k k) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : 0 < μ := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have h1 := (abs_le.1 hk).1
  have h2 := hdom k
  linarith

end TDLean.Biology.Spectral
