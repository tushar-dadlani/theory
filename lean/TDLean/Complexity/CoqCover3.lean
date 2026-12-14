/-
  TDLean.Complexity.CoqCover3 -- the unnamed results of the "P vs NP" files of `complexity-sat/`
  whose content is definitional (phase 2 of the Coq migration).

  **None of these is about P vs NP.** What each file's results say:
  * `PNPBoundary.v`: `in_effect_zone disc_point obs` is `depth obs ≤ 1`, true of every depth by the
    `Depth` record's own field. So the file's `P_equals_NP` (`∃ obs, ∀ c, InNP c → depth obs ≤ 1`)
    is **provable** (`pnpBoundary_P_equals_NP`) and its `P_neq_NP` refutable; every "theorem" is
    that field, a projection of a two-field record, or a `TowerConstruction` lemma about
    `FormalSystem`s (whose tower is stationary). `TOWER_RESOLVES_PNP` is `vanishing_unit`.
  * `PaperProof_PNP.v`: "P = NP" is `solve_0deg n := n` and `canonical_witness n := n`, so
    `P_equals_NP_paper_proof` is `n = n`; the rest is `1 ∣ n`, `n / 1 = n` and `3·4 = 2·6`.
  * `PvsNP.v`: three facts about `t ↦ 1 − t` on ℝ.
  * `PvsNP_BothAxes.v`: `P_eq_NP Axis45 := False`, so "P ≠ NP" is `False = False`;
    `linear_cost n := n = linear_verify_cost n` is "P = NP"; `gaussian_verify_cost := 1`.
  * `TriadicComplexity.v`: two hand-made cost triples `(n, 1, 1)`, `(1, n, 1)`;
    "Gaussian factoring is O(1)" is `tc_F factor_cost := fun _ => 1`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Spectral.TowerConstruction
import TDLean.Complexity.TriadicCost
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import TDLean.Core.NatLogSqrt

namespace TDLean.Complexity.CoqCover3

/-! ### `PNPBoundary.v` -/

/-- `packages/GHS/Triple.v : Depth` -- a rational in `(0, 1]`. -/
abbrev Depth := {q : ℚ // 0 < q ∧ q ≤ 1}

/-- `Triple.v : disc_point`, `gauge_circ`, `in_effect_zone`. -/
def discPoint : Depth := ⟨1, by norm_num, le_refl _⟩
def gaugeCirc : Depth := ⟨1 / 3, by norm_num, by norm_num⟩
def InEffectZone (d obs : Depth) : Prop := obs.1 ≤ d.1

/-- `PNPBoundary.v : ComplexityClass`, `Computation`, `is_verifiable`. -/
inductive CClass | InP | InNP | InExpTime | Undecided
  deriving DecidableEq

structure Computation where
  cls : CClass
  hasCert : Bool

def IsVerifiable (c : Computation) : Prop :=
  match c.cls with
  | .InP => True
  | .InNP => c.hasCert = true
  | _ => False

/-- `PNPBoundary.v : P_equals_NP`. -/
def PEqualsNP : Prop := ∃ obs : Depth, ∀ c : Computation, c.cls = .InNP → InEffectZone discPoint obs

/-- `in_effect_zone disc_point obs` holds for every `obs`: it is the record field `depth ≤ 1`. -/
theorem disc_always_effect (obs : Depth) : InEffectZone discPoint obs := obs.2.2

/-- The file's own "P = NP" is provable, so its `P_neq_NP` is refutable inside the file. -/
theorem pnpBoundary_P_equals_NP : PEqualsNP := ⟨discPoint, fun _ _ => disc_always_effect _⟩

/-- `PNPBoundary.v : SpectralInstance`, `verify_computation` (constant `mkComp InP true`). -/
structure SpectralInstance where
  constraintCount : ℕ
  violationCount : ℕ

def verifyComputation (_ : SpectralInstance) : Computation := ⟨.InP, true⟩

open TDLean.Spectral.EigenSystem (FormalSystem tower tower_limit)

/-- Every result of `PNPBoundary.v`. The ones named after P vs NP are the record field
  `depth ≤ 1` (`P_IN_EFFECT_ZONE`, `NP_ORACLE_SHIFTS_OBSERVER`, `OBSERVER_IS_BOUNDARY`,
  `VERIFY_ALWAYS_EFFECT`), a projection (`PNP_BOUNDARY_THEOREM` unfolds the definition), a fact
  about the literal record `mkComp InNP false` (`NP_WITHOUT_CERT_MAY_BE_CAUSE`,
  `SOLVING_*_CERT`), or `TowerConstruction`'s `vanishing_unit` / `limit_subsumes` /
  `limit_is_fixed_point` (`pnp_kernel_ascends`, `TOWER_RESOLVES_PNP`).
  ORACLE: complexity-sat/PNPBoundary.v : P_IN_EFFECT_ZONE disc_always_effect NP_ORACLE_SHIFTS_OBSERVER NP_WITHOUT_CERT_MAY_BE_CAUSE PNP_BOUNDARY_THEOREM OBSERVER_IS_BOUNDARY SPECTRAL_ACTION_IS_VERIFICATION VERIFY_ALWAYS_EFFECT SOLVING_NOT_VERIFIABLE_WITHOUT_CERT SOLVING_VERIFIABLE_WITH_CERT PNP_ASYMMETRY pnp_kernel_ascends TOWER_RESOLVES_PNP PNP_SPECTRAL_BOUNDARY -/
theorem pnpBoundary_all :
    (∀ (obs : Depth) (c : Computation), c.cls = .InP → InEffectZone discPoint obs) ∧
    (∀ obs, InEffectZone discPoint obs) ∧
    (∀ (c : Computation) obs, c.cls = .InNP → c.hasCert = true → InEffectZone discPoint obs) ∧
    (∃ (c : Computation) (_ : Depth), c.cls = .InNP ∧ c.hasCert = false ∧ ¬ c.hasCert = true) ∧
    (PEqualsNP → ∃ obs : Depth, ∀ c : Computation, c.cls = .InNP → InEffectZone discPoint obs) ∧
    InEffectZone discPoint gaugeCirc ∧
    (∀ s, (verifyComputation s).cls = .InP) ∧
    (∀ (_ : SpectralInstance) obs, InEffectZone discPoint obs) ∧
    ¬ IsVerifiable ⟨.InNP, false⟩ ∧ IsVerifiable ⟨.InNP, true⟩ ∧
    (∀ obs, InEffectZone discPoint obs ∧ ¬ IsVerifiable ⟨.InNP, false⟩) ∧
    (∀ (F0 : FormalSystem) p, (tower F0 0).kernel p → (tower F0 1).domain p) ∧
    (∀ (F0 : FormalSystem) p, (tower F0 0).kernel p →
      (tower F0 1).domain p ∧ (tower_limit F0).domain p) ∧
    (∀ (F0 : FormalSystem) n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
    (∀ (F0 : FormalSystem) p, ¬ (tower_limit F0).kernel p) := by
  refine ⟨fun obs _ _ => disc_always_effect obs, disc_always_effect,
    fun _ obs _ _ => disc_always_effect obs, ⟨⟨.InNP, false⟩, gaugeCirc, rfl, rfl, by decide⟩,
    fun h => h, disc_always_effect _, fun _ => rfl, fun _ obs => disc_always_effect obs,
    fun h => Bool.false_ne_true h, rfl, fun obs => ⟨disc_always_effect obs, fun h => Bool.false_ne_true h⟩,
    fun F0 p h => TDLean.Spectral.TowerConstruction.vanishing_unit F0 0 p h,
    fun F0 p h => ⟨TDLean.Spectral.TowerConstruction.vanishing_unit F0 0 p h,
      TDLean.Spectral.TowerConstruction.limit_subsumes F0 1 p
        (TDLean.Spectral.TowerConstruction.vanishing_unit F0 0 p h)⟩,
    TDLean.Spectral.TowerConstruction.vanishing_unit,
    TDLean.Spectral.TowerConstruction.limit_is_fixed_point⟩

/-! ### `PaperProof_PNP.v` -/

/-- `PaperProof_PNP.v : position_0deg`, `solve_0deg`, `canonical_witness` (all the identity),
  `verify_0deg`, `verify_factoring`. -/
def position0 (n : ℕ) : ℕ := n
def solve0 (n : ℕ) : ℕ := position0 n
def canonicalWitness (n : ℕ) : ℕ := n
def verify0 (n w : ℕ) : Bool := w == position0 n
def verifyFactoring (n a b : ℕ) : Bool := a * b == n

/-- "P = NP by paper proof": every conjunct is `n = n`, `1 ∣ n`, `n / 1 = n`, or `3·4 = 2·6`.
  ORACLE: complexity-sat/PaperProof_PNP.v : canonical_witness_always_verifies solve_equals_witness P_equals_NP_paper_proof one_I_related_to_all division_is_reading paper_proof_geometric diagonal_ambiguity verify_is_direct construction_requires_search P_NP_by_paper_and_geometry -/
theorem paperProof_all :
    (∀ n, verify0 n (canonicalWitness n) = true) ∧
    (∀ n, solve0 n = canonicalWitness n) ∧
    (∀ n, solve0 n = canonicalWitness n ∧ verify0 n (canonicalWitness n) = true ∧
      solve0 n = position0 n ∧ canonicalWitness n = position0 n) ∧
    (∀ n : ℕ, n ≥ 1 → 1 ∣ n) ∧ (∀ n : ℕ, n ≥ 1 → n / 1 = n) ∧
    (∀ n, position0 n = n) ∧
    (3 * 4 = 12 ∧ 2 * 6 = 12 ∧ (3, 4) ≠ (2, 6) ∧ 3 * 4 = 2 * 6) ∧
    (∀ a b, verifyFactoring (a * b) a b = true) ∧
    (∃ n a1 b1 a2 b2 : ℕ, a1 * b1 = n ∧ a2 * b2 = n ∧ a1 ≠ a2 ∧
      verifyFactoring n a1 b1 = true ∧ verifyFactoring n a2 b2 = true) := by
  refine ⟨fun n => beq_iff_eq.2 rfl, fun _ => rfl,
    fun n => ⟨rfl, beq_iff_eq.2 rfl, rfl, rfl⟩, fun _ _ => one_dvd _, fun n _ => Nat.div_one n,
    fun _ => rfl, ⟨rfl, rfl, by decide, rfl⟩, fun _ _ => beq_iff_eq.2 rfl,
    ⟨12, 3, 4, 2, 6, rfl, rfl, by decide, rfl, rfl⟩⟩

/-! ### `PvsNP.v` -/

/-- `PvsNP.v : Computation_SelfDualMap` -- `t ↦ 1 − t`. -/
def selfDualMap (t : ℝ) : ℝ := 1 - t

/-- "P and NP are dual", "NP-complete is the midpoint", "P = NP requires the wrong fixed point":
  three evaluations of `t ↦ 1 − t`.
  ORACLE: complexity-sat/PvsNP.v : P_NP_are_dual NP_complete_is_midpoint P_equals_NP_requires_wrong_fixed_point -/
theorem pvsnp_selfDual :
    (selfDualMap 0 = 1 ∧ selfDualMap 1 = 0) ∧ selfDualMap (1 / 2) = 1 / 2 ∧
    (selfDualMap 0 = 0 → False) := by
  refine ⟨⟨by norm_num [selfDualMap], by norm_num [selfDualMap]⟩, by norm_num [selfDualMap],
    fun h => by norm_num [selfDualMap] at h⟩

/-! ### `PvsNP_BothAxes.v` -/

/-- `PvsNP_BothAxes.v`'s cost functions: `linear_cost n := n`, `linear_verify_cost n := n`,
  `gaussian_construct_cost n := n`, `gaussian_verify_cost _ _ := 1`, `solve_0deg n := n`,
  `project_diagonal a b := a * b`. -/
def linearCost (n : ℕ) : ℕ := n
def linearVerifyCost (n : ℕ) : ℕ := n
def gaussianConstructCost (n : ℕ) : ℕ := n
def gaussianVerifyCost (_ _ : ℕ) : ℕ := 1
def solve0BA (n : ℕ) : ℕ := n
def projectDiagonal (a b : ℕ) : ℕ := a * b

/-- `PvsNP_BothAxes.v : Axis`, `P_eq_NP` -- a lookup table of `True`/`False`. -/
inductive Axis | Axis0 | Axis45 | Axis90

def PEqNP : Axis → Prop
  | .Axis0 => True
  | .Axis45 => False
  | .Axis90 => True

/-- Every result of `PvsNP_BothAxes.v`. "P = NP" (`P_eq_NP_linear`, `P_equals_NP_0deg`) is
  `n = n`; "P ≠ NP" (`classical_PvsNP_is_45deg`, `gaussian_hardness_implies_P_neq_NP`) is
  `False = False`, the definition of the table entry `P_eq_NP Axis45`; `P_neq_NP_gaussian` is
  `1 < n` with the factorisation `1 · n`; `gaussian_factoring_is_hard` is `true = true`.
  ORACLE: complexity-sat/PvsNP_BothAxes.v : P_eq_NP_linear P_neq_NP_gaussian solve_eq_verify_0deg position_encodes_witness P_equals_NP_0deg projection_is_lossy verify_is_O1 construction_cannot_be_O1 gaussian_factoring_is_hard P_neq_NP_diagonal_separation axis_determines_answer classical_PvsNP_is_45deg hardness_separates_algebras gaussian_hardness_implies_P_neq_NP P_vs_NP_axis_dependent -/
theorem bothAxes_all :
    (∀ n, linearCost n = linearVerifyCost n) ∧
    (∀ n, n > 1 → ∃ a b, a * b = n ∧ gaussianVerifyCost a b < gaussianConstructCost n) ∧
    (∀ n, linearCost (solve0BA n) = linearVerifyCost n) ∧ (∀ n, solve0BA n = n) ∧
    (∃ n a1 b1 a2 b2, a1 ≠ a2 ∧ projectDiagonal a1 b1 = n ∧ projectDiagonal a2 b2 = n) ∧
    (∀ a b, gaussianVerifyCost a b = 1) ∧ projectDiagonal 2 6 = projectDiagonal 3 4 ∧
    (true = true) ∧
    (∃ n, n > 4 ∧ gaussianConstructCost n > gaussianVerifyCost 1 n) ∧
    (∃ n a1 b1 a2 b2 : ℕ, a1 ≠ a2 ∧ a1 * b1 = n ∧ a2 * b2 = n) ∧
    (PEqNP .Axis0 = True ∧ PEqNP .Axis45 = False ∧ PEqNP .Axis90 = True) ∧
    (true ≠ false) := by
  refine ⟨fun _ => rfl, fun n hn => ⟨1, n, Nat.one_mul n, hn⟩, fun _ => rfl, fun _ => rfl,
    ⟨12, 2, 6, 3, 4, by decide, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, ⟨5, by decide, by decide⟩,
    ⟨12, 2, 6, 3, 4, by decide, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide⟩

/-! ### `TriadicComplexity.v` (model: `Complexity.TriadicComplexity`) -/

open TDLean.Complexity.TriadicComplexity

/-- `TriadicComplexity.v : bigO_collapse`, `squared_magnitude`, `factor_cost`, `tc_leq`. -/
def bigOCollapse (tc : TriadicCost) (n : ℕ) : ℕ := tc.tcI n + tc.tcN n + tc.tcF n
def squaredMagnitude (tc : TriadicCost) (n : ℕ) : ℕ := tc.tcI n * tc.tcI n + tc.tcN n * tc.tcN n
def factorCost : TriadicCost := ⟨fun n => Nat.sqrt n, fun n => (Nat.log2 n + 1) / 2, fun _ => 1⟩
def TcLeq (t1 t2 : TriadicCost) (n : ℕ) : Prop :=
  t1.tcI n ≤ t2.tcI n ∧ t1.tcN n ≤ t2.tcN n ∧ t1.tcF n ≤ t2.tcF n

/-- `TriadicComplexity.v : bigO_assumes_unit_cost`, `bigO_assumes_axis_blind`. -/
def BigOUnitCost : Prop := ∀ op ax n, opCost op ax n = 1
def BigOAxisBlind : Prop := ∀ op ax1 ax2 n, opCost op ax1 n = opCost op ax2 n

/-- Every proved result of `TriadicComplexity.v`: the `field3` table and facts about the two
  hand-made triples `(n, 1, 1)`, `(1, n, 1)`. "Gaussian factoring is constant" is the definition
  `tc_F factor_cost := fun _ => 1`; "Big-O is underspecified" says `n + 1 + 1 = 1 + n + 1` while
  `n ≠ 1` at `n = 2`.
  ORACLE: complexity-sat/TriadicComplexity.v : field3_I_identity field3_N_involution field3_F_absorbs bigO_cant_distinguish triadic_does_distinguish triadic_N_distinguishes same_magnitude_different_phase gaussian_factoring_is_constant linear_factoring_grows algo_A_B_incomparable unit_cost_fails axis_blind_fails bigO_is_underspecified -/
theorem triadicComplexity_all :
    (∀ s, field3 .I s = s) ∧ field3 .N .N = .I ∧ (∀ s, field3 .F s = .F) ∧
    (∀ n, bigOCollapse algoA n = bigOCollapse algoB n) ∧
    (∃ n, algoA.tcI n ≠ algoB.tcI n) ∧ (∃ n, algoA.tcN n ≠ algoB.tcN n) ∧
    (∀ n, squaredMagnitude algoA n = squaredMagnitude algoB n) ∧
    (∀ n, factorCost.tcF n = 1) ∧
    (∃ n1 n2, n1 < n2 ∧ factorCost.tcI n1 < factorCost.tcI n2) ∧
    (¬ (∀ n, TcLeq algoA algoB n) ∧ ¬ (∀ n, TcLeq algoB algoA n)) ∧
    ¬ BigOUnitCost ∧ ¬ BigOAxisBlind ∧
    ((∃ t1 t2 : TriadicCost, (∀ n, bigOCollapse t1 n = bigOCollapse t2 n) ∧
      ∃ n, t1.tcI n ≠ t2.tcI n) ∧ ¬ BigOUnitCost ∧ ¬ BigOAxisBlind) := by
  have hc : ∀ n, bigOCollapse algoA n = bigOCollapse algoB n := fun n =>
    show n + 1 + 1 = 1 + n + 1 by omega
  have hu : ¬ BigOUnitCost := fun h => absurd (h .read .N 4) (by decide)
  have hb : ¬ BigOAxisBlind := fun h => absurd (h .read .I .N 4) (by decide)
  refine ⟨fun s => by cases s <;> rfl, rfl, fun s => by cases s <;> rfl, hc,
    ⟨2, by decide⟩, ⟨2, by decide⟩, fun n => show n * n + 1 * 1 = 1 * 1 + n * n from Nat.add_comm _ _,
    fun _ => rfl, ⟨1, 4, by decide, by
      show Nat.sqrt (1 * 1) < Nat.sqrt (2 * 2)
      rw [TDLean.Core.NatLogSqrt.sqrt_eq, TDLean.Core.NatLogSqrt.sqrt_eq]; decide⟩,
    ⟨fun h => absurd (h 2).1 (by decide), fun h => absurd (h 2).2.1 (by decide)⟩, hu, hb,
    ⟨⟨algoA, algoB, hc, 2, by decide⟩, hu, hb⟩⟩

end TDLean.Complexity.CoqCover3
