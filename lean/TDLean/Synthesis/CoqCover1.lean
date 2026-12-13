/-
  TDLean.Synthesis.CoqCover1 -- unnamed results of `06-synthesis/CoreTheory.v` and
  `06-synthesis/SymbolicUniverse.v`, ported or restated from `Synthesis.Cores`.

  Phase-2 accounting (docs/migration/wave_unnamed_foundations.md). Results that are vacuous
  (`P → P`, excluded middle, conclusions restating a hypothesis) are recorded as NOT-PORTED in
  `docs/migration/dispositions/06-synthesis.tsv` and have no declaration here.
  Tier: L1 or below.
-/
import TDLean.Synthesis.Cores
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace TDLean.Synthesis.CoqCover1

open TDLean.Synthesis.Cores

/-! ## `CoreTheory.v`: substrates -/

/-- ORACLE: 06-synthesis/CoreTheory.v : observer_factorizes -- every other element of `S` lies
  strictly above the minimum. -/
theorem observer_factorizes (S : ℕ → Prop) (obs : ℕ) (hobs : S obs) (_hmin : ∀ m, S m → obs ≤ m)
    (n : ℕ) (hn : S n) : (S obs ∧ S n ∧ obs < n) ∨ obs = n := by
  rcases Nat.lt_or_ge obs n with h | h
  · exact Or.inl ⟨hobs, hn, h⟩
  · exact Or.inr (Nat.le_antisymm (_hmin n hn) h)

/-! ## `CoreTheory.v`: the four strata -/

/-- ORACLE: 06-synthesis/CoreTheory.v : Stratum -/
inductive Stratum | WholeS3 | CliffordT | GaugeCirc | DiscPoint
  deriving DecidableEq, Repr

open Stratum

/-- ORACLE: 06-synthesis/CoreTheory.v : depth -/
noncomputable def depth : Stratum → ℝ
  | WholeS3 => 0 | CliffordT => 1 / 2 | GaugeCirc => 1 / 3 | DiscPoint => 1

/-- ORACLE: 06-synthesis/CoreTheory.v : stratum_dim -/
def stratumDim : Stratum → ℕ
  | WholeS3 => 3 | CliffordT => 2 | GaugeCirc => 1 | DiscPoint => 0

/-- ORACLE: 06-synthesis/CoreTheory.v : hopf_descent -/
def hopfDescent : Stratum → Stratum
  | WholeS3 => CliffordT | CliffordT => GaugeCirc | GaugeCirc => DiscPoint
  | DiscPoint => DiscPoint

/-- ORACLE: 06-synthesis/CoreTheory.v : geo_tower -/
def geoTower : ℕ → Stratum
  | 0 => WholeS3
  | n + 1 => hopfDescent (geoTower n)

/-- ORACLE: 06-synthesis/CoreTheory.v : depth_complement -/
def depthComplement : Stratum → Stratum
  | WholeS3 => DiscPoint | CliffordT => CliffordT | GaugeCirc => GaugeCirc
  | DiscPoint => WholeS3

/-- ORACLE: 06-synthesis/CoreTheory.v : geo_tower_stabilizes -/
theorem geoTower_stabilizes (n : ℕ) (h : 3 ≤ n) : geoTower n = DiscPoint := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · obtain rfl : k = 2 := by omega
      rfl
    · simp only [geoTower, ih hk]; rfl

/-- ORACLE: 06-synthesis/CoreTheory.v : geo_tower_values dim_strictly_decreasing dimension_tower inverse_reconstruction complement_is_involution -/
theorem strata_table :
    (geoTower 0 = WholeS3 ∧ geoTower 1 = CliffordT ∧ geoTower 2 = GaugeCirc ∧
      geoTower 3 = DiscPoint) ∧
    (∀ n, n < 3 → stratumDim (geoTower (n + 1)) < stratumDim (geoTower n)) ∧
    (stratumDim (geoTower 0) = 3 ∧ stratumDim (geoTower 1) = 2 ∧ stratumDim (geoTower 2) = 1 ∧
      ∀ n, 3 ≤ n → stratumDim (geoTower n) = 0) ∧
    (hopfDescent DiscPoint = DiscPoint ∧ hopfDescent GaugeCirc = DiscPoint ∧
      hopfDescent CliffordT = GaugeCirc ∧ hopfDescent WholeS3 = CliffordT ∧
      ∀ s, hopfDescent s ≠ WholeS3) ∧
    (∀ s, depthComplement (depthComplement s) = s) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl, fun n h => by rw [geoTower_stabilizes n h]; rfl⟩,
    ⟨rfl, rfl, rfl, rfl, fun s => by cases s <;> decide⟩, fun s => by cases s <;> rfl⟩
  intro n h
  rcases n with _ | _ | _ | n
  · decide
  · decide
  · decide
  · omega

/-- ORACLE: 06-synthesis/CoreTheory.v : forward_collapse -/
theorem forward_collapse (s : Stratum) : ∃ n, Nat.iterate hopfDescent n s = DiscPoint := by
  cases s
  exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]

/-- ORACLE: 06-synthesis/CoreTheory.v : gaugecirc_complement_gap -- the "complement" is not
  `d ↦ 1 - d`: no stratum has depth `2/3`. -/
theorem gaugecirc_complement_gap (s : Stratum) : depth s ≠ 1 - depth GaugeCirc := by
  cases s <;> simp only [depth] <;> norm_num

/-- ORACLE: 06-synthesis/CoreTheory.v : no_stratum_in_open_zone no_stratum_in_cause -/
theorem no_stratum_in_open_zone (s : Stratum) : ¬ (0 < depth s ∧ depth s < 1 / 3) := by
  cases s <;> simp only [depth] <;> norm_num

/-- ORACLE: 06-synthesis/CoreTheory.v : observer_is_unique_minimum -/
theorem observer_is_unique_minimum :
    ∃! s : Stratum, 0 < depth s ∧ ∀ t, 0 < depth t → depth s ≤ depth t := by
  refine ⟨GaugeCirc, ⟨by simp only [depth]; norm_num, fun t ht => ?_⟩, ?_⟩
  · cases t <;> simp only [depth] at ht ⊢ <;> first | linarith | (exfalso; linarith)
  · rintro s ⟨hs, hmin⟩
    have := hmin GaugeCirc (by simp only [depth]; norm_num)
    cases s <;> simp only [depth] at hs this ⊢ <;> first | rfl | (exfalso; linarith)

/-! ## `CoreTheory.v`: `F_gap = 1/(n+1)` (`Cores.fGap`) -/

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap_always_positive -/
theorem F_gap_always_positive (n : ℕ) : 0 < fGap n := fGap_pos n

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap_matches_strata -/
theorem F_gap_matches_strata : fGap 1 = depth CliffordT ∧ fGap 2 = depth GaugeCirc := by
  simp only [fGap, depth]; norm_num

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap_enters_empty_zone -/
theorem F_gap_enters_empty_zone (n : ℕ) (h : 3 ≤ n) : 0 < fGap n ∧ fGap n < 1 / 3 :=
  ⟨fGap_pos n, (fGap_lt_third_iff n).2 h⟩

/-- ORACLE: 06-synthesis/CoreTheory.v : F_gap_geometrically_unrealizable -/
theorem F_gap_geometrically_unrealizable (n : ℕ) (h : 3 ≤ n) (s : Stratum) : depth s ≠ fGap n :=
  fun he => no_stratum_in_open_zone s (he ▸ F_gap_enters_empty_zone n h)

/-- ORACLE: 06-synthesis/CoreTheory.v : triple_completeness -/
theorem triple_completeness :
    (∀ s, ¬ (0 < depth s ∧ depth s < 1 / 3)) ∧
    (∃! s : Stratum, 0 < depth s ∧ ∀ t, 0 < depth t → depth s ≤ depth t) ∧
    (∀ n, fGap n > 0) ∧ (∀ ε > 0, ∃ N, fGap N < ε) ∧
    (∀ n, 3 ≤ n → ∀ s, depth s ≠ fGap n) ∧
    (fGap 1 = depth CliffordT ∧ fGap 2 = depth GaugeCirc) := by
  refine ⟨no_stratum_in_open_zone, observer_is_unique_minimum, fGap_pos, fun ε hε => ?_,
    F_gap_geometrically_unrealizable, F_gap_matches_strata⟩
  obtain ⟨N, hN⟩ := (fGap_tendsto.eventually (gt_mem_nhds hε)).exists
  exact ⟨N, hN⟩

/-! ## `CoreTheory.v`: the `L` substrate `{x | x < n + 1}` -/

/-- ORACLE: 06-synthesis/CoreTheory.v : L_triple_is_well_located -/
theorem L_triple_is_well_located (n : ℕ) :
    (∃ x, x < n + 1) ∧ (∃ x, ¬ x < n + 1) ∧ (∃ x, x < n + 1 ∧ ∀ m, m < n + 1 → x ≤ m) :=
  ⟨⟨0, by omega⟩, ⟨n + 1, by omega⟩, ⟨0, by omega, fun m _ => Nat.zero_le m⟩⟩

/-- ORACLE: 06-synthesis/CoreTheory.v : L_cause_is_unconstructed L_boundary_in_cause L_completeness four_gaps_are_one -/
theorem L_substrate_facts (n x : ℕ) :
    (¬ x < n + 1 ↔ n + 1 ≤ x) ∧ ¬ (n + 1 < n + 1) ∧ (x < n + 1 ∨ ¬ x < n + 1) ∧
    (¬ x < n + 1 → x < n + 1 + 1 ∨ ¬ x < n + 1 + 1) :=
  ⟨Nat.not_lt, Nat.lt_irrefl _, Nat.lt_or_ge x (n + 1) |>.imp_right Nat.not_lt.2,
    fun _ => Nat.lt_or_ge x (n + 1 + 1) |>.imp_right Nat.not_lt.2⟩

/-! ## `SymbolicUniverse.v` (`Cores.Sym3`, `fieldOp` = `triadic_op`, `tintAdd`) -/

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : sym3_eq_dec -/
def sym3_eq_dec : (a b : Sym3) → Decidable (a = b) := inferInstance

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : exactly_three three_distinct op_table_complete A1_identity A2_inverse A3_infinity I_idempotent F_idempotent N_self_inverse each_sym_satisfies_axiom AND_identity NOT_involution NOT_table ops_generated_by_triadic -/
theorem symbolicUniverse_table :
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧ (Sym3.I ≠ .N ∧ Sym3.N ≠ .F ∧ Sym3.I ≠ .F) ∧
    (∀ a b, fieldOp a b = .I ∨ fieldOp a b = .N ∨ fieldOp a b = .F) ∧
    (∀ s, fieldOp .I s = s ∧ fieldOp s .I = s) ∧ fieldOp .N .N = .I ∧
    (∀ s, fieldOp .F s = .F ∧ fieldOp s .F = .F) ∧ fieldOp .I .I = .I ∧ fieldOp .F .F = .F ∧
    (∀ s, sNOT (sNOT s) = s) ∧ (sNOT .I = .N ∧ sNOT .N = .I ∧ sNOT .F = .F) ∧
    (∀ s, sNOT s = fieldOp .N s) := by
  refine ⟨fun s => ?_, by decide, fun a b => ?_, fun s => ?_, rfl, fun s => ?_, rfl, rfl,
    fun s => ?_, by decide, fun _ => rfl⟩ <;>
    first | (cases s <;> decide) | (cases a <;> cases b <;> decide)

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : i_n_annihilate i_plus_i n_plus_n -/
theorem tint_rays (m n : ℕ) :
    tintAdd (.pos n) (.neg n) = .omega ∧ tintAdd (.pos m) (.pos n) = .pos (m + n) ∧
    tintAdd (.neg m) (.neg n) = .neg (m + n) := by
  refine ⟨?_, rfl, rfl⟩
  simp [tintAdd]

/-- ORACLE: 06-synthesis/SymbolicUniverse.v : unary_ext -/
theorem unary_ext (f g : Sym3 → Sym3) (hI : f .I = g .I) (hN : f .N = g .N) (hF : f .F = g .F)
    (s : Sym3) : f s = g s := by
  cases s <;> assumption

end TDLean.Synthesis.CoqCover1
