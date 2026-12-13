/-
  TDLean.Synthesis.CoqCover4 -- unnamed Coq results of `06-synthesis/` (phase 2, fork F5):
  `InterpretationTheorem.v`, `GapsClosing.v`, `MathAsEffect.v`.

  Small definitions are ported verbatim; every result is proved here (or restated from
  `Synthesis.Cores`). Tier L1 or below. Dispositions: `docs/migration/dispositions/06-synthesis.tsv`.
-/
import TDLean.Synthesis.Cores

namespace TDLean.Synthesis.CoqCover4

/-! ## `InterpretationTheorem.v` -/

namespace Interpretation

open TDLean.Synthesis.Cores (Sym3 fieldOp)

/-- The abstract table `op` of the file is `Cores.fieldOp` (same clauses, constructors renamed).
  ORACLE: 06-synthesis/InterpretationTheorem.v : abs_identity abs_inverse abs_absorb abs_idempotent_I abs_idempotent_F abstract_self_inverse -/
theorem abs_table :
    (∀ s, fieldOp .I s = s ∧ fieldOp s .I = s) ∧ fieldOp .N .N = .I ∧
    (∀ s, fieldOp .F s = .F ∧ fieldOp s .F = .F) ∧ fieldOp .I .I = .I ∧ fieldOp .F .F = .F := by
  refine ⟨fun s => ?_, rfl, fun s => ?_, rfl, rfl⟩ <;> cases s <;> exact ⟨rfl, rfl⟩

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : bool_op, verbatim (it is XNOR). -/
def boolOp : Bool → Bool → Bool
  | true, x => x
  | x, true => x
  | false, false => true

/-- `bool_op` is `XNOR`, i.e. `!(a ^^ b)`. Note the Boolean "interpretation" has no image for
  `F` distinct from `I`, `N`: it is not an `Interp`.
  ORACLE: 06-synthesis/InterpretationTheorem.v : bool_interp_correct bool_double_neg boolean_self_inverse -/
theorem boolOp_table :
    (boolOp true true = true ∧ boolOp false false = true ∧ boolOp true false = false ∧
      boolOp false true = false) ∧ (∀ a b, boolOp a b = !(a ^^ b)) := by
  refine ⟨by decide, ?_⟩
  intro a b; cases a <;> cases b <;> rfl

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : int_interp_correct pythagorean_in_int_interp integer_self_inverse -/
theorem int_table :
    ((1 : ℤ) * 1 = 1 ∧ (-1 : ℤ) * (-1) = 1 ∧ (1 : ℤ) * (-1) = -1 ∧ (0 : ℤ) * 1 = 0 ∧
      (0 : ℤ) * (-1) = 0) ∧ (3 : ℤ) * 3 + 4 * 4 = 5 * 5 := by
  decide

/-- `Set_ := nat -> bool` with pointwise Boolean operations.
  ORACLE: 06-synthesis/InterpretationTheorem.v : set_double_complement set_self_inverse empty_union_identity full_inter_identity -/
theorem bool_set_laws (A : ℕ → Bool) (x : ℕ) :
    (!(!(A x))) = A x ∧ (false || A x) = A x ∧ (true && A x) = A x := by
  cases A x <;> decide

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : GeoObj -/
inductive GeoObj | Pt | Ln | Inf
  deriving DecidableEq

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : geo_op, verbatim (the same table again). -/
def geoOp : GeoObj → GeoObj → GeoObj
  | .Pt, x => x
  | x, .Pt => x
  | .Ln, .Ln => .Pt
  | .Inf, _ => .Inf
  | _, .Inf => .Inf

/-- Nothing geometric is involved ("Desargues" is three table entries).
  ORACLE: 06-synthesis/InterpretationTheorem.v : geo_two_lines_meet geo_infinity_absorbs desargues_in_geo_interp geometric_self_inverse -/
theorem geo_table :
    geoOp .Ln .Ln = .Pt ∧ (∀ g, geoOp .Inf g = .Inf) ∧ geoOp .Pt .Pt = .Pt ∧
      geoOp .Ln .Pt = .Ln := by
  refine ⟨rfl, fun g => ?_, rfl, rfl⟩; cases g <;> rfl

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : Prop3 -/
inductive Prop3 | Provable | Unprovable | Undecidable
  deriving DecidableEq

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : prop_op, verbatim. -/
def propOp : Prop3 → Prop3 → Prop3
  | .Provable, x => x
  | x, .Provable => x
  | .Unprovable, .Unprovable => .Provable
  | .Undecidable, _ => .Undecidable
  | _, .Undecidable => .Undecidable

/-- Two table entries; no logic (and no Gödel) is involved.
  ORACLE: 06-synthesis/InterpretationTheorem.v : double_negation goedel_absorbs classical_double_neg -/
theorem prop_table :
    propOp .Unprovable .Unprovable = .Provable ∧ ∀ p, propOp .Undecidable p = .Undecidable := by
  refine ⟨rfl, fun p => ?_⟩; cases p <;> rfl

/-- ORACLE: 06-synthesis/InterpretationTheorem.v : one_theorem_all_interpretations pythagorean_is_structural -/
theorem one_theorem_all :
    fieldOp .N .N = .I ∧ boolOp false false = true ∧ (-1 : ℤ) * (-1) = 1 ∧
      geoOp .Ln .Ln = .Pt ∧ propOp .Unprovable .Unprovable = .Provable ∧
      (3 : ℕ) * 3 + 4 * 4 = 5 * 5 := by
  refine ⟨rfl, rfl, by decide, rfl, rfl, rfl⟩

end Interpretation

/-! ## `GapsClosing.v` -/

namespace GapsClosing

/-- ORACLE: 06-synthesis/GapsClosing.v : well_located, verbatim. -/
def WellLocated (S : ℕ → Prop) : Prop :=
  (∃ n, S n) ∧ (∃ n, ¬ S n) ∧ ∃ n, S n ∧ ∀ m, S m → n ≤ m

/-- ORACLE: 06-synthesis/GapsClosing.v : observer_factorizes_effect -/
theorem observer_factorizes_effect (S : ℕ → Prop) (obs : ℕ) (hobs : S obs)
    (hmin : ∀ m, S m → obs ≤ m) (n : ℕ) (hn : S n) :
    (S obs ∧ S n ∧ obs < n) ∨ obs = n := by
  rcases Nat.lt_or_ge obs n with h | h
  · exact Or.inl ⟨hobs, hn, h⟩
  · exact Or.inr (Nat.le_antisymm (hmin n hn) h)

/-- "Tower deeper" is `>` on `ℕ`; asymmetry and the absence of a two-sided limit.
  ORACLE: 06-synthesis/GapsClosing.v : tower_is_strict_order tower_limit_unreachable -/
theorem tower_order :
    (∀ n m : ℕ, n > m → ¬ m > n) ∧ ¬ ∃ lim : ℕ, ∀ n, n ≥ 1 → lim > n ∧ n > lim :=
  ⟨fun _ _ h h' => Nat.lt_asymm h h', fun ⟨lim, h⟩ => by
    have := h 1 le_rfl; omega⟩

/-- `{x | x < n + 1}` is well located (both `tower_substrate n` and `L_sub (n+1)` are this set).
  ORACLE: 06-synthesis/GapsClosing.v : tower_substrate_well_located triple_is_L_from_inside -/
theorem lt_succ_wellLocated (n : ℕ) : WellLocated (· < n + 1) :=
  ⟨⟨0, by omega⟩, ⟨n + 1, by omega⟩, ⟨0, by omega, fun m _ => Nat.zero_le m⟩⟩

/-- ORACLE: 06-synthesis/GapsClosing.v : L_cause_is_unconstructed L_level_in_own_cause -/
theorem L_cause (n x : ℕ) : (¬ x < n ↔ x ≥ n) ∧ ¬ n < n :=
  ⟨Nat.not_lt, Nat.lt_irrefl n⟩

/-- The two conjunction theorems, with `L_sub n = (· < n)`; the clauses are excluded middle,
  `¬ x < n ↔ n ≤ x` and definitional unfolding.
  ORACLE: 06-synthesis/GapsClosing.v : all_four_gaps_close_coherently four_gaps_are_one -/
theorem four_gaps (n x : ℕ) :
    (WellLocated (· < n + 1) ∧ (∃ y, ¬ y < n + 1) ∧
      (∀ y, ¬ y < n + 1 → ¬ y < n + 1) ∧ (∀ y, y < n + 1 ∨ ¬ y < n + 1) ∧
      (∀ y, ¬ y < n + 1 → y < n + 2 ∨ ¬ y < n + 2)) ∧
    ((x < n ∨ ¬ x < n) ∧ (¬ x < n ↔ x ≥ n) ∧ (¬ x < n → x < n + 1 ∨ ¬ x < n + 1)) :=
  ⟨⟨lt_succ_wellLocated n, ⟨n + 1, by omega⟩, fun _ h => h, fun y => Nat.lt_or_ge y _ |>.imp id
      Nat.not_lt.2, fun y _ => (Nat.lt_or_ge y _).imp id Nat.not_lt.2⟩,
    ⟨(Nat.lt_or_ge x n).imp id Nat.not_lt.2, Nat.not_lt, fun _ => (Nat.lt_or_ge x _).imp id
      Nat.not_lt.2⟩⟩

end GapsClosing

/-! ## `MathAsEffect.v` -/

namespace MathAsEffect

open TDLean.Synthesis.Cores (fGap fGap_pos fGap_tendsto)

/-- ORACLE: 06-synthesis/MathAsEffect.v : Stratum -/
inductive Stratum | WholeS3 | CliffordT | GaugeCirc | DiscPoint
  deriving DecidableEq

/-- ORACLE: 06-synthesis/MathAsEffect.v : stratum_depth, verbatim. -/
noncomputable def depth : Stratum → ℝ
  | .WholeS3 => 0
  | .CliffordT => 1 / 2
  | .GaugeCirc => 1 / 3
  | .DiscPoint => 1

/-- ORACLE: 06-synthesis/MathAsEffect.v : is_cause -/
def IsCause (r : ℝ) : Prop := 0 < r ∧ r < 1 / 3

/-- ORACLE: 06-synthesis/MathAsEffect.v : frac_bound -/
theorem frac_bound (n : ℕ) (hn : 3 ≤ n) : fGap n ≤ 1 / 4 := by
  unfold fGap
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The four depths are `0, 1/2, 1/3, 1`: none lies in `(0, 1/3)`, the least positive one is
  `1/3` (at `GaugeCirc`, uniquely), and `(0, 1/3)` is nonempty with points below every `ε > 0`.
  ORACLE: 06-synthesis/MathAsEffect.v : cause_has_no_strata cause_zone_nonempty cause_upper_boundary cause_unreachable_from_strata cause_generates_observer observer_sees_both_sides -/
theorem strata_table :
    (∀ s, ¬ IsCause (depth s)) ∧ (∃ r, IsCause r) ∧ (∀ r, IsCause r → r < 1 / 3) ∧
    (∀ s, depth s = 0 ∨ depth s ≥ 1 / 3) ∧
    (∀ s, 0 < depth s → depth .GaugeCirc ≤ depth s) ∧
    ((∀ s, depth s < depth .GaugeCirc → depth s = 0) ∧ depth .GaugeCirc = 1 / 3 ∧
      ∃ s, depth s > depth .GaugeCirc) := by
  refine ⟨fun s => ?_, ⟨1 / 4, by unfold IsCause; norm_num⟩, fun r h => h.2, fun s => ?_,
    fun s hs => ?_, ⟨fun s hs => ?_, rfl, ⟨.CliffordT, by simp only [depth]; norm_num⟩⟩⟩ <;>
    (try cases s) <;> simp only [depth, IsCause] at * <;> norm_num at *

/-- ORACLE: 06-synthesis/MathAsEffect.v : observer_unique_by_cause -/
theorem observer_unique_by_cause :
    ∃! s : Stratum, 0 < depth s ∧ ∀ t, 0 < depth t → depth s ≤ depth t := by
  refine ⟨.GaugeCirc, ⟨by simp only [depth]; norm_num, fun t ht => ?_⟩, fun s ⟨hs, hmin⟩ => ?_⟩
  · cases t <;> simp only [depth] at * <;> norm_num at *
  · have := hmin .GaugeCirc (by simp only [depth]; norm_num)
    cases s <;> simp only [depth] at * <;> norm_num at *

/-- `F_gap 1 = 1/2`, `F_gap 2 = 1/3`, and `0` is never a value of `F_gap`.
  ORACLE: 06-synthesis/MathAsEffect.v : observer_generates_effect -/
theorem observer_generates_effect :
    fGap 1 = depth .CliffordT ∧ fGap 2 = depth .GaugeCirc ∧
    depth .CliffordT ≥ depth .GaugeCirc ∧ depth .GaugeCirc ≥ depth .GaugeCirc ∧
    ∀ s, depth s < depth .GaugeCirc → depth s = 0 → ¬ ∃ n, fGap n = depth s := by
  refine ⟨by simp only [fGap, depth]; norm_num, by simp only [fGap, depth]; norm_num,
    by simp only [depth]; norm_num, le_rfl, fun s _ hz ⟨n, hn⟩ => ?_⟩
  have := fGap_pos n; rw [hn, hz] at this; exact lt_irrefl _ this

/-- ORACLE: 06-synthesis/MathAsEffect.v : cause_not_in_effect -/
theorem cause_not_in_effect :
    (∀ n, fGap n ≠ 0) ∧ (∀ ε > 0, ∃ r, IsCause r ∧ r < ε) ∧ depth .WholeS3 = 0 := by
  refine ⟨fun n => (fGap_pos n).ne', fun ε hε => ?_, rfl⟩
  refine ⟨min (ε / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num), ?_⟩, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · exact (min_le_left _ _).trans_lt (by linarith)

/-- `F_gap n → 0` and stays positive (Coq: `∀ ε > 0, ∃ N, F_gap N < ε`).
  ORACLE: 06-synthesis/MathAsEffect.v : math_as_effect effect_cannot_see_cause -/
theorem math_as_effect :
    (∀ ε > 0, ∃ N, fGap N < ε) ∧ (∀ n, fGap n > 0) ∧ (¬ ∃ n, fGap n = 0) ∧
      ¬ IsCause (depth .GaugeCirc) := by
  refine ⟨fun ε hε => ?_, fGap_pos, fun ⟨n, hn⟩ => (fGap_pos n).ne' hn, ?_⟩
  · obtain ⟨N, hN⟩ := (fGap_tendsto.eventually (gt_mem_nhds hε)).exists
    exact ⟨N, hN⟩
  · simp only [IsCause, depth]; norm_num

/-- For `n ≥ 3`, `F_gap n ∈ (0, 1/3)` and is no stratum depth.
  ORACLE: 06-synthesis/MathAsEffect.v : incompleteness_is_signature_of_triple -/
theorem incompleteness_is_signature_of_triple (n : ℕ) (hn : 3 ≤ n) :
    IsCause (fGap n) ∧ ∀ s, fGap n ≠ depth s := by
  have h1 := frac_bound n hn
  have h0 := fGap_pos n
  refine ⟨⟨h0, by linarith⟩, fun s => ?_⟩
  cases s <;> simp only [depth] <;> intro h <;> rw [h] at h1 h0 <;>
    first | (norm_num at h1; done) | (norm_num at h0; done)

end MathAsEffect

end TDLean.Synthesis.CoqCover4
