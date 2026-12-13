/-
  TDLean.Complexity.CoqCover4 -- the unnamed results of `geometric_complexity.v` (phase 2 of the
  Coq migration), from `Complexity.Liftoff`.

  Real-analysis lemmas about `base_factor α = (7/8)^α · 2(1 − e^{−3α/8})`, the IVT in the form the
  file uses, and its "stratification" of assignments (`T1`: not satisfying, `T2`: satisfying with a
  satisfying neighbour, `T3`: isolated solution) over arbitrary `Formula`, `Assignment`,
  `satisfies`, `neighbor`. `S3_empty_in_limit` and `ESC_first_moment` are literally `rⁿ → 0` for
  `0 < r < 1`: there is no random-SAT model connecting `base_factor` to the number of solutions,
  so nothing here is about the complexity of 3-SAT. `ESC_blocks_iota` is `¬A → ¬A`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Complexity.Liftoff

namespace TDLean.Complexity.CoqCover4

open Real TDLean.Complexity.Liftoff

/-- ORACLE: complexity-sat/geometric_complexity.v : exp_continuity -/
theorem exp_continuity : Continuous Real.exp := Real.continuous_exp

/-- `Rpower b x = exp (x ln b)` is `b ^ x` for `b > 0`.
  ORACLE: complexity-sat/geometric_complexity.v : Rpower_continuity -/
theorem Rpower_continuity (b : ℝ) (hb : 0 < b) : Continuous fun x : ℝ => b ^ x :=
  continuous_const.rpow continuous_id (fun _ => Or.inl hb.ne')

/-- ORACLE: complexity-sat/geometric_complexity.v : seven_eighths_pos Rpower_seven_eighths_pos -/
theorem seven_eighths_pos : (0 : ℝ) < 7 / 8 ∧ ∀ α : ℝ, 0 < (7 / 8 : ℝ) ^ α :=
  ⟨by norm_num, fun α => Real.rpow_pos_of_pos (by norm_num) α⟩

/-- ORACLE: complexity-sat/geometric_complexity.v : one_minus_exp_neg_pos -/
theorem one_minus_exp_neg_pos (α : ℝ) (hα : 0 < α) : 0 < 1 - Real.exp (-(3 * α / 8)) := by
  have : Real.exp (-(3 * α / 8)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- ORACLE: complexity-sat/geometric_complexity.v : base_factor_pos -/
theorem base_factor_pos (α : ℝ) (hα : 0 < α) : 0 < baseFactor α :=
  mul_pos (seven_eighths_pos.2 α) (mul_pos two_pos (one_minus_exp_neg_pos α hα))

/-- ORACLE: complexity-sat/geometric_complexity.v : base_factor_lt_2 -/
theorem base_factor_lt_2 (α : ℝ) (hα : 0 < α) : baseFactor α < 2 := by
  have h1 : (7 / 8 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have h0 := seven_eighths_pos.2 α
  have he : 0 < Real.exp (-(3 * α / 8)) := Real.exp_pos _
  have h2 : 2 * (1 - Real.exp (-(3 * α / 8))) < 2 := by linarith
  have h3 := one_minus_exp_neg_pos α hα
  unfold baseFactor
  calc (7 / 8 : ℝ) ^ α * (2 * (1 - Real.exp (-(3 * α / 8)))) < 1 * 2 :=
        mul_lt_mul h1 h2.le (by linarith) zero_le_one
    _ = 2 := by norm_num

/-- ORACLE: complexity-sat/geometric_complexity.v : IVT_crossing -/
theorem IVT_crossing (f : ℝ → ℝ) (a b y : ℝ) (hab : a < b) (ha : f a < y) (hb : y < f b)
    (hc : ∀ x, a ≤ x ∧ x ≤ b → ContinuousAt f x) : ∃ c, (a < c ∧ c < b) ∧ f c = y := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx => (hc x hx).continuousWithinAt
  obtain ⟨c, hc', hfc⟩ := intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
  exact ⟨c, hc', hfc⟩

/-- ORACLE: complexity-sat/geometric_complexity.v : IVT_crossing_decr -/
theorem IVT_crossing_decr (f : ℝ → ℝ) (a b y : ℝ) (hab : a < b) (ha : y < f a) (hb : f b < y)
    (hc : ∀ x, a ≤ x ∧ x ≤ b → ContinuousAt f x) : ∃ c, (a < c ∧ c < b) ∧ f c = y := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx => (hc x hx).continuousWithinAt
  obtain ⟨c, hc', hfc⟩ := intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  exact ⟨c, hc', hfc⟩

/-- From `Liftoff.base_factor_large_lt_half` (`α = 25`) and `Liftoff.baseFactor_two_gt` (`α = 2`).
  ORACLE: complexity-sat/geometric_complexity.v : base_factor_below_half base_factor_above_half -/
theorem base_factor_half :
    (∃ α : ℝ, 0 < α ∧ baseFactor α < 1 / 2) ∧ (∃ α : ℝ, 0 < α ∧ baseFactor α > 1 / 2) :=
  ⟨⟨25, by norm_num, baseFactor_25_lt⟩, ⟨2, by norm_num, baseFactor_two_gt⟩⟩

/-- `geometric_complexity.v : geom r n := Rpower r (INR n)`. -/
noncomputable def geom (r : ℝ) (n : ℕ) : ℝ := r ^ (n : ℝ)

/-- ORACLE: complexity-sat/geometric_complexity.v : geom_pos -/
theorem geom_pos (r : ℝ) (n : ℕ) (hr : 0 < r) : 0 < geom r n := Real.rpow_pos_of_pos hr _

/-- "First moment" and "S3 is empty in the limit": both are `rⁿ → 0` for `r = base_factor α`
  in `(0, 1)` (from `Liftoff.geom_decay`). No probability, no formula, no `S3` occurs.
  ORACLE: complexity-sat/geometric_complexity.v : ESC_first_moment S3_empty_in_limit -/
theorem ESC_first_moment (α : ℝ) (h0 : 0 < baseFactor α) (h1 : baseFactor α < 1) (ε : ℝ)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, geom (baseFactor α) n < ε := by
  obtain ⟨N, hN⟩ := geom_decay _ ⟨h0, h1⟩ ε hε
  exact ⟨N, fun n hn => by rw [geom, Real.rpow_natCast]; exact hN n hn⟩

/-! ### The stratification (module `Stratification` of the Rocq file) -/

section Stratification

variable {Formula Assignment : Type} (satisfies : Assignment → Formula → Prop)
  (neighbor : Assignment → Assignment → Prop)

inductive Stratum | T1 | T2 | T3
  deriving DecidableEq

open Classical in
/-- `geometric_complexity.v : stratum` (decided classically, as the file does with
  `excluded_middle_informative`). -/
noncomputable def stratum (w : Assignment) (φ : Formula) : Stratum :=
  if satisfies w φ then (if ∃ v, neighbor w v ∧ satisfies v φ then .T2 else .T3) else .T1

/-- `geometric_complexity.v : S3_nonempty` (`= iota_23_defined`). -/
def S3Nonempty (φ : Formula) : Prop := ∃ w, stratum satisfies neighbor w φ = .T3

/-- The stratification lemmas (the hypothesis `neighbor_sym` is never used).
  ORACLE: complexity-sat/geometric_complexity.v : T1_iff T2_iff T3_iff stratification_complete stratification_exclusive ESC_blocks_iota -/
theorem stratification (w : Assignment) (φ : Formula) :
    (stratum satisfies neighbor w φ = .T1 ↔ ¬ satisfies w φ) ∧
    (stratum satisfies neighbor w φ = .T2 ↔
      satisfies w φ ∧ ∃ v, neighbor w v ∧ satisfies v φ) ∧
    (stratum satisfies neighbor w φ = .T3 ↔
      satisfies w φ ∧ ¬ ∃ v, neighbor w v ∧ satisfies v φ) ∧
    (stratum satisfies neighbor w φ = .T1 ∨ stratum satisfies neighbor w φ = .T2 ∨
      stratum satisfies neighbor w φ = .T3) ∧
    (∀ s1 s2, stratum satisfies neighbor w φ = s1 → stratum satisfies neighbor w φ = s2 → s1 = s2) ∧
    (¬ S3Nonempty satisfies neighbor φ → stratum satisfies neighbor w φ = .T2 →
      ¬ S3Nonempty satisfies neighbor φ) := by
  refine ⟨?_, ?_, ?_, ?_, fun s1 s2 h1 h2 => h1.symm.trans h2, fun h _ => h⟩
  · unfold stratum
    by_cases hs : satisfies w φ <;> by_cases hn : ∃ v, neighbor w v ∧ satisfies v φ <;>
      simp [hs, hn]
  · unfold stratum
    by_cases hs : satisfies w φ <;> by_cases hn : ∃ v, neighbor w v ∧ satisfies v φ <;>
      simp [hs, hn]
  · unfold stratum
    by_cases hs : satisfies w φ <;> by_cases hn : ∃ v, neighbor w v ∧ satisfies v φ <;>
      simp [hs, hn]
  · cases stratum satisfies neighbor w φ <;> simp

end Stratification

end TDLean.Complexity.CoqCover4
