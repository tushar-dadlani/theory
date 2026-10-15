/-
  TDLean.Spectral.CountTwoCollapse

  ORACLE: spectral-theory/CountTwoCollapse.v

  WHAT IS PROVED. Elementary facts bundled as a "count-2" picture (`count_two_picture`):
  * `card_two`: for `x ≠ y`, the set `{x, y}` has two elements (Rocq: `Ensembles.cardinal`;
    here `Set.ncard` and `Set.encard`);
  * `mean x y = (x + y)/2` is symmetric and lies between `x` and `y`;
  * `2ⁿ → +∞`; `(−2)^{2k} → +∞`, `(−2)^{2k+1} → −∞`, `|(−2)ⁿ| = 2ⁿ`;
  * `c/2ⁿ → 0`, in particular `(x ± y)/2ⁿ → 0`.
  All 21 Rocq results and the definitions `pairR`, `mean` are ported.

  TRANSCRIPTION. `cv_infty u` is `Tendsto u atTop atTop` and `Un_cv u l` is
  `Tendsto u atTop (𝓝 l)` (`CoqReals.cv_infty_iff`, `CoqReals.Un_cv_iff`); Rocq's
  `Ensemble R` / `Add` / `Empty_set` are `Set ℝ` / `insert` / `∅`, so `pairR x y = {y, x}`.
  The Rocq form of `count_two_picture` (with `CoqReals.cv_infty`, `Un_cv`) is
  `count_two_picture_coq`.

  MATHLIB IDENTIFICATION. `mean x y = midpoint ℝ x y` (`mean_eq_midpoint`); `card_two` is
  `Set.ncard_pair` / `Set.encard_pair`; `pow2_cv_infty` is `tendsto_pow_atTop_atTop_of_one_lt`.

  BEYOND ROCQ. The oscillation statement the stages describe: `(−2)ⁿ` tends neither to `+∞`
  nor to `−∞` (`neg2_pow_not_tendsto_atTop`, `neg2_pow_not_tendsto_atBot`).

  FINDINGS. All true, none vacuous. The names over-claim: "ZFC cardinality" is the
  two-element count of `{x, y}`, and "collapse" is `c/2ⁿ → 0` for a constant `c`; neither
  `card_two`, `mean`, nor the limits interact (`count_two_picture` is a conjunction of
  independent facts). Nothing from `LogGeomSeries` or `BaselZeta` is used, in Rocq or here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LogGeomSeries
import TDLean.Spectral.BaselZeta
import TDLean.Spectral.CoqReals
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

namespace TDLean.Spectral.CountTwoCollapse

open Filter Topology

/-! ## Stage 0: two elements -/

/-- ORACLE (definition): spectral-theory/CountTwoCollapse.v : pairR.
`Add (Add ∅ x) y`, i.e. `{y, x}`. -/
def pairR (x y : ℝ) : Set ℝ := insert y (insert x ∅)

theorem pairR_eq (x y : ℝ) : pairR x y = {x, y} := by
  ext z; simp [pairR, or_comm]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : card_two.
For `x ≠ y`, `{x, y}` has exactly two elements. -/
theorem card_two (x y : ℝ) (h : x ≠ y) : (pairR x y).ncard = 2 := by
  rw [pairR_eq]; exact Set.ncard_pair h

/-- `card_two` with `Set.encard` (no finiteness side condition). -/
theorem card_two_encard (x y : ℝ) (h : x ≠ y) : (pairR x y).encard = 2 := by
  rw [pairR_eq]; exact Set.encard_pair h

/-! ## Stage 1: the mean -/

/-- ORACLE (definition): spectral-theory/CountTwoCollapse.v : mean. -/
noncomputable def mean (x y : ℝ) : ℝ := (x + y) / 2

/-- `mean` is mathlib's `midpoint`. -/
theorem mean_eq_midpoint (x y : ℝ) : mean x y = midpoint ℝ x y := by
  rw [mean, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring

/-- ORACLE: spectral-theory/CountTwoCollapse.v : mean_sym. -/
theorem mean_sym (x y : ℝ) : mean x y = mean y x := by unfold mean; ring

/-- ORACLE: spectral-theory/CountTwoCollapse.v : mean_between. -/
theorem mean_between (x y : ℝ) (h : x ≤ y) : x ≤ mean x y ∧ mean x y ≤ y := by
  unfold mean; constructor <;> linarith

/-! ## Stage 2: `2ⁿ → +∞` -/

/-- ORACLE: spectral-theory/CountTwoCollapse.v : pow2_ge_Sn. `n + 1 ≤ 2ⁿ`. -/
theorem pow2_ge_Sn (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) n
  norm_num at this
  linarith

/-- ORACLE: spectral-theory/CountTwoCollapse.v : cv_infty_ext. -/
theorem cv_infty_ext (f g : ℕ → ℝ) (h : ∀ n, f n = g n) (hg : Tendsto g atTop atTop) :
    Tendsto f atTop atTop := by
  rwa [show f = g from funext h]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : pow2_cv_infty. `2ⁿ → +∞`. -/
theorem pow2_cv_infty : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- ORACLE: spectral-theory/CountTwoCollapse.v : cv_infty_pow2_comp.
`2^{f k} → +∞` whenever `f k ≥ k`. -/
theorem cv_infty_pow2_comp (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k) :
    Tendsto (fun k => (2 : ℝ) ^ f k) atTop atTop :=
  pow2_cv_infty.comp (tendsto_atTop_mono hf tendsto_id)

/-! ## Stage 3: `(−2)ⁿ` oscillates -/

/-- ORACLE: spectral-theory/CountTwoCollapse.v : neg2_pow_eq. -/
theorem neg2_pow_eq (n : ℕ) : (-2 : ℝ) ^ n = (-1) ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num

/-- ORACLE: spectral-theory/CountTwoCollapse.v : m1_pow_abs. -/
theorem m1_pow_abs (n : ℕ) : |(-1 : ℝ) ^ n| = 1 := by simp

/-- ORACLE: spectral-theory/CountTwoCollapse.v : neg2_pow_abs. -/
theorem neg2_pow_abs (n : ℕ) : |(-2 : ℝ) ^ n| = 2 ^ n := by simp [abs_pow]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : m1_pow_even. -/
theorem m1_pow_even (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : m1_pow_odd. -/
theorem m1_pow_odd (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : neg2_even. -/
theorem neg2_even (k : ℕ) : (-2 : ℝ) ^ (2 * k) = 2 ^ (2 * k) := by
  rw [neg2_pow_eq, m1_pow_even, one_mul]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : neg2_odd. -/
theorem neg2_odd (k : ℕ) : (-2 : ℝ) ^ (2 * k + 1) = -2 ^ (2 * k + 1) := by
  rw [neg2_pow_eq, m1_pow_odd, neg_one_mul]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : neg2_even_cv_infty. `(−2)^{2k} → +∞`. -/
theorem neg2_even_cv_infty : Tendsto (fun k : ℕ => (-2 : ℝ) ^ (2 * k)) atTop atTop :=
  cv_infty_ext _ _ neg2_even (cv_infty_pow2_comp _ fun k => by omega)

/-- ORACLE: spectral-theory/CountTwoCollapse.v : neg2_odd_cv_neg_infty.
`−(−2)^{2k+1} → +∞`, i.e. `(−2)^{2k+1} → −∞`. -/
theorem neg2_odd_cv_neg_infty : Tendsto (fun k : ℕ => -(-2 : ℝ) ^ (2 * k + 1)) atTop atTop :=
  cv_infty_ext _ (fun k => (2 : ℝ) ^ (2 * k + 1)) (fun k => by rw [neg2_odd, neg_neg])
    (cv_infty_pow2_comp _ fun k => by omega)

/-- `(−2)^{2k+1} → −∞`, stated with `atBot`. -/
theorem neg2_odd_tendsto_atBot : Tendsto (fun k : ℕ => (-2 : ℝ) ^ (2 * k + 1)) atTop atBot := by
  have := tendsto_neg_atTop_atBot.comp neg2_odd_cv_neg_infty
  simpa [Function.comp_def] using this

/-- **Oscillation**: `(−2)ⁿ` does not tend to `+∞`. -/
theorem neg2_pow_not_tendsto_atTop : ¬ Tendsto (fun n : ℕ => (-2 : ℝ) ^ n) atTop atTop := by
  intro h
  have h1 := h.comp (show Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop from
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id)
  exact h1.not_tendsto disjoint_atTop_atBot neg2_odd_tendsto_atBot

/-- **Oscillation**: `(−2)ⁿ` does not tend to `−∞`. -/
theorem neg2_pow_not_tendsto_atBot : ¬ Tendsto (fun n : ℕ => (-2 : ℝ) ^ n) atTop atBot := by
  intro h
  have h1 := h.comp (show Tendsto (fun k : ℕ => 2 * k) atTop atTop from
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id)
  exact h1.not_tendsto disjoint_atBot_atTop neg2_even_cv_infty

/-! ## Stage 4: `c/2ⁿ → 0` -/

/-- ORACLE: spectral-theory/CountTwoCollapse.v : inv2_pow_cv0. -/
theorem inv2_pow_cv0 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- ORACLE: spectral-theory/CountTwoCollapse.v : over_pow2_cv0. -/
theorem over_pow2_cv0 (c : ℝ) : Tendsto (fun n : ℕ => c / 2 ^ n) atTop (𝓝 0) := by
  have := inv2_pow_cv0.const_mul c
  rw [mul_zero] at this
  exact this.congr fun n => by rw [inv_pow, div_eq_mul_inv]

/-- ORACLE: spectral-theory/CountTwoCollapse.v : sum_over_pow2_cv0. -/
theorem sum_over_pow2_cv0 (x y : ℝ) : Tendsto (fun n : ℕ => (x + y) / 2 ^ n) atTop (𝓝 0) :=
  over_pow2_cv0 _

/-- ORACLE: spectral-theory/CountTwoCollapse.v : diff_over_pow2_cv0. -/
theorem diff_over_pow2_cv0 (x y : ℝ) : Tendsto (fun n : ℕ => (x - y) / 2 ^ n) atTop (𝓝 0) :=
  over_pow2_cv0 _

/-! ## The bundle -/

/-- ORACLE: spectral-theory/CountTwoCollapse.v : count_two_picture. -/
theorem count_two_picture (x y : ℝ) (h : x ≠ y) :
    (pairR x y).ncard = 2
    ∧ Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop
    ∧ Tendsto (fun k : ℕ => (-2 : ℝ) ^ (2 * k)) atTop atTop
    ∧ Tendsto (fun k : ℕ => -(-2 : ℝ) ^ (2 * k + 1)) atTop atTop
    ∧ Tendsto (fun n : ℕ => (x + y) / 2 ^ n) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => (x - y) / 2 ^ n) atTop (𝓝 0) :=
  ⟨card_two x y h, pow2_cv_infty, neg2_even_cv_infty, neg2_odd_cv_neg_infty,
    sum_over_pow2_cv0 x y, diff_over_pow2_cv0 x y⟩

/-- `count_two_picture` with the Rocq predicates `cv_infty`, `Un_cv`. -/
theorem count_two_picture_coq (x y : ℝ) (h : x ≠ y) :
    (pairR x y).ncard = 2
    ∧ CoqReals.cv_infty (fun n : ℕ => (2 : ℝ) ^ n)
    ∧ CoqReals.cv_infty (fun k : ℕ => (-2 : ℝ) ^ (2 * k))
    ∧ CoqReals.cv_infty (fun k : ℕ => -(-2 : ℝ) ^ (2 * k + 1))
    ∧ CoqReals.Un_cv (fun n : ℕ => (x + y) / 2 ^ n) 0
    ∧ CoqReals.Un_cv (fun n : ℕ => (x - y) / 2 ^ n) 0 := by
  simp only [CoqReals.cv_infty_iff, CoqReals.Un_cv_iff]
  exact count_two_picture x y h

end TDLean.Spectral.CountTwoCollapse
