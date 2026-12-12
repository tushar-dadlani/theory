/-
  TDLean.AIML.Learning -- gradient descent (`ai-ml/gradient_descent_loss0.v`), "learning is
  gap-filling" (`ai-ml/MachineLearning.v`, `ai-ml/ml_gap_filling.v`) and the ℕ/ℚ learning
  model (`ai-ml/topos_learn.v`).

  ORACLE: ai-ml/gradient_descent_loss0.v, ai-ml/MachineLearning.v, ai-ml/ml_gap_filling.v,
          ai-ml/topos_learn.v

  WHAT THE ROCQ FILES DO. `gradient_descent_loss0.v` claims that gradient descent with a
  constant gradient stays on the decimal grid `ℤ/10^d` (Admitted) and that it reaches
  loss `0` (proved with `k = 0` under the hypothesis that it already did).
  `MachineLearning.v` / `ml_gap_filling.v` model "training" as inserting the midpoint
  between list neighbours more than one step apart, and prove that lists grow; the claims
  that gaps never increase and that midpoints are unique are Admitted. `topos_learn.v`
  encodes rationals as unreduced `nat * nat` pairs and proves reflexivity-style facts.

  FINDINGS.
  * `gradient_descent_loss0.v:37 grid_closed_under_update` (Admitted) is **false**
    (`grid_closed_under_update_false`: `0 - (1/10)·1·(1/10) = -1/100` is off the `1/10`
    grid); the update stays on the grid `ℤ/10^(2d)` (`grid_update_fine`). The real content,
    absent in the file: gradient descent on the quadratic loss `(a/2)(w - w*)²` satisfies
    `w_k - w* = (1 - η a)^k (w_0 - w*)` (`gd_iter_sub`), contracts the loss by
    `(1 - η a)²` per step (`gd_loss_step`), converges to `w*` when `|1 - η a| < 1`
    (`gd_tendsto`), and reaches loss `0` in finitely many steps **iff** `w_0 = w*` or
    `η a = 1` (`gd_exact_iff`) -- not because `w*` is on a grid.
  * `MachineLearning.v:212 fill_does_not_increase_gaps` (Admitted) is **false**
    (`fill_does_not_increase_gaps_false`: positions `0, 4` give `0, 2, 4`, two gaps).
    What is true: one pass lowers the number of missing interior positions
    `Σ (b - a - 1)` by exactly the gap count (`missing_fillAllGaps`), adds exactly
    `count_gaps` points (`length_fillAllGaps`, strengthening `filling_increases_density`),
    and `missing l` passes reach a line with no gaps (`train_converges`) -- the
    convergence the file's "definition of learning" asserts but never proves.
  * `ml_gap_filling.v:47 gap_has_unique_midpoint` (Admitted) is **false for every gap**:
    `half` is unconstrained, so `⟨pos a + 1, false, N⟩` and `⟨pos a + 1, true, N⟩` both
    qualify (`gap_midpoint_never_unique`); `fill_gap` does lie strictly inside the gap
    (`fillGap_between`).
  * `topos_learn.v:62` claims `q_converged v w → v = w` ("deeper: v = w") but proves
    `length v = length v`; the claim is **false** for its `nat * nat` encoding
    (`q_converged_ne`: `[1/1]` vs `[1/1, 0/1]`, since `qdot` truncates to the shorter list).
    For real vectors it is true: `⟪w,t⟫ = ‖w‖² = ‖t‖²` forces `w = t` (`eq_of_inner_eq`).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace TDLean.AIML.Learning

/-! ## Gradient descent on a quadratic loss -/

section GD

variable {K : Type*} [Field K]

/-- One gradient step on `(a/2)(w - w*)²` with learning rate `η`: `w - η a (w - w*)`. -/
def gdStep (a η wstar : K) (w : K) : K := w - η * (a * (w - wstar))

/-- `k` gradient steps from `w₀`. -/
def gdIter (a η wstar w₀ : K) (k : ℕ) : K := (gdStep a η wstar)^[k] w₀

/-- **Closed form of gradient descent on a quadratic**: `w_k - w* = (1 - ηa)^k (w₀ - w*)`.
  ORACLE: ai-ml/gradient_descent_loss0.v : weight_after -/
theorem gd_iter_sub (a η wstar w₀ : K) (k : ℕ) :
    gdIter a η wstar w₀ k - wstar = (1 - η * a) ^ k * (w₀ - wstar) := by
  induction k with
  | zero => simp [gdIter]
  | succ k ih =>
    have hs : gdIter a η wstar w₀ (k + 1) = gdStep a η wstar (gdIter a η wstar w₀ k) :=
      Function.iterate_succ_apply' _ _ _
    have hx : gdIter a η wstar w₀ k = wstar + (1 - η * a) ^ k * (w₀ - wstar) := by
      rw [← ih]; ring
    rw [hs, gdStep, hx]; ring

/-- The loss `(w - w*)²` is multiplied by `(1 - ηa)²` at each step.
  ORACLE: ai-ml/gradient_descent_loss0.v : loss_zero_at_convergence -/
theorem gd_loss_step (a η wstar w : K) :
    (gdStep a η wstar w - wstar) ^ 2 = (1 - η * a) ^ 2 * (w - wstar) ^ 2 := by
  simp only [gdStep]; ring

/-- **Loss `0` in finitely many steps happens iff `w₀ = w*` or `ηa = 1`** (the honest form of
  `loss_zero_at_convergence`, whose Rocq proof takes `k = 0` under the hypothesis
  `w_k = w*`).
  ORACLE: ai-ml/gradient_descent_loss0.v : loss_zero_at_convergence -/
theorem gd_exact_iff (a η wstar w₀ : K) :
    (∃ k, gdIter a η wstar w₀ k = wstar) ↔ w₀ = wstar ∨ η * a = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have h := gd_iter_sub a η wstar w₀ k
    rw [hk, sub_self, eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · have h' : 1 - η * a = 0 := by
        rcases k with _ | k
        · simp at h
        · exact (pow_eq_zero_iff (Nat.succ_ne_zero k)).1 h
      exact Or.inr (by linear_combination -h')
    · exact Or.inl (sub_eq_zero.1 h)
  · rintro (h | h)
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      have := gd_iter_sub a η wstar w₀ 1
      rw [h, sub_self, zero_pow one_ne_zero, zero_mul, sub_eq_zero] at this
      exact this

end GD

/-- **Gradient descent converges** to `w*` when `|1 - ηa| < 1` (e.g. `0 < ηa < 2`).
  ORACLE: ai-ml/gradient_descent_loss0.v : loss_zero_at_convergence -/
theorem gd_tendsto (a η wstar w₀ : ℝ) (h : |1 - η * a| < 1) :
    Filter.Tendsto (gdIter a η wstar w₀) Filter.atTop (nhds wstar) := by
  have h0 : Filter.Tendsto (fun k => (1 - η * a) ^ k * (w₀ - wstar)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const (w₀ - wstar)
  have := h0.add_const wstar
  simp only [zero_add] at this
  refine this.congr fun k => ?_
  rw [← gd_iter_sub]; ring

/-! ## The decimal grid -/

/-- `on_grid w d`: `w ∈ ℤ / 10^d`. -/
def OnGrid (w : ℚ) (d : ℕ) : Prop := ∃ k : ℤ, w = k / 10 ^ d

/-- **`grid_closed_under_update` is false**: `w₀ = 0`, `lr = g = 1/10`, `k = 1`, `d = 1`.
  ORACLE: ai-ml/gradient_descent_loss0.v : grid_closed_under_update -/
theorem grid_closed_under_update_false :
    ¬ ∀ (w₀ lr g : ℚ) (d k : ℕ), OnGrid w₀ d → OnGrid lr d → OnGrid g d →
      OnGrid (w₀ - lr * k * g) d := fun h => by
  obtain ⟨m, hm⟩ := h 0 (1 / 10) (1 / 10) 1 1 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have : (m : ℚ) * 10 = -1 := by
    have := hm; field_simp at this; linarith
  have h' : m * 10 = -1 := by exact_mod_cast this
  omega

/-- True version: the update stays on the finer grid `ℤ / 10^(2d)`.
  ORACLE: ai-ml/gradient_descent_loss0.v : grid_closed_under_update -/
theorem grid_update_fine {w₀ lr g : ℚ} {d : ℕ} (k : ℕ) (h₀ : OnGrid w₀ d) (h₁ : OnGrid lr d)
    (h₂ : OnGrid g d) : OnGrid (w₀ - lr * k * g) (2 * d) := by
  obtain ⟨a, rfl⟩ := h₀; obtain ⟨b, rfl⟩ := h₁; obtain ⟨c, rfl⟩ := h₂
  refine ⟨a * 10 ^ d - b * k * c, ?_⟩
  have : (10 : ℚ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [pow_mul']
  field_simp

/-! ## Gap filling -/

/-- Phases of `MachineLearning.v`. -/
inductive Phase
  | I | N
  deriving DecidableEq

/-- A point of the known line. -/
structure LinearPoint where
  pos : ℕ
  half : Bool
  ph : Phase
  deriving DecidableEq

/-- `fill_gap`: the midpoint, N-phase. -/
def fillGap (a b : LinearPoint) : LinearPoint :=
  ⟨(a.pos + b.pos) / 2, (a.pos + b.pos) % 2 == 1, .N⟩

/-- `fill_all_gaps`: insert the midpoint between neighbours more than one step apart. -/
def fillAllGaps : List LinearPoint → List LinearPoint
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a.pos + 1 < b.pos then a :: fillGap a b :: fillAllGaps (b :: rest)
    else a :: fillAllGaps (b :: rest)

/-- `count_gaps`. -/
def countGaps : List LinearPoint → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a.pos + 1 < b.pos then 1 else 0) + countGaps (b :: rest)

/-- Missing interior positions: `Σ (b - (a + 1))` over neighbours (truncated). -/
def missing : List LinearPoint → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b.pos - (a.pos + 1)) + missing (b :: rest)

/-- `train`: `n` passes. -/
def train (l : List LinearPoint) (n : ℕ) : List LinearPoint := fillAllGaps^[n] l

theorem fillAllGaps_head (b : LinearPoint) (rest : List LinearPoint) :
    ∃ t, fillAllGaps (b :: rest) = b :: t := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons c r => unfold fillAllGaps; split_ifs <;> exact ⟨_, rfl⟩

/-- **`fill_does_not_increase_gaps` is false**: `0, 4` becomes `0, 2, 4`.
  ORACLE: ai-ml/MachineLearning.v : fill_does_not_increase_gaps -/
theorem fill_does_not_increase_gaps_false :
    ¬ ∀ (a b : LinearPoint) (rest : List LinearPoint), a.pos + 1 < b.pos →
      countGaps (fillAllGaps (a :: b :: rest)) ≤ countGaps (a :: b :: rest) := fun h => by
  have := h ⟨0, false, .I⟩ ⟨4, false, .I⟩ [] (by decide)
  revert this; decide

/-- **One pass removes exactly `count_gaps` missing positions.**
  ORACLE: ai-ml/MachineLearning.v : fill_does_not_increase_gaps, count_gaps -/
theorem missing_fillAllGaps (l : List LinearPoint) :
    missing (fillAllGaps l) + countGaps l = missing l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    have ih := missing_fillAllGaps (b :: rest)
    obtain ⟨t, ht⟩ := fillAllGaps_head b rest
    unfold fillAllGaps
    rw [ht] at ih ⊢
    split_ifs with h
    · simp only [missing, countGaps, if_pos h, fillGap] at ih ⊢
      omega
    · simp only [missing, countGaps, if_neg h] at ih ⊢
      omega

/-- **One pass adds exactly `count_gaps` points** (strengthens `filling_increases_density`).
  ORACLE: ai-ml/MachineLearning.v : filling_increases_density,
  ai-ml/ml_gap_filling.v : filling_increases_density -/
theorem length_fillAllGaps (l : List LinearPoint) :
    (fillAllGaps l).length = l.length + countGaps l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    have ih := length_fillAllGaps (b :: rest)
    unfold fillAllGaps
    split_ifs with h
    · simp only [List.length_cons, countGaps, if_pos h] at ih ⊢; omega
    · simp only [List.length_cons, countGaps, if_neg h] at ih ⊢; omega

theorem countGaps_le_missing (l : List LinearPoint) : countGaps l ≤ missing l := by
  match l with
  | [] => exact le_rfl
  | [a] => exact le_rfl
  | a :: b :: rest =>
    have ih := countGaps_le_missing (b :: rest)
    simp only [countGaps, missing]
    split_ifs <;> omega

theorem fillAllGaps_of_countGaps_eq_zero (l : List LinearPoint) (h : countGaps l = 0) :
    fillAllGaps l = l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [countGaps] at h
    have hg : ¬ a.pos + 1 < b.pos := fun hg => by rw [if_pos hg] at h; omega
    rw [if_neg hg, zero_add] at h
    unfold fillAllGaps
    rw [if_neg hg, fillAllGaps_of_countGaps_eq_zero (b :: rest) h]

/-- **Training converges**: after `missing l` passes there are no gaps left (the claim of
  the file's "definition of learning", never proved there).
  ORACLE: ai-ml/MachineLearning.v : fully_learned, model_converged, train -/
theorem train_converges (l : List LinearPoint) : countGaps (train l (missing l)) = 0 := by
  suffices ∀ n l, missing l ≤ n → countGaps (train l n) = 0 from this _ l le_rfl
  intro n
  induction n with
  | zero => intro l h; exact Nat.eq_zero_of_le_zero ((countGaps_le_missing l).trans h)
  | succ n ih =>
    intro l h
    by_cases h0 : countGaps l = 0
    · have : ∀ k, train l k = l := fun k => Function.iterate_fixed
        (fillAllGaps_of_countGaps_eq_zero l h0) k
      rw [this]; exact h0
    · rw [train, Function.iterate_succ_apply]
      exact ih _ (by have := missing_fillAllGaps l; omega)

/-- `train_monotone` and its corollaries (confirmed): training never shortens the line.
  ORACLE: ai-ml/MachineLearning.v : train_monotone, training_never_regresses,
  backfill_after_extension, daily_cycle_grows_model, gap_fill_dominates_memorization -/
theorem train_monotone (l : List LinearPoint) (n : ℕ) : l.length ≤ (train l n).length := by
  induction n generalizing l with
  | zero => exact le_rfl
  | succ n ih =>
    rw [train, Function.iterate_succ_apply]
    exact (by rw [length_fillAllGaps]; omega : l.length ≤ (fillAllGaps l).length).trans (ih _)

/-- `fill_gap` lies strictly inside a gap.
  ORACLE: ai-ml/ml_gap_filling.v : fill_gap, is_gap -/
theorem fillGap_between {a b : LinearPoint} (h : a.pos + 1 < b.pos) :
    a.pos < (fillGap a b).pos ∧ (fillGap a b).pos < b.pos ∧ (fillGap a b).ph = .N := by
  refine ⟨?_, ?_, rfl⟩ <;> simp only [fillGap] <;> omega

/-- **`gap_has_unique_midpoint` is false for every gap**: the `half` bit is free.
  ORACLE: ai-ml/ml_gap_filling.v : gap_has_unique_midpoint -/
theorem gap_midpoint_never_unique {a b : LinearPoint} (h : a.pos + 1 < b.pos) :
    ¬ ∃! m : LinearPoint, a.pos < m.pos ∧ m.pos < b.pos ∧ m.ph = .N := by
  rintro ⟨m, -, hu⟩
  have h1 := hu ⟨a.pos + 1, false, .N⟩ ⟨Nat.lt_succ_self _, h, rfl⟩
  have h2 := hu ⟨a.pos + 1, true, .N⟩ ⟨Nat.lt_succ_self _, h, rfl⟩
  have := h1.trans h2.symm
  simp at this

/-- The reflection `r ↦ N - r - 1` is an involution below `N`, and its fixed point
  `r + r + 1 = N` is `N / 2` (confirmed, arithmetic).
  ORACLE: ai-ml/MachineLearning.v : reflect_involution, fixed_point_unique,
  fixed_point_is_unique_pos, ai-ml/ml_gap_filling.v : ml_fixed_point_unique -/
theorem reflect_fixed_point (N r : ℕ) :
    (r < N → N - (N - r - 1) - 1 = r) ∧ (r + r + 1 = N → r = N / 2) := by
  constructor <;> intro h <;> omega

/-! ## `topos_learn.v`: convergence in ℚ -/

/-- `qdot` on unreduced pairs, truncating to the shorter list. -/
def qdot : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ × ℕ
  | (p, q) :: vs, (p', q') :: ws =>
    let r := qdot vs ws
    (p * p' * r.2 + q * q' * r.1, q * q' * r.2)
  | _, _ => (0, 1)

/-- `q_converged`. -/
def QConverged (v w : List (ℕ × ℕ)) : Prop := qdot v w = qdot v v ∧ qdot v v = qdot w w

/-- **`q_converged` does not imply `v = w`** (the claim "deeper: v = w" of
  `q_converged_implies_same_length`).
  ORACLE: ai-ml/topos_learn.v : q_converged_implies_same_length, q_converged_reflexive -/
theorem q_converged_ne : QConverged [(1, 1)] [(1, 1), (0, 1)] ∧
    ([(1, 1)] : List (ℕ × ℕ)) ≠ [(1, 1), (0, 1)] := by
  refine ⟨⟨?_, ?_⟩, by simp⟩ <;> decide

/-- True version for real vectors: `⟪w,t⟫ = ‖w‖²` and `‖w‖² = ‖t‖²` force `w = t`.
  ORACLE: ai-ml/topos_learn.v : q_converged, q_converged_implies_same_length -/
theorem eq_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w t : E}
    (h₁ : @inner ℝ _ _ w t = @inner ℝ _ _ w w) (h₂ : @inner ℝ _ _ w w = @inner ℝ _ _ t t) :
    w = t := by
  have hw := real_inner_self_eq_norm_sq w
  have ht := real_inner_self_eq_norm_sq t
  have h0 : ‖w - t‖ ^ 2 = 0 := by rw [norm_sub_sq_real]; linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))

/-- `observer_approaches_vanishing_Q` (confirmed): `1/(n+1)` eventually drops below any
  positive rational.
  ORACLE: ai-ml/topos_learn.v : observer_approaches_vanishing_Q -/
theorem observer_approaches_vanishing {ε : ℚ} (hε : 0 < ε) : ∃ n : ℕ, 1 / ((n : ℚ) + 1) < ε :=
  exists_nat_one_div_lt hε

end TDLean.AIML.Learning
