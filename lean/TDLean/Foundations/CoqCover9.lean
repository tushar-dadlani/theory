/-
  TDLean.Foundations.CoqCover9 -- refutation of `active_region_polynomial.v :
  base_factor_at_log_n` (Admitted in Rocq; recorded as false by hand in §3.15).

  The Rocq statement, inside `Module ConcentrationApproach` (the module's `Variable`s and
  `Hypothesis`es are not used by it):

    Lemma base_factor_at_log_n : forall alpha n,
      0 < alpha -> (1 <= n)%nat ->
      let k := Z.to_nat (up (ln (INR n) / log_phi)) in
      Rabs (base_factor_k k alpha - Rpower (base_factor_0 alpha) (INR n)) < 1/INR n.

  with `Rpower x y = exp (y * ln x)`, `base_factor_0 α = (7/8)^α · 2(1 − e^{−3α/8})`,
  `base_factor_k (k+1) α = Rpower (base_factor_k k α) φ`, and `up x` the integer with
  `x < up x ≤ x + 1`, i.e. `⌊x⌋ + 1` (`coqUp_spec`, `coqUp_unique`).

  Counterexample: `α = 4`, `n = 12`. Then `φ⁵ ≤ 12 < φ⁶`, so `k = 6`, and with
  `b = base_factor_0 4 ∈ [0.905, 0.918]` (from `e ∈ (2.7182818283, 2.7182818286)`):
  `base_factor_k 6 4 = b^{φ⁶} ≤ b^17` and `b^12 − b^17 ≥ 0.905^12 (1 − 0.918^5) > 1/12`.
  (True values: `b ≈ 0.9108`, difference `≈ 0.122`, `1/12 ≈ 0.083`.)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TDLean.Foundations.CoqCover9

open Real

/-- Rocq's `Rpower x y = exp (y * ln x)` (agrees with `x ^ y` for `x > 0`).
  ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
noncomputable def rpowC (x y : ℝ) : ℝ := Real.exp (y * Real.log x)

/-- ORACLE: 00-foundations/active_region_polynomial.v : phi_r -/
noncomputable def phiR : ℝ := (1 + √5) / 2

/-- ORACLE: 00-foundations/active_region_polynomial.v : log_phi -/
noncomputable def logPhi : ℝ := Real.log ((1 + √5) / 2)

/-- ORACLE: 00-foundations/active_region_polynomial.v : base_factor_0 -/
noncomputable def bf0 (α : ℝ) : ℝ := rpowC (7 / 8) α * (2 * (1 - Real.exp (-(3 * α / 8))))

/-- ORACLE: 00-foundations/active_region_polynomial.v : base_factor_k -/
noncomputable def bfk : ℕ → ℝ → ℝ
  | 0, α => bf0 α
  | k + 1, α => rpowC (bfk k α) phiR

/-- Rocq's `up x` (`archimed`: `x < up x ∧ up x − x ≤ 1`) is `⌊x⌋ + 1`.
  ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
noncomputable def coqUp (x : ℝ) : ℤ := ⌊x⌋ + 1

/-- ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
theorem coqUp_spec (x : ℝ) : x < (coqUp x : ℝ) ∧ (coqUp x : ℝ) - x ≤ 1 := by
  unfold coqUp
  push_cast
  exact ⟨Int.lt_floor_add_one x, by linarith [Int.floor_le x]⟩

/-- `archimed` determines `up` uniquely, so `coqUp` is Rocq's `up`.
  ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
theorem coqUp_unique (x : ℝ) (z : ℤ) (h1 : x < (z : ℝ)) (h2 : (z : ℝ) - x ≤ 1) : z = coqUp x := by
  unfold coqUp
  have : ⌊x⌋ = z - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  omega

/-- `base_factor_k k α = b^(φ^k)` for `b = base_factor_0 α > 0`.
  ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
theorem bfk_eq_of_pos {α : ℝ} (hb : 0 < bf0 α) (k : ℕ) :
    bfk k α = Real.exp (phiR ^ k * Real.log (bf0 α)) := by
  induction k with
  | zero => simp [bfk, Real.exp_log hb]
  | succ k ih => rw [bfk, ih, rpowC, Real.log_exp, pow_succ]; congr 1; ring

/-- `1.61 < φ < 1.62`.
  ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
theorem phiR_bounds : 1.61 < phiR ∧ phiR < 1.62 := by
  have h1 : (2.22 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < (2.24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold phiR
  constructor <;> linarith

/-- `b = base_factor_0 4 ∈ [0.905, 0.918]`.
  ORACLE: 00-foundations/active_region_polynomial.v -- auxiliary to this port -/
theorem bf0_four_bounds : 0.905 ≤ bf0 4 ∧ bf0 4 ≤ 0.918 := by
  have hc : rpowC (7 / 8) 4 = (7 / 8 : ℝ) ^ 4 := by
    unfold rpowC
    rw [show (4 : ℝ) * Real.log (7 / 8) = Real.log ((7 / 8 : ℝ) ^ 4) by
          rw [Real.log_pow]; norm_num]
    exact Real.exp_log (by norm_num)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  set y := Real.exp (3 / 2) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hyy : y * y = Real.exp 1 ^ 3 := by
    rw [hy, ← Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have he3lo : (19.36 : ℝ) < Real.exp 1 ^ 3 := by
    have : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (19.36 : ℝ) < 2.7182818283 ^ 3 by norm_num]
  have he3hi : Real.exp 1 ^ 3 < (21.16 : ℝ) := by
    have : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he2 (by positivity) (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 21.16 by norm_num]
  have hylo : 4.4 < y := by nlinarith
  have hyhi : y < 4.6 := by nlinarith
  have hneg : Real.exp (-(3 * 4 / 8)) = 1 / y := by
    rw [hy, show (-(3 * 4 / 8) : ℝ) = -(3 / 2) by norm_num, Real.exp_neg, one_div]
  have hinvlo : 1 / 4.6 < 1 / y := one_div_lt_one_div_of_lt hy0 hyhi
  have hinvhi : 1 / y < 1 / 4.4 := one_div_lt_one_div_of_lt (by norm_num) hylo
  unfold bf0
  rw [hc, hneg]
  constructor
  · nlinarith
  · nlinarith

/-- **`base_factor_at_log_n` is false** (counterexample `α = 4`, `n = 12`, `k = 6`).
  ORACLE: 00-foundations/active_region_polynomial.v : base_factor_at_log_n -/
theorem base_factor_at_log_n_false :
    ¬ ∀ (α : ℝ) (n : ℕ), 0 < α → 1 ≤ n →
      let k := (coqUp (Real.log (n : ℝ) / logPhi)).toNat
      |bfk k α - rpowC (bf0 α) (n : ℝ)| < 1 / (n : ℝ) := by
  intro h
  have H := h 4 12 (by norm_num) (by norm_num)
  simp only at H
  obtain ⟨hφ1, hφ2⟩ := phiR_bounds
  have hφpos : 0 < phiR := by linarith
  have hlogφ : logPhi = Real.log phiR := rfl
  have hlpos : 0 < logPhi := by rw [hlogφ]; exact Real.log_pos (by linarith)
  -- k = 6, from φ⁵ ≤ 12 < φ⁶
  have h5 : phiR ^ 5 ≤ 12 := by
    have : phiR ^ 5 ≤ (1.62 : ℝ) ^ 5 := pow_le_pow_left₀ hφpos.le hφ2.le 5
    linarith [show (1.62 : ℝ) ^ 5 ≤ 12 by norm_num]
  have h6 : (17 : ℝ) ≤ phiR ^ 6 := by
    have : (1.61 : ℝ) ^ 6 ≤ phiR ^ 6 := pow_le_pow_left₀ (by norm_num) hφ1.le 6
    linarith [show (17 : ℝ) ≤ 1.61 ^ 6 by norm_num]
  have hl5 : Real.log (phiR ^ 5) = 5 * Real.log phiR := by rw [Real.log_pow]; norm_num
  have hl6 : Real.log (phiR ^ 6) = 6 * Real.log phiR := by rw [Real.log_pow]; norm_num
  have hk : (coqUp (Real.log ((12 : ℕ) : ℝ) / logPhi)).toNat = 6 := by
    have hfl : ⌊Real.log ((12 : ℕ) : ℝ) / logPhi⌋ = 5 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ hlpos, hlogφ, ← hl5]
        exact Real.log_le_log (pow_pos hφpos 5) h5
      · rw [div_lt_iff₀ hlpos, hlogφ, show ((5 : ℝ) + 1) = 6 by norm_num, ← hl6]
        exact Real.log_lt_log (by norm_num) (by linarith)
    unfold coqUp; rw [hfl]; rfl
  rw [hk] at H
  obtain ⟨hblo, hbhi⟩ := bf0_four_bounds
  have hb0 : 0 < bf0 4 := by linarith
  rw [bfk_eq_of_pos hb0 6] at H
  unfold rpowC at H
  generalize bf0 4 = b at H hb0 hblo hbhi
  have hLneg : Real.log b < 0 := Real.log_neg hb0 (by linarith)
  have hpow : ∀ m : ℕ, Real.exp ((m : ℝ) * Real.log b) = b ^ m := by
    intro m; rw [Real.exp_nat_mul, Real.exp_log hb0]
  rw [hpow 12] at H
  have hup : Real.exp (phiR ^ 6 * Real.log b) ≤ b ^ 17 := by
    rw [← hpow 17]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have hb12 : (0.905 : ℝ) ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ (by norm_num) hblo 12
  have hb5 : b ^ 5 ≤ (0.918 : ℝ) ^ 5 := pow_le_pow_left₀ hb0.le hbhi 5
  have hgap : (1 : ℝ) / 12 < b ^ 12 - b ^ 17 := by
    have hfac : b ^ 12 - b ^ 17 = b ^ 12 * (1 - b ^ 5) := by ring
    rw [hfac]
    have h1 : (0.905 : ℝ) ^ 12 * (1 - 0.918 ^ 5) ≤ b ^ 12 * (1 - b ^ 5) :=
      mul_le_mul hb12 (by linarith) (by norm_num) (pow_nonneg hb0.le 12)
    have h2 : (1 : ℝ) / 12 < (0.905 : ℝ) ^ 12 * (1 - 0.918 ^ 5) := by norm_num
    linarith
  have habs : b ^ 12 - Real.exp (phiR ^ 6 * Real.log b) ≤
      |Real.exp (phiR ^ 6 * Real.log b) - b ^ 12| := by
    rw [abs_sub_comm]; exact le_abs_self _
  push_cast at H
  linarith

end TDLean.Foundations.CoqCover9
