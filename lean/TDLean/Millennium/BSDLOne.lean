import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# BSD-3: the certified value `L(y² = x³ − x, 1) > 0` — the numerical half (classical)

`S = Σ_{(a,c) ∈ ℤ²} tc(a,c)/(a² + 4c²) · e^{−α(a² + 4c²)}`, `α = 2π/√32`,
`tc(a,c) = (−1)^c a` for `a ≡ 1 (mod 4)` (else `0`). The functional equation gives
`L(E, 1) = 2S` (`BSDLOneGlue`). Here: **`S_pos : 0 < S`**, with an explicit enclosure.

Certificate: the term `(1, 0)` is `r = e^{−α}`. Every other nonzero term has
`a² + 4c² ≥ |a| + |c| + 3` and `|tc|/(a² + 4c²) ≤ 1`, so the rest is at most
`r³ (Σ_n r^{|n|})² = r³((1 + r)/(1 − r))²`, which is `< r` iff `r² + 2r < 1`.
That holds since `r < 0.37`: `α > 1.1` (`π > 3.14`, `√32 < 5.66`) and
`e^α ≥ 1 + α + α²/2 > 2.705`.
-/

namespace TDLean.Millennium.BSD.LOne

open Real

/-- Lattice coefficient `(−1)^c a` on `a ≡ 1 (mod 4)`. -/
noncomputable def tc (x : ℤ × ℤ) : ℝ := if x.1 % 4 = 1 then (-1 : ℝ) ^ x.2.natAbs * x.1 else 0

/-- `a² + 4c²`. -/
def nrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + 4 * x.2 ^ 2

/-- `α = 2π/√32`. -/
noncomputable def α : ℝ := 2 * π / Real.sqrt 32

/-- `r = e^{−α}`. -/
noncomputable def r : ℝ := rexp (-α)

/-- One term of the series for `L(E, 1)/2`. -/
noncomputable def f (x : ℤ × ℤ) : ℝ := tc x / (nrm x : ℝ) * rexp (-α * nrm x)

/-- `S = L(E, 1)/2`. -/
noncomputable def S : ℝ := ∑' x, f x

lemma alpha_gt : (1.1 : ℝ) < α := by
  have hs : Real.sqrt 32 < 5.66 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
  rw [α, lt_div_iff₀ hs0]
  nlinarith [Real.pi_gt_d2]

lemma r_pos : 0 < r := Real.exp_pos _

lemma r_lt : r < 0.37 := by
  have h1 := alpha_gt
  have h2 := Real.quadratic_le_exp_of_nonneg (x := α) (by linarith)
  have h3 : (2.705 : ℝ) < rexp α := by nlinarith
  rw [r, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma r_lt_one : r < 1 := by linarith [r_lt]

/-- `r^k = e^{−αk}`. -/
lemma r_pow (k : ℕ) : r ^ k = rexp (-α * k) := by
  rw [r, ← Real.exp_nat_mul]; ring_nf

/-- `Σ_{n ∈ ℤ} r^{|n|} = (1 + r)/(1 − r)`. -/
lemma hasSum_rabs : HasSum (fun n : ℤ => r ^ n.natAbs) ((1 + r) / (1 - r)) := by
  have h0 := hasSum_geometric_of_lt_one r_pos.le r_lt_one
  have h1 := (hasSum_geometric_of_lt_one r_pos.le r_lt_one).mul_left r
  have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => r ^ n.natAbs) (by simpa using h0)
    (by
      refine h1.congr_fun fun n => ?_
      simp only [Int.natAbs_neg]
      rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega, pow_succ, mul_comm])
  convert this using 1
  have : 1 - r ≠ 0 := by linarith [r_lt_one]
  field_simp

lemma nat_bound (A C : ℕ) (hA : A % 2 = 1) (h1 : A = 1 → C ≠ 0) :
    A + C + 3 ≤ A ^ 2 + 4 * C ^ 2 := by
  rcases Nat.lt_or_ge A 3 with h | h
  · have : A = 1 := by omega
    subst this
    have hC : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (h1 rfl)
    nlinarith
  · have : C ≤ C ^ 2 := Nat.le_self_pow two_ne_zero C
    have : 3 * A ≤ A ^ 2 := by nlinarith
    nlinarith

lemma nrm_cast (x : ℤ × ℤ) :
    ((nrm x : ℤ) : ℝ) = (x.1.natAbs : ℝ) ^ 2 + 4 * (x.2.natAbs : ℝ) ^ 2 := by
  simp only [nrm, Nat.cast_natAbs, Int.cast_abs, sq_abs]; push_cast; ring

/-- Core estimate: on the support, `|f x| ≤ e^{−α N}` with `N = a² + 4c²`. -/
lemma abs_f_core (x : ℤ × ℤ) (h : x.1 % 4 = 1) :
    |f x| ≤ rexp (-α * ((x.1.natAbs : ℝ) ^ 2 + 4 * (x.2.natAbs : ℝ) ^ 2)) := by
  have hA : 1 ≤ x.1.natAbs := by omega
  have hAr : (1 : ℝ) ≤ x.1.natAbs := by exact_mod_cast hA
  set A : ℝ := (x.1.natAbs : ℝ)
  set C : ℝ := (x.2.natAbs : ℝ)
  have hN : 0 < A ^ 2 + 4 * C ^ 2 := by positivity
  have htc : |tc x| = A := by
    simp only [tc, if_pos h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, A,
      Nat.cast_natAbs, Int.cast_abs]
  unfold f
  rw [nrm_cast, abs_mul, abs_div, htc, abs_of_pos hN, abs_of_pos (Real.exp_pos _)]
  have : A / (A ^ 2 + 4 * C ^ 2) ≤ 1 := by
    rw [div_le_one hN]; nlinarith [sq_nonneg C]
  calc A / (A ^ 2 + 4 * C ^ 2) * rexp (-α * (A ^ 2 + 4 * C ^ 2))
      ≤ 1 * rexp (-α * (A ^ 2 + 4 * C ^ 2)) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = _ := one_mul _

lemma alpha_pos : 0 < α := by linarith [alpha_gt]

/-- `|f x| ≤ r^{|a|} r^{|c|}` for every `x`. -/
lemma abs_f_le (x : ℤ × ℤ) : |f x| ≤ r ^ x.1.natAbs * r ^ x.2.natAbs := by
  by_cases h : x.1 % 4 = 1
  · refine (abs_f_core x h).trans ?_
    rw [r_pow, r_pow, ← Real.exp_add, Real.exp_le_exp]
    have hC : (x.2.natAbs : ℝ) ≤ (x.2.natAbs : ℝ) ^ 2 := by
      have : x.2.natAbs ≤ x.2.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    have hA : (x.1.natAbs : ℝ) ≤ (x.1.natAbs : ℝ) ^ 2 := by
      have : x.1.natAbs ≤ x.1.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    nlinarith [alpha_pos]
  · simp only [f, tc, if_neg h, zero_div, zero_mul, abs_zero]
    have := r_pos
    positivity

/-- `|f x| ≤ r³ r^{|a|} r^{|c|}` off `(1, 0)`. -/
lemma abs_f_le' (x : ℤ × ℤ) (hx : x ≠ (1, 0)) :
    |f x| ≤ r ^ 3 * (r ^ x.1.natAbs * r ^ x.2.natAbs) := by
  by_cases h : x.1 % 4 = 1
  · refine (abs_f_core x h).trans ?_
    have hb := nat_bound x.1.natAbs x.2.natAbs (by omega) (by
      intro h1 h2
      apply hx
      exact Prod.ext (by simp; omega) (by simp; omega))
    have hb' : (x.1.natAbs : ℝ) + x.2.natAbs + 3 ≤ (x.1.natAbs : ℝ) ^ 2 + 4 * (x.2.natAbs : ℝ) ^ 2 := by
      exact_mod_cast hb
    rw [r_pow, r_pow, r_pow, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith [alpha_pos]
  · simp only [f, tc, if_neg h, zero_div, zero_mul, abs_zero]
    have := r_pos
    positivity

/-- `T = Σ_n r^{|n|}`. -/
noncomputable def T : ℝ := (1 + r) / (1 - r)

lemma hasSum_bound : HasSum (fun x : ℤ × ℤ => r ^ x.1.natAbs * r ^ x.2.natAbs) (T * T) := by
  have hs : Summable fun n : ℤ => ‖r ^ n.natAbs‖ :=
    hasSum_rabs.summable.congr fun n => (Real.norm_of_nonneg (pow_nonneg r_pos.le _)).symm
  have hm : Summable fun x : ℤ × ℤ => r ^ x.1.natAbs * r ^ x.2.natAbs :=
    summable_mul_of_summable_norm (f := fun n : ℤ => r ^ n.natAbs)
      (g := fun n : ℤ => r ^ n.natAbs) hs hs
  exact HasSum.mul (f := fun n : ℤ => r ^ n.natAbs) (g := fun n : ℤ => r ^ n.natAbs)
    hasSum_rabs hasSum_rabs hm

lemma summable_f : Summable f :=
  Summable.of_norm_bounded hasSum_bound.summable fun x => by
    rw [Real.norm_eq_abs]; exact abs_f_le x

lemma f_one : f (1, 0) = r := by
  simp [f, tc, nrm, r]

lemma rT_lt : r * T < 1 := by
  have h1 := r_lt; have h0 := r_pos
  rw [T, mul_div_assoc', div_lt_one (by linarith)]
  nlinarith

/-- **The certified lower bound** `S ≥ r − r³T² > 0`. -/
theorem S_ge : r - r ^ 3 * (T * T) ≤ S := by
  classical
  rw [S, summable_f.tsum_eq_add_tsum_ite (1, 0), f_one]
  have hb : ‖∑' x, (if x = (1, 0) then 0 else f x)‖ ≤ r ^ 3 * (T * T) := by
    refine tsum_of_norm_bounded (hasSum_bound.mul_left (r ^ 3)) fun x => ?_
    split_ifs with hx
    · simp only [norm_zero]; have := r_pos; positivity
    · rw [Real.norm_eq_abs]; exact abs_f_le' x hx
  rw [Real.norm_eq_abs] at hb
  linarith [neg_abs_le (∑' x, (if x = (1, 0) then 0 else f x))]

/-- **`S > 0`**, hence `L(E, 1) = 2S ≠ 0`. -/
theorem S_pos : 0 < S := by
  have h := S_ge
  have h0 := r_pos
  have hT : 0 ≤ T := div_nonneg (by linarith) (by linarith [r_lt_one])
  have hrT := rT_lt
  have : r ^ 3 * (T * T) < r := by
    have e : r ^ 3 * (T * T) = r * ((r * T) * (r * T)) := by ring
    rw [e]
    have : (r * T) * (r * T) < 1 := by nlinarith [mul_nonneg h0.le hT]
    nlinarith
  linarith

end TDLean.Millennium.BSD.LOne
