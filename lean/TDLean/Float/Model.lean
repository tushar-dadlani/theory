/-
  TDLean.Float.Model -- the standard model of floating-point arithmetic, and dot products.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  Floating point is not a ring, so the exactness theorems of `Inference`/`Omega` do not
  transfer to it. This file sets up the standard model of rounding (Higham, *Accuracy and
  Stability of Numerical Algorithms*, §2.2):

      fl(x) = x·(1 + δ),  |δ| ≤ u        i.e.  |fl x − x| ≤ u·|x|,

  where u is the unit roundoff. It ignores overflow and underflow (a stated limitation).

  * `RoundModel`: a rounding function with its unit roundoff -- a HYPOTHESIS structure,
    never an axiom.
  * `nearest p`: round-to-nearest with p+1 significand bits IS such a model, with
    u = 2^-(p+1) (fp32: p = 23; bf16: p = 7; fp16: p = 10). So the model is satisfiable.
  * `fdot_err`: a floating-point dot product of length k satisfies
        |fdot − exact| ≤ ((1+u)^(k+1) − 1) · Σ |aᵢ bᵢ|,
    slightly weaker than Higham's γ_k but of the same order k·u.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TDLean.Float

open Finset

/-- A rounding function satisfying the standard model with unit roundoff `u`. -/
structure RoundModel where
  u : ℝ
  u_nonneg : 0 ≤ u
  fl : ℝ → ℝ
  err : ∀ x, |fl x - x| ≤ u * |x|

namespace RoundModel

variable (R : RoundModel)

theorem abs_fl_le (x : ℝ) : |R.fl x| ≤ (1 + R.u) * |x| := by
  have := R.err x
  have h := abs_sub_abs_le_abs_sub (R.fl x) x
  nlinarith [abs_nonneg x]

end RoundModel

/-! ## Round-to-nearest satisfies the model -/

/-- Round to nearest with `p` fractional significand bits (p+1 bits in all): scale by the
    leading power of two, round to an integer, scale back. -/
noncomputable def roundNearest (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    (round (x / (2 : ℝ) ^ (Int.log 2 |x| - p)) : ℝ) * (2 : ℝ) ^ (Int.log 2 |x| - p)

theorem roundNearest_err (p : ℕ) (x : ℝ) :
    |roundNearest p x - x| ≤ (2 : ℝ) ^ (-((p : ℤ) + 1)) * |x| := by
  unfold roundNearest
  split_ifs with hx
  · simp [hx]
  have hax : 0 < |x| := abs_pos.mpr hx
  set q : ℝ := (2 : ℝ) ^ (Int.log 2 |x| - p) with hq
  have hq0 : 0 < q := zpow_pos (by norm_num) _
  -- |round(x/q)·q − x| = q·|round(x/q) − x/q| ≤ q/2
  have h1 : |(round (x / q) : ℝ) * q - x| ≤ q / 2 := by
    have e : (round (x / q) : ℝ) * q - x = -((x / q - round (x / q)) * q) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hq0]
    have := abs_sub_round (x / q)
    nlinarith
  -- q = 2^(log|x|) · 2^(-p) ≤ |x| · 2^(-p)
  have h2 : q ≤ |x| * (2 : ℝ) ^ (-(p : ℤ)) := by
    rw [hq, zpow_sub₀ (by norm_num), div_eq_mul_inv, ← zpow_neg]
    exact mul_le_mul_of_nonneg_right (Int.zpow_log_le_self (by norm_num) hax)
      (zpow_nonneg (by norm_num) _)
  have h3 : (2 : ℝ) ^ (-((p : ℤ) + 1)) = (2 : ℝ) ^ (-(p : ℤ)) / 2 := by
    rw [neg_add, zpow_add₀ (by norm_num)]; norm_num; ring
  rw [h3]
  nlinarith

/-- Round-to-nearest with p+1 significand bits, as a model with u = 2^-(p+1). -/
noncomputable def nearest (p : ℕ) : RoundModel :=
  ⟨(2 : ℝ) ^ (-((p : ℤ) + 1)), zpow_nonneg (by norm_num) _, roundNearest p, roundNearest_err p⟩

/-! ## Dot products -/

/-- `(1+u)^k − 1`: the accumulated relative error factor. -/
def theta (u : ℝ) (k : ℕ) : ℝ := (1 + u) ^ k - 1

theorem theta_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ theta u k := by
  unfold theta; have := one_le_pow₀ (show (1 : ℝ) ≤ 1 + u by linarith) (n := k); linarith

theorem u_le_theta {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 1 ≤ k) : u ≤ theta u k := by
  unfold theta
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem theta_mono {u : ℝ} (hu : 0 ≤ u) {a b : ℕ} (h : a ≤ b) : theta u a ≤ theta u b := by
  unfold theta; have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + u by linarith) h; linarith

/-- A floating-point dot product: each product and each partial sum is rounded. -/
def fdot (R : RoundModel) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: l => R.fl (R.fl (x.1 * x.2) + fdot R l)

theorem abs_list_sum_le (l : List (ℝ × ℝ)) :
    |(l.map fun x => x.1 * x.2).sum| ≤ (l.map fun x => |x.1 * x.2|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- **Error of a floating-point dot product.** -/
theorem fdot_err (R : RoundModel) (l : List (ℝ × ℝ)) :
    |fdot R l - (l.map fun x => x.1 * x.2).sum| ≤
      theta R.u (l.length + 1) * (l.map fun x => |x.1 * x.2|).sum := by
  induction l with
  | nil => simp [fdot]
  | cons x l ih =>
    simp only [fdot, List.map_cons, List.sum_cons, List.length_cons]
    set p := x.1 * x.2
    set s' := (l.map fun x => x.1 * x.2).sum
    set S' := (l.map fun x => |x.1 * x.2|).sum
    set t := fdot R l
    set k := l.length + 1
    have hu := R.u_nonneg
    have hθ := theta_nonneg hu k
    have huθ := u_le_theta hu (show 1 ≤ k by omega)
    have hS' : |s'| ≤ S' := abs_list_sum_le l
    have hS0 : 0 ≤ S' := (abs_nonneg _).trans hS'
    have hP := abs_nonneg p
    have h1 := R.err (R.fl p + t)
    have h2 := R.err p
    have h3 : |t - s'| ≤ theta R.u k * S' := ih
    have hfl := R.abs_fl_le p
    -- |fl p + t| ≤ (1+u)|p| + (1+θ) S'
    have h4 : |R.fl p + t| ≤ (1 + R.u) * |p| + (1 + theta R.u k) * S' := by
      have : |t| ≤ |s'| + |t - s'| := by
        have := abs_sub_abs_le_abs_sub t s'; linarith
      calc |R.fl p + t| ≤ |R.fl p| + |t| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have hstep : theta R.u (k + 1) = R.u + theta R.u k + R.u * theta R.u k := by
      unfold theta; ring
    have htri : |R.fl (R.fl p + t) - (p + s')| ≤
        |R.fl (R.fl p + t) - (R.fl p + t)| + |R.fl p - p| + |t - s'| := by
      have e : R.fl (R.fl p + t) - (p + s') =
          (R.fl (R.fl p + t) - (R.fl p + t)) + (R.fl p - p) + (t - s') := by ring
      rw [e]
      exact abs_add_three _ _ _
    rw [hstep]
    nlinarith [mul_le_mul_of_nonneg_left h4 hu, mul_nonneg hu hθ, mul_nonneg hu hS0,
      mul_nonneg hθ hS0, mul_nonneg hu hP, mul_nonneg (mul_nonneg hu hu) hP]

/-- A dot product over a finite index set, in any fixed order. -/
noncomputable def fsum (R : RoundModel) {ι : Type*} (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  fdot R (s.toList.map fun i => (a i, b i))

theorem fsum_err (R : RoundModel) {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |fsum R s a b - ∑ i ∈ s, a i * b i| ≤ theta R.u (s.card + 1) * ∑ i ∈ s, |a i * b i| := by
  have := fdot_err R (s.toList.map fun i => (a i, b i))
  simp only [List.map_map, Function.comp_def, List.length_map, Finset.length_toList,
    Finset.sum_map_toList] at this
  exact this

end TDLean.Float
