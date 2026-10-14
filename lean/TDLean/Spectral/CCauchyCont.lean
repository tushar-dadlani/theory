/-
  TDLean.Spectral.CCauchyCont

  ORACLE: spectral-theory/CCauchyCont.v

  What the Rocq file proves. Only the algebraic core announced in its header (the global
  continuity of the clamped Cauchy integral itself is not in the file):
  * `Cmod_Cpow`: `‖aᵏ‖ = ‖a‖ᵏ`; the ring identities `cpow_step`, `rstep`, `rcomm`;
  * `Cpow_diff_bound`: `‖a^{m+1} − b^{m+1}‖ ≤ (m+1) M^m ‖a − b‖` for `‖a‖, ‖b‖ ≤ M`;
  * `Cinv_pow_diff_bound`: `‖a^{−(m+1)} − b^{−(m+1)}‖ ≤ (m+1) M^m / (d^{m+1} d^{m+1}) ‖a − b‖`
    for `d ≤ ‖a‖, ‖b‖ ≤ M`, `0 < d`.

  mathlib identifications. `Cmod_Cpow` is `norm_pow`; `Cpow a k = a ^ k`
  (`RootsOfUnity.Cpow_eq`). The bounds are Lipschitz statements, bundled as mathlib's
  `LipschitzOnWith`: `z ↦ z^{m+1}` is `(m+1)M^m`-Lipschitz on `closedBall 0 M`
  (`lipschitzOnWith_pow`), and `z ↦ (z^{m+1})⁻¹` is Lipschitz on the annulus
  `{d ≤ ‖z‖ ≤ M}` (`lipschitzOnWith_inv_pow`).

  Findings. All true as stated, none vacuous. The bound of `Cinv_pow_diff_bound` comes from
  `a⁻ⁿ − b⁻ⁿ = (bⁿ − aⁿ)/(aⁿbⁿ)` and `Cpow_diff_bound`; it is the product of the two
  estimates, not an optimal Lipschitz constant on the annulus.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CTaylor
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace TDLean.Spectral.CCauchyCont

open Complex Metric

/-- ORACLE: spectral-theory/CCauchyCont.v : Cmod_Cpow. -/
theorem Cmod_Cpow (a : ℂ) (k : ℕ) : ‖a ^ k‖ = ‖a‖ ^ k := norm_pow a k

/-- ORACLE: spectral-theory/CCauchyCont.v : cpow_step. -/
theorem cpow_step (a b P Q : ℂ) : a * P - b * Q = a * (P - Q) + (a - b) * Q := by ring

/-- ORACLE: spectral-theory/CCauchyCont.v : rstep. -/
theorem rstep (M Mm I C : ℝ) : M * (I * Mm * C) + C * (M * Mm) = (I + 1) * (M * Mm) * C := by
  ring

/-- ORACLE: spectral-theory/CCauchyCont.v : rcomm. -/
theorem rcomm (X C iD : ℝ) : X * C * iD = X * iD * C := by ring

/-- ORACLE: spectral-theory/CCauchyCont.v : Cpow_diff_bound.
`‖a^{m+1} − b^{m+1}‖ ≤ (m+1) M^m ‖a − b‖` for `‖a‖, ‖b‖ ≤ M`. -/
theorem Cpow_diff_bound (a b : ℂ) (M : ℝ) (m : ℕ) (Ha : ‖a‖ ≤ M) (Hb : ‖b‖ ≤ M) :
    ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * M ^ m * ‖a - b‖ := by
  have HM : 0 ≤ M := (norm_nonneg a).trans Ha
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' a, pow_succ' b, cpow_step]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ * ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖a - b‖) :=
      mul_le_mul Ha ih (norm_nonneg _) HM
    have h2 : ‖a - b‖ * ‖b‖ ^ (m + 1) ≤ ‖a - b‖ * M ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) Hb _) (norm_nonneg _)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast; ring

/-- ORACLE: spectral-theory/CCauchyCont.v : Cinv_pow_diff_bound. -/
theorem Cinv_pow_diff_bound (a b : ℂ) (d M : ℝ) (m : ℕ) (Hd : 0 < d) (Hda : d ≤ ‖a‖)
    (Hdb : d ≤ ‖b‖) (HaM : ‖a‖ ≤ M) (HbM : ‖b‖ ≤ M) :
    ‖(a ^ (m + 1))⁻¹ - (b ^ (m + 1))⁻¹‖ ≤
      ((m + 1 : ℕ) : ℝ) * M ^ m / (d ^ (m + 1) * d ^ (m + 1)) * ‖a - b‖ := by
  have ha : a ≠ 0 := norm_pos_iff.1 (Hd.trans_le Hda)
  have hb : b ≠ 0 := norm_pos_iff.1 (Hd.trans_le Hdb)
  have hap := pow_ne_zero (m + 1) ha
  have hbp := pow_ne_zero (m + 1) hb
  have Heq : (a ^ (m + 1))⁻¹ - (b ^ (m + 1))⁻¹ =
      (b ^ (m + 1) - a ^ (m + 1)) * (a ^ (m + 1) * b ^ (m + 1))⁻¹ := by
    field_simp
  rw [Heq, norm_mul, norm_inv, norm_mul, norm_pow, norm_pow]
  have Hdiff : ‖b ^ (m + 1) - a ^ (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * M ^ m * ‖a - b‖ := by
    rw [← norm_neg (a - b), neg_sub]; exact Cpow_diff_bound b a M m HbM HaM
  have Hdpos : 0 < d ^ (m + 1) := pow_pos Hd _
  have Hden : d ^ (m + 1) * d ^ (m + 1) ≤ ‖a‖ ^ (m + 1) * ‖b‖ ^ (m + 1) :=
    mul_le_mul (pow_le_pow_left₀ Hd.le Hda _) (pow_le_pow_left₀ Hd.le Hdb _) Hdpos.le
      (by positivity)
  calc ‖b ^ (m + 1) - a ^ (m + 1)‖ * (‖a‖ ^ (m + 1) * ‖b‖ ^ (m + 1))⁻¹
      ≤ (((m + 1 : ℕ) : ℝ) * M ^ m * ‖a - b‖) * (d ^ (m + 1) * d ^ (m + 1))⁻¹ :=
        mul_le_mul Hdiff (inv_anti₀ (by positivity) Hden) (by positivity)
          ((norm_nonneg _).trans Hdiff)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-! ## The bundled Lipschitz forms -/

/-- `z ↦ z^{m+1}` is `(m+1)M^m`-Lipschitz on `closedBall 0 M`. -/
theorem lipschitzOnWith_pow (M : ℝ) (m : ℕ) :
    LipschitzOnWith (Real.toNNReal (((m + 1 : ℕ) : ℝ) * M ^ m)) (fun z : ℂ => z ^ (m + 1))
      (closedBall 0 M) := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
  rw [mem_closedBall, dist_zero_right] at hx hy
  simpa [dist_eq_norm] using Cpow_diff_bound x y M m hx hy

/-- `z ↦ (z^{m+1})⁻¹` is Lipschitz on the annulus `{d ≤ ‖z‖ ≤ M}`. -/
theorem lipschitzOnWith_inv_pow (d M : ℝ) (m : ℕ) (Hd : 0 < d) :
    LipschitzOnWith
      (Real.toNNReal (((m + 1 : ℕ) : ℝ) * M ^ m / (d ^ (m + 1) * d ^ (m + 1))))
      (fun z : ℂ => (z ^ (m + 1))⁻¹) {z | d ≤ ‖z‖ ∧ ‖z‖ ≤ M} := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
  simpa [dist_eq_norm] using Cinv_pow_diff_bound x y d M m Hd hx.1 hy.1 hx.2 hy.2

end TDLean.Spectral.CCauchyCont
