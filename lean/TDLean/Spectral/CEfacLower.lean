/-
  TDLean.Spectral.CEfacLower

  ORACLE: spectral-theory/CEfacLower.v

  WHAT THE ROCQ FILE PROVES. Lower bounds for one genus-one Weierstrass factor
  `Efac z ρ = (1 − z/ρ) e^{z/ρ}` (`XiHadamardProd.Efac`):
  * `exp_quad_lower`: `1 + s + s²/4 ≤ eˢ` for `s ≥ 0`;
  * `exp_neg_quad_le`: `e^{−t−t²} ≤ 1 − t` for `−1/2 ≤ t ≤ 1/5`;
  * `Cnorm2_one_minus`, `Cmod_one_minus_sq`: `|1 − w|² = 1 − 2 Re w + |w|²`;
  * `Efac_mod`: `|Efac z ρ| = |1 − z/ρ| · e^{Re(z/ρ)}`; `Cmod_quot`: `|z/ρ| = |z|/|ρ|`;
  * `Efac_lower_far`: `10|z| ≤ |ρ| ⇒ e^{−2|z|²/|ρ|²} ≤ |Efac z ρ|` (quadratic, far from `ρ`);
  * `Efac_lower_near`: `(|ρ − z|/|ρ|) e^{−|z|/|ρ|} ≤ |Efac z ρ|` (always).
  All eight results are ported with their names. `Cnorm2` is `Complex.normSq`, `Cmod` is `‖·‖`
  (DICTIONARY), `Cinv` is `⁻¹`.

  BEYOND ROCQ.
  * The hypothesis `ρ ≠ 0` is unnecessary in `Cmod_quot`, `Efac_lower_far`, `Efac_lower_near`
    (Rocq's and mathlib's `0⁻¹ = 0`): `Cmod_quot'`, `Efac_lower_far'`, `Efac_lower_near'`.
  * `hadProd_lower`: the far bound multiplied over a whole sequence — for `HadSeq ρ`
    (`‖ρₙ‖ ≥ 1`, `Σ ‖ρₙ‖⁻² < ∞`) and `z` with `10‖z‖ ≤ ‖ρₙ‖` for every `n`,
    `exp(−2‖z‖² Σ' ‖ρₙ‖⁻²) ≤ ‖hadProd ρ z‖` (the infinite product `∏' Efac z ρₙ`), hence
    `hadProd ρ z ≠ 0` there (`hadProd_ne_zero_of_small`).

  FINDINGS. All true as stated, none vacuous. The header is accurate: only single-factor
  estimates (plus nothing about where `ρ` lies); the minimum modulus of the product along
  circles avoiding the zeros is not in this file. AXIOMS: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardProd

namespace TDLean.Spectral.CEfacLower

open Finset Filter Topology
open TDLean.Spectral.XiHadamardProd (Efac HadSeq hadProd hadProd_tendsto)
open TDLean.Spectral.CInfProd (Pprod)

/-! ## A. two real inequalities -/

/-- ORACLE: spectral-theory/CEfacLower.v : exp_quad_lower. -/
theorem exp_quad_lower (s : ℝ) (hs : 0 ≤ s) : 1 + s + s ^ 2 / 4 ≤ Real.exp s := by
  have h := Real.add_one_le_exp (s / 2)
  have e : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  nlinarith

/-- ORACLE: spectral-theory/CEfacLower.v : exp_neg_quad_le. -/
theorem exp_neg_quad_le (t : ℝ) (hlo : -1 / 2 ≤ t) (hhi : t ≤ 1 / 5) :
    Real.exp (-t - t ^ 2) ≤ 1 - t := by
  have Hkey : 1 ≤ Real.exp (t + t ^ 2) * (1 - t) := by
    rcases le_or_gt t 0 with ht | ht
    · have H := Real.add_one_le_exp (t + t ^ 2)
      have Hpr : (t + t ^ 2 + 1) * (1 - t) ≤ Real.exp (t + t ^ 2) * (1 - t) :=
        mul_le_mul_of_nonneg_right H (by linarith)
      nlinarith [pow_two_nonneg t, mul_nonneg (neg_nonneg.2 ht) (pow_two_nonneg t)]
    · have Hs0 : 0 ≤ t + t ^ 2 := by positivity
      have H := exp_quad_lower (t + t ^ 2) Hs0
      have Hlb : 1 + t + 5 / 4 * t ^ 2 ≤ Real.exp (t + t ^ 2) := by
        nlinarith [pow_pos ht 3, pow_pos ht 4]
      have Hpr : (1 + t + 5 / 4 * t ^ 2) * (1 - t) ≤ Real.exp (t + t ^ 2) * (1 - t) :=
        mul_le_mul_of_nonneg_right Hlb (by linarith)
      nlinarith [mul_nonneg (pow_two_nonneg t) (by linarith : (0 : ℝ) ≤ 1 / 5 - t)]
  have e1 : Real.exp (-t - t ^ 2) * Real.exp (t + t ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (-t - t ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left Hkey hpos.le]

/-! ## B. the modulus of `1 − w` -/

/-- ORACLE: spectral-theory/CEfacLower.v : Cnorm2_one_minus. -/
theorem Cnorm2_one_minus (w : ℂ) :
    Complex.normSq (1 - w) = 1 - 2 * w.re + Complex.normSq w := by
  simp [Complex.normSq_apply]; ring

/-- ORACLE: spectral-theory/CEfacLower.v : Cmod_one_minus_sq. -/
theorem Cmod_one_minus_sq (w : ℂ) : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Cnorm2_one_minus]

/-! ## C. the factor, split into its two pieces -/

/-- ORACLE: spectral-theory/CEfacLower.v : Efac_mod. -/
theorem Efac_mod (z rho : ℂ) :
    ‖Efac z rho‖ = ‖1 - z * rho⁻¹‖ * Real.exp (z * rho⁻¹).re := by
  rw [Efac, norm_mul, Complex.norm_exp]

/-- `|z/ρ| = |z|/|ρ|`, with no hypothesis (`0⁻¹ = 0`). -/
theorem Cmod_quot' (z rho : ℂ) : ‖z * rho⁻¹‖ = ‖z‖ / ‖rho‖ := by
  rw [norm_mul, norm_inv, div_eq_mul_inv]

/-- ORACLE: spectral-theory/CEfacLower.v : Cmod_quot. (The hypothesis is unused: `Cmod_quot'`.) -/
theorem Cmod_quot (z rho : ℂ) (_hr : rho ≠ 0) : ‖z * rho⁻¹‖ = ‖z‖ / ‖rho‖ := Cmod_quot' z rho

/-! ## D. FAR: the quadratic bound -/

/-- ORACLE: spectral-theory/CEfacLower.v : Efac_lower_far. -/
theorem Efac_lower_far (z rho : ℂ) (hr : rho ≠ 0) (hfar : 10 * ‖z‖ ≤ ‖rho‖) :
    Real.exp (-(2 * ‖z‖ ^ 2 / ‖rho‖ ^ 2)) ≤ ‖Efac z rho‖ := by
  set w := z * rho⁻¹ with hw
  have hm : 0 < ‖rho‖ := norm_pos_iff.2 hr
  have hmw : ‖w‖ = ‖z‖ / ‖rho‖ := Cmod_quot' z rho
  set m := ‖w‖ with hmdef
  set u := w.re with hudef
  have hm10 : m ≤ 1 / 10 := by
    rw [hmw, div_le_iff₀ hm]; linarith
  have hm0 : 0 ≤ m := norm_nonneg _
  have hu : |u| ≤ m := Complex.abs_re_le_norm w
  have hua := abs_le.1 hu
  have hstep : Real.exp (-(2 * u) - (2 * u) ^ 2) ≤ 1 - 2 * u :=
    exp_neg_quad_le (2 * u) (by linarith) (by linarith)
  have hsq : (2 * u) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
  have hmono : Real.exp (-4 * m ^ 2 - 2 * u) ≤ Real.exp (-(2 * u) - (2 * u) ^ 2) :=
    Real.exp_le_exp.2 (by linarith)
  have hsqb : Real.exp (-4 * m ^ 2 - 2 * u) ≤ ‖1 - w‖ ^ 2 := by
    rw [Cmod_one_minus_sq]; nlinarith
  have hhalf : Real.exp (-2 * m ^ 2 - u) ≤ ‖1 - w‖ := by
    have hsame : Real.exp (-2 * m ^ 2 - u) ^ 2 = Real.exp (-4 * m ^ 2 - 2 * u) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have he := Real.exp_pos (-2 * m ^ 2 - u)
    have hc := norm_nonneg (1 - w)
    nlinarith
  rw [Efac_mod]
  have hprod : Real.exp (-2 * m ^ 2) = Real.exp (-2 * m ^ 2 - u) * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have hgoal : -(2 * ‖z‖ ^ 2 / ‖rho‖ ^ 2) = -2 * m ^ 2 := by
    rw [hmw]; field_simp
  rw [hgoal, hprod]
  exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le

/-- `Efac_lower_far` with no hypothesis `ρ ≠ 0` (at `ρ = 0` the hypothesis forces `z = 0`). -/
theorem Efac_lower_far' (z rho : ℂ) (hfar : 10 * ‖z‖ ≤ ‖rho‖) :
    Real.exp (-(2 * ‖z‖ ^ 2 / ‖rho‖ ^ 2)) ≤ ‖Efac z rho‖ := by
  rcases eq_or_ne rho 0 with rfl | hr
  · have hz : z = 0 := norm_eq_zero.1 (by simp at hfar; linarith [norm_nonneg z])
    subst hz; simp [Efac]
  · exact Efac_lower_far z rho hr hfar

/-! ## E. NEAR: the distance bound -/

/-- `Efac_lower_near` with no hypothesis `ρ ≠ 0` (both sides are read with `0⁻¹ = 0`). -/
theorem Efac_lower_near' (z rho : ℂ) :
    ‖rho - z‖ / ‖rho‖ * Real.exp (-(‖z‖ / ‖rho‖)) ≤ ‖Efac z rho‖ := by
  rcases eq_or_ne rho 0 with rfl | hr
  · simp
  set w := z * rho⁻¹
  have hdist : ‖1 - w‖ = ‖rho - z‖ / ‖rho‖ := by
    have e : 1 - w = (rho - z) * rho⁻¹ := by simp only [w]; field_simp
    rw [e, Cmod_quot']
  have hu : -(‖z‖ / ‖rho‖) ≤ w.re := by
    have h1 := Complex.abs_re_le_norm w
    rw [Cmod_quot'] at h1
    linarith [neg_abs_le w.re]
  rw [Efac_mod, ← hdist]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu) (norm_nonneg _)

/-- ORACLE: spectral-theory/CEfacLower.v : Efac_lower_near. -/
theorem Efac_lower_near (z rho : ℂ) (_hr : rho ≠ 0) :
    ‖rho - z‖ / ‖rho‖ * Real.exp (-(‖z‖ / ‖rho‖)) ≤ ‖Efac z rho‖ :=
  Efac_lower_near' z rho

/-! ## F. Beyond Rocq: a lower bound for the whole product on a small disc -/

/-- **Minimum modulus on a small disc**: if `10‖z‖ ≤ ‖ρₙ‖` for every `n`, then
`exp(−2‖z‖² Σ' ‖ρₙ‖⁻²) ≤ ‖∏' Efac z ρₙ‖`. -/
theorem hadProd_lower {rho : ℕ → ℂ} (h : HadSeq rho) {z : ℂ}
    (hz : ∀ n, 10 * ‖z‖ ≤ ‖rho n‖) :
    Real.exp (-(2 * ‖z‖ ^ 2 * ∑' n, (‖rho n‖ ^ 2)⁻¹)) ≤ ‖hadProd rho z‖ := by
  refine ge_of_tendsto' (hadProd_tendsto h z).norm fun N => ?_
  rw [Pprod, norm_prod]
  have hpart : ∑ i ∈ range (N + 1), (‖rho i‖ ^ 2)⁻¹ ≤ ∑' n, (‖rho n‖ ^ 2)⁻¹ :=
    h.2.sum_le_tsum _ fun i _ => by positivity
  calc Real.exp (-(2 * ‖z‖ ^ 2 * ∑' n, (‖rho n‖ ^ 2)⁻¹))
      ≤ Real.exp (∑ i ∈ range (N + 1), -(2 * ‖z‖ ^ 2 / ‖rho i‖ ^ 2)) := by
        refine Real.exp_le_exp.2 ?_
        rw [sum_neg_distrib, neg_le_neg_iff]
        simp_rw [div_eq_mul_inv]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = ∏ i ∈ range (N + 1), Real.exp (-(2 * ‖z‖ ^ 2 / ‖rho i‖ ^ 2)) := Real.exp_sum _ _
    _ ≤ ∏ i ∈ range (N + 1), ‖Efac z (rho i)‖ :=
        prod_le_prod (fun i _ => (Real.exp_pos _).le)
          fun i _ => Efac_lower_far' z (rho i) (hz i)

/-- Consequently the product has no zero on the disc `10‖z‖ ≤ infₙ ‖ρₙ‖`. -/
theorem hadProd_ne_zero_of_small {rho : ℕ → ℂ} (h : HadSeq rho) {z : ℂ}
    (hz : ∀ n, 10 * ‖z‖ ≤ ‖rho n‖) : hadProd rho z ≠ 0 := fun h0 => by
  have := hadProd_lower h hz
  rw [h0, norm_zero] at this
  exact (Real.exp_pos _).not_ge this

end TDLean.Spectral.CEfacLower
