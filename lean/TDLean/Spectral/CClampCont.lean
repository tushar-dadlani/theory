/-
  TDLean.Spectral.CClampCont

  ORACLE: spectral-theory/CClampCont.v

  What the Rocq file proves. For the radial clamp `clampw R w₀` of `CCauchyAnalytic`
  (`w ↦ w` if `‖w‖ ≤ ρ`, else `ρ w/‖w‖`, with `ρ = (‖w₀‖ + R)/2`) and `0 < R`:
  * two scalar reassociations (`cscale_sub`, `cscale_diff2`), the real identity
    `|ρ/a − ρ/b| · a = ρ/b · |a − b|` (`clamp_term1_eq`) and the reverse triangle inequality
    `| ‖w₁‖ − ‖w₂‖ | ≤ ‖w₁ − w₂‖` (`abs_Cmod_diff`);
  * `clampw_lipschitz`: `‖clampw w₁ − clampw w₂‖ ≤ 2 ‖w₁ − w₂‖`;
  * `clampw_ptcont`: the ε-δ continuity of `clampw` at every point.

  mathlib identifications. `abs_Cmod_diff` is `abs_norm_sub_norm_le`; `clampw_ptcont` is
  `Metric.continuous_iff` applied to `Continuous (clampw R w₀)` (`continuous_clampw`), which
  follows from `LipschitzWith`.

  Findings. All true as stated, but the constant 2 is not sharp: the radial clamp is the
  metric projection onto the closed disc of radius `ρ`, which is 1-Lipschitz
  (`clampw_lipschitzWith_one : LipschitzWith 1 (clampw R w₀)`; proved here from the inner
  product, `retract_sq_le`, covering both-outside, mixed and both-inside cases). The Rocq
  file's factor 2 comes from the triangle inequality in the mixed and outside cases.
  The clamp itself is unnecessary in Lean (`CCauchyAnalytic.cauchy_integral_holo_noclamp`).
  Axioms: Rocq "standard classical Reals"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyAnalytic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace TDLean.Spectral.CClampCont

open Complex TDLean.Spectral.CCauchyAnalytic

/-- ORACLE: spectral-theory/CClampCont.v : cscale_sub. -/
theorem cscale_sub (r : ℝ) (w : ℂ) : w - (r : ℂ) * w = ((1 - r : ℝ) : ℂ) * w := by
  push_cast; ring

/-- ORACLE: spectral-theory/CClampCont.v : cscale_diff2. -/
theorem cscale_diff2 (r1 r2 : ℝ) (w1 w2 : ℂ) :
    (r1 : ℂ) * w1 - (r2 : ℂ) * w2 = ((r1 - r2 : ℝ) : ℂ) * w1 + (r2 : ℂ) * (w1 - w2) := by
  push_cast; ring

/-- ORACLE: spectral-theory/CClampCont.v : clamp_term1_eq. -/
theorem clamp_term1_eq (rho a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ rho) :
    |rho / a - rho / b| * a = rho / b * |a - b| := by
  have e : rho / a - rho / b = -(rho / (a * b)) * (a - b) := by field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ rho / (a * b))]
  field_simp

/-- ORACLE: spectral-theory/CClampCont.v : abs_Cmod_diff. -/
theorem abs_Cmod_diff (w1 w2 : ℂ) : |‖w1‖ - ‖w2‖| ≤ ‖w1 - w2‖ := abs_norm_sub_norm_le w1 w2

/-! ## The radial retraction is 1-Lipschitz -/

/-- The clamp as a real scalar multiple: `clampw w = (ρ/‖w‖) • w` outside the disc. -/
theorem clampw_eq (Rr : ℝ) (w0 w : ℂ) :
    clampw Rr w0 w = if ‖w‖ ≤ rho Rr w0 then w else (rho Rr w0 / ‖w‖) • w := by
  unfold clampw; split_ifs <;> simp [Complex.real_smul]

/-- The mixed case: `x` inside, `y` outside the disc of radius `ρ`. -/
theorem retract_mixed (ρ : ℝ) (x y : ℂ) (hx : ‖x‖ ≤ ρ) (hy : ρ < ‖y‖) :
    ‖x - (ρ / ‖y‖) • y‖ ≤ ‖x - y‖ := by
  have hb : 0 < ‖y‖ := lt_of_le_of_lt (le_trans (norm_nonneg x) hx) hy
  set b := ‖y‖
  set c := ρ / b
  have hcb : c * b = ρ := by simp only [c]; field_simp
  have hc0 : 0 ≤ c := by have := (norm_nonneg x).trans hx; positivity
  have hc1 : c < 1 := by rw [div_lt_one hb]; exact hy
  set s := inner ℝ x y
  have hs : s ≤ ‖x‖ * b := real_inner_le_norm x y
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hi : inner ℝ x (c • y) = c * s := real_inner_smul_right x y c
  have hn : ‖c • y‖ = c * b := by
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  rw [norm_sub_sq_real, norm_sub_sq_real, hi, hn]
  have hxb : ‖x‖ * b ≤ c * b * b := by rw [hcb]; exact mul_le_mul_of_nonneg_right hx hb.le
  nlinarith [mul_le_mul_of_nonneg_left (hs.trans hxb) (by linarith : (0:ℝ) ≤ 1 - c),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 - c) (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - c)
      (mul_nonneg hb.le hb.le))]

/-- The both-outside case. -/
theorem retract_out (ρ : ℝ) (hρ : 0 ≤ ρ) (x y : ℂ) (hx : ρ < ‖x‖) (hy : ρ < ‖y‖) :
    ‖(ρ / ‖x‖) • x - (ρ / ‖y‖) • y‖ ≤ ‖x - y‖ := by
  have ha : 0 < ‖x‖ := lt_of_le_of_lt hρ hx
  have hb : 0 < ‖y‖ := lt_of_le_of_lt hρ hy
  set a := ‖x‖
  set b := ‖y‖
  set s := inner ℝ x y
  have hs : s ≤ a * b := real_inner_le_norm x y
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hi : inner ℝ ((ρ / a) • x) ((ρ / b) • y) = ρ / a * (ρ / b * s) := by
    rw [← real_inner_smul_right x y (ρ / b)]; exact real_inner_smul_left x _ (ρ / a)
  have hn1 : ‖(ρ / a) • x‖ = ρ / a * a := by
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hn2 : ‖(ρ / b) • y‖ = ρ / b * b := by
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [norm_sub_sq_real, norm_sub_sq_real, hi, hn1, hn2]
  have e1 : ρ / a * a = ρ := by field_simp
  have e2 : ρ / b * b = ρ := by field_simp
  have hcd : ρ / a * (ρ / b) ≤ 1 := by
    rw [div_mul_div_comm, div_le_one (by positivity)]
    exact mul_le_mul hx.le hy.le hρ ha.le
  have key : ρ / a * (ρ / b) * s ≥ ρ / a * (ρ / b) * (a * b) - (a * b - s) := by
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hs) (sub_nonneg.2 hcd)]
  have e3 : ρ / a * (ρ / b) * (a * b) = ρ * ρ := by field_simp
  nlinarith [sq_nonneg (a - b), e1, e2]

/-- The radial retraction onto the closed disc of radius `ρ ≥ 0` is 1-Lipschitz. -/
theorem retract_sq_le (ρ : ℝ) (hρ : 0 ≤ ρ) (x y : ℂ) :
    ‖(if ‖x‖ ≤ ρ then x else (ρ / ‖x‖) • x) - (if ‖y‖ ≤ ρ then y else (ρ / ‖y‖) • y)‖ ≤
      ‖x - y‖ := by
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact retract_mixed ρ x y h1 (lt_of_not_ge h2)
  · rw [norm_sub_rev, norm_sub_rev x]; exact retract_mixed ρ y x h2 (lt_of_not_ge h1)
  · exact retract_out ρ hρ x y (lt_of_not_ge h1) (lt_of_not_ge h2)

/-- Sharper than Rocq: the clamp is 1-Lipschitz. -/
theorem clampw_dist_le (Rr : ℝ) (w0 : ℂ) (HR : 0 < Rr) (w1 w2 : ℂ) :
    ‖clampw Rr w0 w1 - clampw Rr w0 w2‖ ≤ ‖w1 - w2‖ := by
  rw [clampw_eq, clampw_eq]; exact retract_sq_le _ (rho_pos HR).le w1 w2

/-- Sharper than Rocq: `LipschitzWith 1 (clampw R w₀)`. -/
theorem clampw_lipschitzWith_one (Rr : ℝ) (w0 : ℂ) (HR : 0 < Rr) :
    LipschitzWith 1 (clampw Rr w0) :=
  LipschitzWith.of_dist_le_mul fun w1 w2 => by
    simpa [dist_eq_norm] using clampw_dist_le Rr w0 HR w1 w2

/-- ORACLE: spectral-theory/CClampCont.v : clampw_lipschitz. The clamp is 2-Lipschitz (the
sharp constant is 1, `clampw_dist_le`). -/
theorem clampw_lipschitz (Rr : ℝ) (w0 w1 w2 : ℂ) (HR : 0 < Rr) :
    ‖clampw Rr w0 w1 - clampw Rr w0 w2‖ ≤ 2 * ‖w1 - w2‖ := by
  have := clampw_dist_le Rr w0 HR w1 w2
  linarith [norm_nonneg (w1 - w2)]

/-- The clamp is continuous. -/
theorem continuous_clampw (Rr : ℝ) (w0 : ℂ) (HR : 0 < Rr) : Continuous (clampw Rr w0) :=
  (clampw_lipschitzWith_one Rr w0 HR).continuous

/-- ORACLE: spectral-theory/CClampCont.v : clampw_ptcont. -/
theorem clampw_ptcont (Rr : ℝ) (w0 : ℂ) (HR : 0 < Rr) (w2 : ℂ) (e : ℝ) (he : 0 < e) :
    ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del → ‖clampw Rr w0 w - clampw Rr w0 w2‖ < e :=
  ⟨e / 2, by positivity, fun w hw => by
    have := clampw_lipschitz Rr w0 w w2 HR
    linarith⟩

end TDLean.Spectral.CClampCont
