/-
  TDLean.Spectral.CCutoff

  ORACLE: spectral-theory/CCutoff.v

  What the Rocq file proves.
  * Local extensionality of the complex derivative: if `F = G` on a ball around `z` and `G`
    has derivative `d` at `z`, so does `F` (`is_Cderiv_ext_local`).
  * `max c a = (c + a + |a - c|)/2`, `min c a = (c + a - |a - c|)/2`, and `max c ·`, `min c ·`
    are 1-Lipschitz (`Rmax_formula`, `Rmin_formula`, `Rmax_nonexp`, `Rmin_nonexp`).
  * The radial cutoff `psi r1 rc x = max 0 (min 1 ((rc - x)/(rc - r1)))` takes values in
    `[0, 1]`, is `1` for `x ≤ r1` and `0` for `x ≥ rc` (when `r1 < rc`), and satisfies
    `|psi x - psi y| ≤ (rc - r1)⁻¹ |x - y|` (`psi_bounds`, `psi_one`, `psi_zero`, `psi_lip`).

  mathlib identification. `is_Cderiv ↔ HasDerivAt` (`Holomorphic.is_Cderiv_iff_hasDerivAt`);
  local extensionality is `HasDerivAt.congr_of_eventuallyEq` with `Metric.ball_mem_nhds`.
  `Rmax`, `Rmin` are `max`, `min` on `ℝ` (the formulas are proved by cases);
  `Rmax_nonexp` is `abs_max_sub_max_le_abs`. `psi_lip` is upgraded to mathlib's
  `LipschitzWith` (`psi_lipschitzWith`).

  Findings. `psi_bounds` needs no hypothesis (true for all `r1, rc`, including `r1 = rc`,
  where Rocq's `/ 0 = 0` makes the ratio `0`). No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Holomorphic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace TDLean.Spectral.CCutoff

open Filter Topology

/-- ORACLE: spectral-theory/CCutoff.v : is_Cderiv_ext_local.
Stated over `HasDerivAt` (`Holomorphic.is_Cderiv_iff_hasDerivAt`). -/
theorem is_Cderiv_ext_local {F G : ℂ → ℂ} {z d : ℂ} {r : ℝ} (hr : 0 < r)
    (heq : ∀ w, ‖w - z‖ < r → F w = G w) (hG : HasDerivAt G d z) : HasDerivAt F d z := by
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact heq w (by simpa [dist_eq_norm] using hw)

/-- ORACLE: spectral-theory/CCutoff.v : Rmax_formula. -/
theorem Rmax_formula (c a : ℝ) : max c a = (c + a + |a - c|) / 2 := by
  rcases le_total c a with h | h
  · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring

/-- ORACLE: spectral-theory/CCutoff.v : Rmin_formula. -/
theorem Rmin_formula (c a : ℝ) : min c a = (c + a - |a - c|) / 2 := by
  rcases le_total c a with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring

/-- ORACLE: spectral-theory/CCutoff.v : Rmax_nonexp. -/
theorem Rmax_nonexp (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  simpa only [max_comm c] using abs_max_sub_max_le_abs a b c

/-- ORACLE: spectral-theory/CCutoff.v : Rmin_nonexp. -/
theorem Rmin_nonexp (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  constructor <;>
    rcases le_total c a with h1 | h1 <;> rcases le_total c b with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    cases abs_cases (a - b) <;> linarith

/-- The radial cutoff. -/
noncomputable def psi (r1 rc x : ℝ) : ℝ := max 0 (min 1 ((rc - x) / (rc - r1)))

/-- ORACLE: spectral-theory/CCutoff.v : psi_bounds. -/
theorem psi_bounds (r1 rc x : ℝ) : 0 ≤ psi r1 rc x ∧ psi r1 rc x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- ORACLE: spectral-theory/CCutoff.v : psi_one. -/
theorem psi_one {r1 rc x : ℝ} (hlt : r1 < rc) (hx : x ≤ r1) : psi r1 rc x = 1 := by
  have h1 : 1 ≤ (rc - x) / (rc - r1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [psi, min_eq_left h1, max_eq_right zero_le_one]

/-- ORACLE: spectral-theory/CCutoff.v : psi_zero. -/
theorem psi_zero {r1 rc x : ℝ} (hlt : r1 < rc) (hx : rc ≤ x) : psi r1 rc x = 0 := by
  have h0 : (rc - x) / (rc - r1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)
  rw [psi, min_eq_right (h0.trans zero_le_one), max_eq_left h0]

/-- ORACLE: spectral-theory/CCutoff.v : psi_lip. -/
theorem psi_lip {r1 rc : ℝ} (x y : ℝ) (hlt : r1 < rc) :
    |psi r1 rc x - psi r1 rc y| ≤ (rc - r1)⁻¹ * |x - y| := by
  have hpos : 0 < rc - r1 := by linarith
  refine (Rmax_nonexp _ _ _).trans ((Rmin_nonexp _ _ _).trans (le_of_eq ?_))
  rw [show (rc - x) / (rc - r1) - (rc - y) / (rc - r1) = (rc - r1)⁻¹ * (y - x) by
    field_simp; ring, abs_mul, abs_of_pos (inv_pos.2 hpos), abs_sub_comm]

/-- `psi_lip` as mathlib's `LipschitzWith`, constant `(rc - r1)⁻¹`. -/
theorem psi_lipschitzWith {r1 rc : ℝ} (hlt : r1 < rc) :
    LipschitzWith (Real.toNNReal (rc - r1)⁻¹) (psi r1 rc) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))]
  exact psi_lip x y hlt

end TDLean.Spectral.CCutoff
