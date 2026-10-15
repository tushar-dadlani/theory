/-
  TDLean.Spectral.ThetaDeriv2

  ORACLE: spectral-theory/ThetaDeriv2.v

  WHAT THE ROCQ FILE PROVES. `Ψ' = DPsi` (`ThetaDeriv.DPsi`) is Lipschitz on `[1/2, ∞)`:
    `|DPsi y − DPsi z| ≤ Md2 · |y − z|`,   `Md2 = 64 / (1 − e^{−π/4})`   (`DPsi_lipschitz`).
  Route: the twice-differentiated terms `d2theta_term t n = π² k⁴ e^{−πk²t}` (`k = n + 1`) are
  nonnegative with partial sums `≤ Md2` for `t ≥ 1/2` (`d2theta_term_nonneg`,
  `d2theta_partial_nonneg`, `d2theta_partial_bound`, from `dtheta2_term_bound`), they are minus
  the derivative of the once-differentiated partials (`dtheta_partial_deriv`), so each partial
  is `Md2`-Lipschitz by the mean value theorem (`dtheta_partial_lip`), and the `N`-free
  constant passes to the limit (`DPsi_spec`). Helpers `Md2_nonneg`, `abs_le_inv`.
  All 8 Rocq results and the definitions `d2theta_term`, `d2theta_partial`, `Md2` are ported
  with their names.

  TRANSCRIPTION. `sum_f_R0 f N` is `∑ i ∈ range (N + 1), f i`; `derivable_pt_lim` is
  `HasDerivAt`; `INR (S n)` is `((n + 1 : ℕ) : ℝ)`; `Rabs` is `|·|`; `qd = e^{−π/4}`.
  The Lean proof of `dtheta_partial_lip` uses mathlib's mean value inequality
  (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) in place of Rocq's `MVT_cor2`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `DPsi_lipschitzOnWith`: `LipschitzOnWith Md2 DPsi (Ici (1/2))`.
  * `hasDerivAt_DPsi`: for `t > 1/2`, `DPsi` is differentiable with derivative
    `∑' n, d2theta_term t n` (`hasDerivAt_tsum_of_isPreconnected`); so (`hasDerivAt_deriv_Psi`)
    `Ψ'' (t) = Σ π² k⁴ e^{−πk²t}` for `Ψ = RiemannPsi.Psi`. Rocq deliberately avoids summing
    this series; in Lean it is a short M-test with the same majorant `64 qⁿ`.

  FINDINGS. All true as stated, none vacuous; `Md2_nonneg` is in fact strict. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThetaDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Spectral.ThetaDeriv2

open Real Filter Topology Finset Set
open TDLean.Spectral.ThetaDeriv (dtheta_term dtheta_partial qd qd_bounds DPsi DPsi_spec neg_DPsi)

/-- ORACLE (definition): spectral-theory/ThetaDeriv2.v : d2theta_term.
`π² k⁴ e^{−πk²t}`, `k = n + 1`. -/
noncomputable def d2theta_term (t : ℝ) (n : ℕ) : ℝ :=
  π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * t))

/-- ORACLE (definition): spectral-theory/ThetaDeriv2.v : d2theta_partial. -/
noncomputable def d2theta_partial (t : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), d2theta_term t i

/-- ORACLE (definition): spectral-theory/ThetaDeriv2.v : Md2. `64 / (1 − e^{−π/4})`. -/
noncomputable def Md2 : ℝ := 64 / (1 - qd)

theorem Md2_pos : 0 < Md2 := div_pos (by norm_num) (by linarith [qd_bounds.2])

/-- ORACLE: spectral-theory/ThetaDeriv2.v : Md2_nonneg. -/
theorem Md2_nonneg : 0 ≤ Md2 := Md2_pos.le

/-- ORACLE: spectral-theory/ThetaDeriv2.v : d2theta_term_nonneg. -/
theorem d2theta_term_nonneg (t : ℝ) (n : ℕ) : 0 ≤ d2theta_term t n := by
  unfold d2theta_term; positivity

/-- ORACLE: spectral-theory/ThetaDeriv2.v : d2theta_partial_nonneg. -/
theorem d2theta_partial_nonneg (t : ℝ) (N : ℕ) : 0 ≤ d2theta_partial t N :=
  sum_nonneg fun i _ => d2theta_term_nonneg t i

theorem d2theta_term_le (t : ℝ) (ht : 2⁻¹ ≤ t) (n : ℕ) : d2theta_term t n ≤ 64 * qd ^ n :=
  ThetaDerivMajorant.dtheta2_term_bound t n ht

/-- ORACLE: spectral-theory/ThetaDeriv2.v : d2theta_partial_bound. `Σ_{n≤N} ≤ Md2`, `t ≥ 1/2`. -/
theorem d2theta_partial_bound (t : ℝ) (N : ℕ) (Ht : 2⁻¹ ≤ t) : d2theta_partial t N ≤ Md2 := by
  obtain ⟨hq0, hq1⟩ := qd_bounds
  calc d2theta_partial t N ≤ ∑ k ∈ range (N + 1), 64 * qd ^ k :=
        sum_le_sum fun i _ => d2theta_term_le t Ht i
    _ = 64 * ∑ k ∈ range (N + 1), qd ^ k := (mul_sum _ _ _).symm
    _ ≤ 64 * (1 - qd)⁻¹ :=
        mul_le_mul_of_nonneg_left (JacobiTheta.geom_partial_bound qd N hq0.le hq1) (by norm_num)
    _ = Md2 := by rw [Md2, div_eq_mul_inv]

theorem dtheta_term_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun u => dtheta_term u k) (-d2theta_term x k) x := by
  have h := (ThetaDeriv.dexp_lin (π * ((k + 1 : ℕ) : ℝ) ^ 2) x).const_mul
    (π * ((k + 1 : ℕ) : ℝ) ^ 2)
  convert h using 1
  simp only [d2theta_term]; ring

/-- ORACLE: spectral-theory/ThetaDeriv2.v : dtheta_partial_deriv.
`d/dx dtheta_partial x N = −d2theta_partial x N`. -/
theorem dtheta_partial_deriv (N : ℕ) (x : ℝ) :
    HasDerivAt (fun u => dtheta_partial u N) (-d2theta_partial x N) x := by
  have h := ThetaDeriv.deriv_sum (fun k u => dtheta_term u k) (fun k u => -d2theta_term u k) N x
    (fun k => dtheta_term_deriv k x)
  rw [ThetaDeriv.sum_f_R0_opp] at h
  exact h

/-- ORACLE: spectral-theory/ThetaDeriv2.v : abs_le_inv. -/
theorem abs_le_inv (x a : ℝ) (H : |x| ≤ a) : -a ≤ x ∧ x ≤ a := abs_le.1 H

/-- ORACLE: spectral-theory/ThetaDeriv2.v : dtheta_partial_lip.
Each partial is `Md2`-Lipschitz on `[1/2, ∞)`, uniformly in `N`. -/
theorem dtheta_partial_lip (N : ℕ) (y z : ℝ) (Hy : 2⁻¹ ≤ y) (Hz : 2⁻¹ ≤ z) :
    |dtheta_partial y N - dtheta_partial z N| ≤ Md2 * |y - z| := by
  have h := (convex_Ici (2⁻¹ : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => dtheta_partial u N) (f' := fun u => -d2theta_partial u N) (C := Md2)
    (fun x _ => (dtheta_partial_deriv N x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (d2theta_partial_nonneg x N)]
      exact d2theta_partial_bound x N hx) (mem_Ici.2 Hz) (mem_Ici.2 Hy)
  simpa only [Real.norm_eq_abs] using h

/-- ORACLE: spectral-theory/ThetaDeriv2.v : DPsi_lipschitz.
`|DPsi y − DPsi z| ≤ Md2 · |y − z|` for `y, z ≥ 1/2`. -/
theorem DPsi_lipschitz (y z : ℝ) (Hy : 2⁻¹ ≤ y) (Hz : 2⁻¹ ≤ z) :
    |DPsi y - DPsi z| ≤ Md2 * |y - z| := by
  have hcv := ((DPsi_spec y Hy).sub (DPsi_spec z Hz)).abs
  have e : |-DPsi y - -DPsi z| = |DPsi y - DPsi z| := by
    rw [show -DPsi y - -DPsi z = -(DPsi y - DPsi z) by ring, abs_neg]
  rw [← e]
  exact le_of_tendsto' hcv fun N => dtheta_partial_lip N y z Hy Hz

/-- `DPsi_lipschitz` as mathlib's `LipschitzOnWith` on `[1/2, ∞)`. -/
theorem DPsi_lipschitzOnWith : LipschitzOnWith (Real.toNNReal Md2) DPsi (Ici 2⁻¹) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ Md2_nonneg]
  exact DPsi_lipschitz y z hy hz

/-- **`Ψ'` is differentiable on `(1/2, ∞)`**, with `DPsi' (t) = Σ π² k⁴ e^{−πk²t}`. -/
theorem hasDerivAt_DPsi (t : ℝ) (ht : 2⁻¹ < t) :
    HasDerivAt DPsi (∑' n, d2theta_term t n) t := by
  have hsum : Summable fun n : ℕ => 64 * qd ^ n :=
    (summable_geometric_of_lt_one qd_bounds.1.le qd_bounds.2).mul_left 64
  have hS := hasDerivAt_tsum_of_isPreconnected (g := fun n u => dtheta_term u n)
    (g' := fun n u => -d2theta_term u n) (t := Ioi 2⁻¹) (y₀ := t) hsum isOpen_Ioi
    isPreconnected_Ioi (fun n y _ => dtheta_term_deriv n y)
    (fun n y hy => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (d2theta_term_nonneg y n)]
      exact d2theta_term_le y (le_of_lt hy) n)
    ht (ThetaDeriv.summable_dtheta t ht.le) ht
  rw [tsum_neg] at hS
  have hev : (fun u => -∑' n, dtheta_term u n) =ᶠ[𝓝 t] DPsi := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [← neg_DPsi u (le_of_lt hu), neg_neg]
  simpa using hS.neg.congr_of_eventuallyEq hev.symm

/-- **The second derivative of `Ψ`**: for `t > 1/2`,
`(Ψ')'(t) = Σ_{k ≥ 1} π² k⁴ e^{−πk²t}`, `Ψ = RiemannPsi.Psi`. -/
theorem hasDerivAt_deriv_Psi (t : ℝ) (ht : 2⁻¹ < t) :
    HasDerivAt (deriv RiemannPsi.Psi) (∑' n, d2theta_term t n) t := by
  refine (hasDerivAt_DPsi t ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact ThetaDeriv.deriv_Psi u hu

end TDLean.Spectral.ThetaDeriv2
