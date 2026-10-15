/-
  TDLean.Spectral.ThetaDerivMajorant

  ORACLE: spectral-theory/ThetaDerivMajorant.v

  WHAT IS PROVED. All 12 Rocq results: the Weierstrass majorants for the termwise derivatives
  of `ψ(u) = Σ_{n≥1} e^{−πn²u}`. With `k = n + 1` and `q = e^{−π/4}`:
  * `v_exp_neg_v`: `v e^{−v} ≤ 1`;
  * `dtheta_term_bound`: `π k² e^{−πk²u} ≤ 4 qⁿ` (`u ≥ 1/2`), by spending half the exponential
    on the growing factor; `exp_half_geo`: the other half `e^{−πk²u/2} ≤ qⁿ`;
  * `dtheta2_term_bound`: `π² k⁴ e^{−πk²u} ≤ 64 qⁿ` (`u ≥ 1/2`, quarter split, squared);
  * `xterm_bound`, `xterm2_bound` (x-space, `u ≥ 1`): `πk²u e^{−πk²u} ≤ 2qⁿ` and
    `((πk²u)² + πk²u) e^{−πk²u} ≤ 18 qⁿ`;
  * the sharp forms: `vexp_antitone` (`w e^{−cw} ≤ v e^{−cv}` for `1 ≤ cv ≤ cw`), every term
    is largest at `u = 1` (`xterm_at1`, `xterm2_at1`), and past `k = 3` the tail is geometric
    with ratio `e^{−π}` (`sharp_tail1`, `sharp_tail2`); `dtheta_ratio_lt1`: `q < 1`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). The file's stated purpose, done:
  `hasDerivAt_Psi`: for `u > 1/2`, `ψ'(u) = −Σ' π k² e^{−πk²u}`, by mathlib's
  `hasDerivAt_tsum_of_isPreconnected` (the M-test for derivatives) with `dtheta_term_bound` as
  the majorant (`summable_majorant`), on the open half-line `(1/2, ∞)`.

  FINDINGS. All true as stated, none vacuous. `v_exp_neg_v` holds for every real `v` (the
  hypothesis `0 ≤ v` is unused: for `v < 0` the left side is negative). The constants are
  as stated, not sharp (the Rocq comments say so themselves).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ExpEnclosure
import TDLean.Spectral.ThetaTailBounds
import TDLean.Spectral.CertifiedPi
import Mathlib.Analysis.Calculus.SmoothSeries

namespace TDLean.Spectral.ThetaDerivMajorant

open Real Filter Topology Set

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : v_exp_neg_v.
`v e^{−v} ≤ 1` (the hypothesis `0 ≤ v` is not needed). -/
theorem v_exp_neg_v (v : ℝ) (_hv : 0 ≤ v) : v * Real.exp (-v) ≤ 1 := by
  have h1 := Real.add_one_le_exp v
  have hpos := Real.exp_pos v
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  linarith

/-- `k = n + 1 ≥ 1` and `k ≤ k²`. -/
theorem k_facts (n : ℕ) : 1 ≤ ((n + 1 : ℕ) : ℝ) ∧ ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have h : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact ⟨h, by nlinarith⟩

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : exp_half_geo.
`e^{−πk²u/2} ≤ (e^{−π/4})ⁿ` for `u ≥ 1/2`. -/
theorem exp_half_geo (u : ℝ) (n : ℕ) (hu : 2⁻¹ ≤ u) :
    Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u / 2)) ≤ Real.exp (-(π / 4)) ^ n := by
  obtain ⟨hk1, hk2⟩ := k_facts n
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hk : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have hpi := Real.pi_pos
  have h1 : ((n : ℝ) + 1) / 4 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * u / 2 := by
    rw [← hk]; nlinarith
  have h2 : (n : ℝ) / 4 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * u / 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hpi.le
  have e1 : π * ((n : ℝ) / 4) = -((n : ℝ) * -(π / 4)) := by ring
  have e2 : π * (((n + 1 : ℕ) : ℝ) ^ 2 * u / 2) = π * ((n + 1 : ℕ) : ℝ) ^ 2 * u / 2 := by ring
  linarith

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : dtheta_term_bound.
`π k² e^{−πk²u} ≤ 4 (e^{−π/4})ⁿ` for `u ≥ 1/2`. -/
theorem dtheta_term_bound (u : ℝ) (n : ℕ) (hu : 2⁻¹ ≤ u) :
    π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))
      ≤ 4 * Real.exp (-(π / 4)) ^ n := by
  have hgeo := exp_half_geo u n hu
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 0 < a := by have := (k_facts n).1; positivity
  set E := Real.exp (-(a * u / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hv : a * u / 2 * E ≤ 1 := v_exp_neg_v _ (by positivity)
  have hsplit : Real.exp (-(a * u)) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  have hkey : a * E ≤ 4 := by nlinarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul hkey hgeo hE0.le (by norm_num)

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : dtheta2_term_bound.
`π² k⁴ e^{−πk²u} ≤ 64 (e^{−π/4})ⁿ` for `u ≥ 1/2`. -/
theorem dtheta2_term_bound (u : ℝ) (n : ℕ) (hu : 2⁻¹ ≤ u) :
    π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))
      ≤ 64 * Real.exp (-(π / 4)) ^ n := by
  have hgeo := exp_half_geo u n hu
  have hsq4 : π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 = (π * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
  rw [hsq4]
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 0 < a := by have := (k_facts n).1; positivity
  set E := Real.exp (-(a * u / 2)) with hE
  set F := Real.exp (-(a * u / 4)) with hF
  have hE0 : 0 < E := Real.exp_pos _
  have hF0 : 0 < F := Real.exp_pos _
  have hv : a * u / 4 * F ≤ 1 := v_exp_neg_v _ (by positivity)
  have hEF : E = F * F := by rw [hE, hF, ← Real.exp_add]; ring_nf
  have hsplit : Real.exp (-(a * u)) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  have haF : a * F ≤ 8 := by nlinarith
  have haF0 : 0 ≤ a * F := by positivity
  have hkey : a ^ 2 * E ≤ 64 := by rw [hEF]; nlinarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul hkey hgeo hE0.le (by norm_num)

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : xterm_bound.
`πk²u e^{−πk²u} ≤ 2 (e^{−π/4})ⁿ` for `u ≥ 1`. -/
theorem xterm_bound (u : ℝ) (n : ℕ) (hu : 1 ≤ u) :
    π * ((n + 1 : ℕ) : ℝ) ^ 2 * u * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))
      ≤ 2 * Real.exp (-(π / 4)) ^ n := by
  have hgeo := exp_half_geo u n (by linarith)
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 0 < a := by have := (k_facts n).1; positivity
  set E := Real.exp (-(a * u / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hv : a * u / 2 * E ≤ 1 := v_exp_neg_v _ (by positivity)
  have hsplit : Real.exp (-(a * u)) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  have hkey : a * u * E ≤ 2 := by linarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul hkey hgeo hE0.le (by norm_num)

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : xterm2_bound.
`((πk²u)² + πk²u) e^{−πk²u} ≤ 18 (e^{−π/4})ⁿ` for `u ≥ 1`. -/
theorem xterm2_bound (u : ℝ) (n : ℕ) (hu : 1 ≤ u) :
    ((π * ((n + 1 : ℕ) : ℝ) ^ 2 * u) ^ 2 + π * ((n + 1 : ℕ) : ℝ) ^ 2 * u)
      * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u)) ≤ 18 * Real.exp (-(π / 4)) ^ n := by
  have hgeo := exp_half_geo u n (by linarith)
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 0 < a := by have := (k_facts n).1; positivity
  set E := Real.exp (-(a * u / 2)) with hE
  set F := Real.exp (-(a * u / 4)) with hF
  have hE0 : 0 < E := Real.exp_pos _
  have hF0 : 0 < F := Real.exp_pos _
  have hv2 : a * u / 2 * E ≤ 1 := v_exp_neg_v _ (by positivity)
  have hv4 : a * u / 4 * F ≤ 1 := v_exp_neg_v _ (by positivity)
  have hEF : E = F * F := by rw [hE, hF, ← Real.exp_add]; ring_nf
  have hsplit : Real.exp (-(a * u)) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  have hauF : a * u * F ≤ 4 := by linarith
  have hauF0 : 0 ≤ a * u * F := by positivity
  have hquad : (a * u) ^ 2 * E ≤ 16 := by rw [hEF]; nlinarith
  have hlin : a * u * E ≤ 2 := by linarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul (by nlinarith) hgeo hE0.le (by norm_num)

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : vexp_antitone.
`w e^{−cw} ≤ v e^{−cv}` once `1 ≤ cv` and `v ≤ w` (`c > 0`). -/
theorem vexp_antitone (c v w : ℝ) (hc : 0 < c) (hcv : 1 ≤ c * v) (hvw : v ≤ w) :
    w * Real.exp (-(c * w)) ≤ v * Real.exp (-(c * v)) := by
  have hv : 0 < v := by
    by_contra h; push_neg at h; nlinarith
  have H1 : w ≤ v * (1 + c * (w - v)) := by nlinarith
  have H2 : 1 + c * (w - v) ≤ Real.exp (c * (w - v)) := by
    linarith [Real.add_one_le_exp (c * (w - v))]
  have H3 : w ≤ v * Real.exp (c * (w - v)) := H1.trans (mul_le_mul_of_nonneg_left H2 hv.le)
  have E2 : Real.exp (c * (w - v)) * Real.exp (-(c * w)) = Real.exp (-(c * v)) := by
    rw [← Real.exp_add]; ring_nf
  calc w * Real.exp (-(c * w)) ≤ v * Real.exp (c * (w - v)) * Real.exp (-(c * w)) :=
        mul_le_mul_of_nonneg_right H3 (Real.exp_pos _).le
    _ = v * Real.exp (-(c * v)) := by rw [mul_assoc, E2]

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : xterm_at1.
Every first-order x-space term is largest at `u = 1`. -/
theorem xterm_at1 (u : ℝ) (n : ℕ) (hu : 1 ≤ u) :
    π * ((n + 1 : ℕ) : ℝ) ^ 2 * u * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))
      ≤ π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨hk1, hk2⟩ := k_facts n
  have hpi := Real.pi_gt_three
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 1 ≤ a := by nlinarith
  have H := vexp_antitone 1 a (a * u) one_pos (by linarith) (by nlinarith)
  simpa only [one_mul] using H

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : xterm2_at1.
Every second-order x-space term is largest at `u = 1`. -/
theorem xterm2_at1 (u : ℝ) (n : ℕ) (hu : 1 ≤ u) :
    (π * ((n + 1 : ℕ) : ℝ) ^ 2 * u) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))
      ≤ (π * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨hk1, hk2⟩ := k_facts n
  have hpi := Real.pi_gt_three
  set a := π * ((n + 1 : ℕ) : ℝ) ^ 2 with ha_def
  have ha : 2 ≤ a := by nlinarith
  have H := vexp_antitone 2⁻¹ a (a * u) (by norm_num) (by linarith) (by nlinarith)
  have Hl : 0 ≤ a * u * Real.exp (-(2⁻¹ * (a * u))) := by
    have := Real.exp_pos (-(2⁻¹ * (a * u))); positivity
  have Hsq := pow_le_pow_left₀ Hl H 2
  have sq_e : ∀ x : ℝ, Real.exp (-(2⁻¹ * x)) ^ 2 = Real.exp (-x) := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : (a * u * Real.exp (-(2⁻¹ * (a * u)))) ^ 2 = (a * u) ^ 2 * Real.exp (-(a * u)) := by
    rw [mul_pow, sq_e]
  have e2 : (a * Real.exp (-(2⁻¹ * a))) ^ 2 = a ^ 2 * Real.exp (-a) := by rw [mul_pow, sq_e]
  rw [e1, e2] at Hsq
  exact Hsq

/-- `e^{−a/2} ≤ e^{−9π/2} (e^{−π})^j` for `a = π (j+3)²`. -/
theorem sharp_geo (j : ℕ) :
    Real.exp (-(π * ((j : ℝ) + 3) ^ 2 / 2)) ≤ Real.exp (-(9 * π / 2)) * Real.exp (-π) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpi := Real.pi_pos
  nlinarith [mul_nonneg hpi.le (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ 2 + 4 * j)]

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : sharp_tail1.
`π(j+3)² e^{−π(j+3)²} ≤ 2 e^{−9π/2} (e^{−π})^j`. -/
theorem sharp_tail1 (j : ℕ) :
    π * ((j : ℝ) + 3) ^ 2 * Real.exp (-(π * ((j : ℝ) + 3) ^ 2))
      ≤ 2 * Real.exp (-(9 * π / 2)) * Real.exp (-π) ^ j := by
  have hgeo := sharp_geo j
  set a := π * ((j : ℝ) + 3) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  set E := Real.exp (-(a / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hv : a / 2 * E ≤ 1 := v_exp_neg_v _ (by positivity)
  have hsplit : Real.exp (-a) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  rw [hsplit, mul_assoc 2]
  have hkey : a * E ≤ 2 := by linarith
  rw [← mul_assoc]
  exact mul_le_mul hkey hgeo hE0.le (by norm_num)

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : sharp_tail2.
`((π(j+3)²)² + π(j+3)²) e^{−π(j+3)²} ≤ 18 e^{−9π/2} (e^{−π})^j`. -/
theorem sharp_tail2 (j : ℕ) :
    ((π * ((j : ℝ) + 3) ^ 2) ^ 2 + π * ((j : ℝ) + 3) ^ 2) * Real.exp (-(π * ((j : ℝ) + 3) ^ 2))
      ≤ 18 * Real.exp (-(9 * π / 2)) * Real.exp (-π) ^ j := by
  have hgeo := sharp_geo j
  set a := π * ((j : ℝ) + 3) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  set E := Real.exp (-(a / 2)) with hE
  set F := Real.exp (-(a / 4)) with hF
  have hE0 : 0 < E := Real.exp_pos _
  have hF0 : 0 < F := Real.exp_pos _
  have hv2 : a / 2 * E ≤ 1 := v_exp_neg_v _ (by positivity)
  have hv4 : a / 4 * F ≤ 1 := v_exp_neg_v _ (by positivity)
  have hEF : E = F * F := by rw [hE, hF, ← Real.exp_add]; ring_nf
  have hsplit : Real.exp (-a) = E * E := by rw [hE, ← Real.exp_add]; ring_nf
  have haF : a * F ≤ 4 := by linarith
  have haF0 : 0 ≤ a * F := by positivity
  have hquad : a ^ 2 * E ≤ 16 := by rw [hEF]; nlinarith
  have hlin : a * E ≤ 2 := by linarith
  rw [hsplit, mul_assoc 18, ← mul_assoc]
  exact mul_le_mul (by nlinarith) hgeo hE0.le (by norm_num)

/-- ORACLE: spectral-theory/ThetaDerivMajorant.v : dtheta_ratio_lt1. `e^{−π/4} < 1`. -/
theorem dtheta_ratio_lt1 : Real.exp (-(π / 4)) < 1 :=
  (Real.exp_lt_exp.2 (by linarith [Real.pi_pos] : -(π / 4) < 0)).trans_eq Real.exp_zero

/-! ## Beyond Rocq: the M-test, `ψ` differentiated termwise -/

/-- The majorant series `Σ 4 (e^{−π/4})ⁿ` converges. -/
theorem summable_majorant : Summable fun n : ℕ => 4 * Real.exp (-(π / 4)) ^ n :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le dtheta_ratio_lt1).mul_left 4

/-- **`ψ'(u) = −Σ' π k² e^{−πk²u}`** (`k = n + 1`) for `u > 1/2`: termwise differentiation of
`ψ = RiemannPsi.Psi`, with `dtheta_term_bound` as the uniform majorant. -/
theorem hasDerivAt_Psi (u : ℝ) (hu : 2⁻¹ < u) :
    HasDerivAt RiemannPsi.Psi
      (-∑' n : ℕ, π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))) u := by
  set c : ℕ → ℝ := fun n => π * ((n + 1 : ℕ) : ℝ) ^ 2 with hc
  have hPsi : RiemannPsi.Psi = fun z => ∑' n, Real.exp (-(c n * z)) := by
    funext z
    rw [RiemannPsi.Psi_eq_tsum]
    refine tsum_congr fun n => ?_
    simp only [JacobiTheta.theta_term, hc]; push_cast; ring_nf
  have hder : ∀ n y, y ∈ Ioi (2⁻¹ : ℝ) →
      HasDerivAt (fun z => Real.exp (-(c n * z))) (-(c n * Real.exp (-(c n * y)))) y := by
    intro n y _
    have h := ((hasDerivAt_id y).const_mul (c n)).neg.exp
    convert h using 1; simp; ring
  have hbd : ∀ n y, y ∈ Ioi (2⁻¹ : ℝ) →
      ‖-(c n * Real.exp (-(c n * y)))‖ ≤ 4 * Real.exp (-(π / 4)) ^ n := by
    intro n y hy
    have hcn : 0 ≤ c n := by simp only [hc]; positivity
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact dtheta_term_bound y n (le_of_lt hy)
  have h0 : Summable fun n => Real.exp (-(c n * 1)) := by
    refine (JacobiTheta.summable_theta_term 1 one_pos).congr fun n => ?_
    simp only [JacobiTheta.theta_term, hc]; push_cast; ring_nf
  have H := hasDerivAt_tsum_of_isPreconnected summable_majorant isOpen_Ioi
    isPreconnected_Ioi hder hbd (show (1 : ℝ) ∈ Ioi 2⁻¹ by norm_num [mem_Ioi]) h0
    (show u ∈ Ioi 2⁻¹ from hu)
  rw [hPsi, ← tsum_neg]
  exact H

end TDLean.Spectral.ThetaDerivMajorant
