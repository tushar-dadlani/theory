/-
  TDLean.Spectral.GaussPeriodLip

  ORACLE: spectral-theory/GaussPeriodLip.v

  WHAT IS PROVED. For `t > 0`, the second derivative `Θ_t'' = GaussPeriodDeriv2.GTheta2 t` of
  the periodised Gaussian is Lipschitz on every `[−R, R]` (`GTheta2_lip`), with constant
  `2·K3(R)/(1 − e^{−πt/2})`; hence `ftil2 t u = (2π)⁻² Θ_t''(u/2π)` is Lipschitz on every
  `[−R, R]` (`ftil2_lip`). Route (as in Rocq): the third termwise derivative
  `gRq3 = (3c²u − c³u³)e^{−πtu²}` (`c = 2πt`, `u = x + k`; `dgRq2`, `dgLq2`), bounded on
  `[−R, R]` by `K3(R)·(e^{−πt/2})ᵏ` (`gRq3_bound`, `gLq3_bound`) from the first and third
  Gaussian moments (`mom1R`, `mom3R`, `mom1L`, `mom3L`, `cube_gauss_bound`), the mean value
  theorem (`mvt_lip`, `termR_lip`, `termL_lip`), geometric summation (`side_partial_lip`) and
  passage to the limit. Helpers: `sum_f_R0_Rabs`, `sum_f_R0_minus`, `hp2`, `c2nn`, `c3nn`,
  `K3_nonneg`, `scale_in`. All 22 Rocq results and the 5 definitions (`gRq3`, `gLq3`, `Ebnd`,
  `D3`, `K3`) are ported.

  TRANSCRIPTION. As in `GaussPeriodDeriv2`: `derivable_pt_lim` is `HasDerivAt`, `Un_cv` is
  `Tendsto`, `sum_f_R0 f N` is `∑ k ∈ range (N+1), f k`, `INR (S k)` is `(k : ℝ) + 1`,
  `lo <= x <= hi` is `x ∈ Set.Icc lo hi`. The Rocq section variable `t` is explicit and
  `0 < t` is assumed only where used; `GTheta2 t Ht`, `ftil2 t Ht` are wave 9's `GTheta2 t`,
  `ftil2 t` (`tsum`s, no proof argument).

  MATHLIB IDENTIFICATIONS. `mvt_lip` is `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
  on `Set.Icc`; `sum_f_R0_Rabs` is `Finset.abs_sum_le_sum_abs`; `sum_f_R0_minus` is
  `Finset.sum_sub_distrib`. `GTheta2_lip` and `ftil2_lip` are `LipschitzOnWith` on `Icc`
  (`GTheta2_lipschitzOnWith`, `ftil2_lipschitzOnWith`, with the explicit constant).

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `0 ≤ R` is never needed (a
  point of `[−R, R]` forces it; the moment bounds and the Lipschitz bounds hold without it,
  and `ftil2_lip`'s constant is nonnegative for every `R`). `c2nn`, `dgRq2`, `dgLq2` hold for
  every real `t`. Rocq "no new axioms (classical Reals only)"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPeriodDeriv2

namespace TDLean.Spectral.GaussPeriodLip

open Real Filter Topology Finset Set
open TDLean.Spectral.GaussPeriodization TDLean.Spectral.GaussPeriodTotal
  TDLean.Spectral.GaussPeriodDeriv TDLean.Spectral.GaussPeriodDeriv2 TDLean.Spectral.JacobiTheta

/-! ## Part A. General helpers -/

/-- ORACLE: spectral-theory/GaussPeriodLip.v : cube_gauss_bound.
The third Gaussian moment: `|u|·u²·e^{−au²} ≤ (√(a/2))⁻¹ (a/2)⁻¹`. -/
theorem cube_gauss_bound (a u : ℝ) (ha : 0 < a) :
    |u| * u ^ 2 * Real.exp (-(a * u ^ 2)) ≤ (Real.sqrt (a / 2))⁻¹ * (a / 2)⁻¹ := by
  have ha2 : 0 < a / 2 := by linarith
  have hE : Real.exp (-(a * u ^ 2)) =
      Real.exp (-(a / 2 * u ^ 2)) * Real.exp (-(a / 2 * u ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE, show |u| * u ^ 2 * (Real.exp (-(a / 2 * u ^ 2)) * Real.exp (-(a / 2 * u ^ 2))) =
    (|u| * Real.exp (-(a / 2 * u ^ 2))) * (u ^ 2 * Real.exp (-(a / 2 * u ^ 2))) by ring]
  exact mul_le_mul (abs_gauss_bound _ u ha2) (abs_gauss_bound2 _ u ha2) (by positivity)
    (by positivity)

/-- ORACLE: spectral-theory/GaussPeriodLip.v : sum_f_R0_Rabs.
Triangle inequality for a finite sum (`Finset.abs_sum_le_sum_abs`). -/
theorem sum_f_R0_Rabs (a : ℕ → ℝ) (N : ℕ) :
    |∑ k ∈ range (N + 1), a k| ≤ ∑ k ∈ range (N + 1), |a k| :=
  Finset.abs_sum_le_sum_abs _ _

/-- ORACLE: spectral-theory/GaussPeriodLip.v : mvt_lip.
A derivative bounded by `K` on `[lo, hi]` makes `f` `K`-Lipschitz there (mean value theorem;
mathlib `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`). -/
theorem mvt_lip (f f' : ℝ → ℝ) (K lo hi : ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc lo hi, |f' x| ≤ K) (x1 x2 : ℝ) (h1 : x1 ∈ Icc lo hi)
    (h2 : x2 ∈ Icc lo hi) : |f x1 - f x2| ≤ K * |x1 - x2| := by
  have := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs]; exact hb x hx) h2 h1
  simpa only [Real.norm_eq_abs] using this

/-! ## Part B. The third derivative term and its bound -/

/-- ORACLE (definition): spectral-theory/GaussPeriodLip.v : gRq3.
`(3c²u − c³u³)·e^{−πtu²}`, `c = 2πt`, `u = x + k`. -/
noncomputable def gRq3 (t x : ℝ) (k : ℕ) : ℝ :=
  (3 * (2 * π * t) ^ 2 * (x + k) - (2 * π * t) ^ 3 * (x + k) ^ 3) * gR t x k

/-- ORACLE (definition): spectral-theory/GaussPeriodLip.v : gLq3.
`(3c²u − c³u³)·e^{−πtu²}`, `c = 2πt`, `u = x − (k+1)`. -/
noncomputable def gLq3 (t x : ℝ) (k : ℕ) : ℝ :=
  (3 * (2 * π * t) ^ 2 * (x - ((k : ℝ) + 1)) - (2 * π * t) ^ 3 * (x - ((k : ℝ) + 1)) ^ 3) *
    gL t x k

/-- ORACLE: spectral-theory/GaussPeriodLip.v : hp2. -/
theorem hp2 (t : ℝ) (ht : 0 < t) : 0 < π * t / 2 := GaussPeriodDeriv.half_pos t ht

/-- ORACLE: spectral-theory/GaussPeriodLip.v : c2nn. (Any real `t`.) -/
theorem c2nn (t : ℝ) : 0 ≤ 3 * (2 * π * t) ^ 2 := by positivity

/-- ORACLE: spectral-theory/GaussPeriodLip.v : c3nn. -/
theorem c3nn (t : ℝ) (ht : 0 < t) : 0 ≤ (2 * π * t) ^ 3 := by
  have := pi_pos; positivity

/-- ORACLE: spectral-theory/GaussPeriodLip.v : dgRq2. `d/dx gRq2 = gRq3`. (Any real `t`.) -/
theorem dgRq2 (t x : ℝ) (k : ℕ) : HasDerivAt (fun s => gRq2 t s k) (gRq3 t x k) x := by
  have hp : HasDerivAt (fun s => (2 * π * t * (s + k)) ^ 2 - 2 * π * t)
      (2 * (2 * π * t) ^ 2 * (x + k)) x := by
    have := ((((hasDerivAt_id x).add_const (k : ℝ)).const_mul (2 * π * t)).pow 2).sub_const
      (2 * π * t)
    convert this using 1; simp; ring
  convert hp.mul (dgR t x k) using 1
  simp only [gRq3, gRq]; ring

/-- ORACLE: spectral-theory/GaussPeriodLip.v : dgLq2. `d/dx gLq2 = gLq3`. (Any real `t`.) -/
theorem dgLq2 (t x : ℝ) (k : ℕ) : HasDerivAt (fun s => gLq2 t s k) (gLq3 t x k) x := by
  have hp : HasDerivAt (fun s => (2 * π * t * (s - ((k : ℝ) + 1))) ^ 2 - 2 * π * t)
      (2 * (2 * π * t) ^ 2 * (x - ((k : ℝ) + 1))) x := by
    have := ((((hasDerivAt_id x).sub_const ((k : ℝ) + 1)).const_mul (2 * π * t)).pow 2).sub_const
      (2 * π * t)
    convert this using 1; simp; ring
  convert hp.mul (dgL t x k) using 1
  simp only [gLq3, gLq]; ring

/-! ### Moment bounds on `[−R, R]` -/

/-- ORACLE (definition): spectral-theory/GaussPeriodLip.v : Ebnd. `e^{(πt/2)(R+1)}`. -/
noncomputable def Ebnd (t R : ℝ) : ℝ := Real.exp (π * t / 2 * (R + 1))

/-- ORACLE (definition): spectral-theory/GaussPeriodLip.v : D3. -/
noncomputable def D3 (t : ℝ) : ℝ :=
  3 * (2 * π * t) ^ 2 * (Real.sqrt (π * t / 2))⁻¹ +
    (2 * π * t) ^ 3 * ((Real.sqrt (π * t / 4))⁻¹ * (π * t / 4)⁻¹)

/-- ORACLE (definition): spectral-theory/GaussPeriodLip.v : K3. -/
noncomputable def K3 (t R : ℝ) : ℝ := D3 t * Ebnd t R

/-- `e^{−πtu²}` as the square of `e^{−(πt/2)u²}`. -/
theorem gauss_split (t u : ℝ) : Real.exp (-(π * u ^ 2 * t)) =
    Real.exp (-(π * t / 2 * u ^ 2)) * Real.exp (-(π * t / 2 * u ^ 2)) := by
  rw [← Real.exp_add]; congr 1; ring

theorem exp_mono_R (t R c : ℝ) (ht : 0 < t) (hc : c ≤ R + 1) :
    Real.exp (π * t / 2 * c) ≤ Ebnd t R :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc (hp2 t ht).le)

theorem wt_eq (t : ℝ) : Real.exp (-(π * t / 2)) = wt t := rfl

/-- Common shape of the four moment bounds. -/
theorem mom_aux (t u M B c R W : ℝ) (ht : 0 < t)
    (hm : M * Real.exp (-(π * t / 2 * u ^ 2)) ≤ B) (hB : 0 ≤ B)
    (he : Real.exp (-(π * t / 2 * u ^ 2)) ≤ Real.exp (π * t / 2 * c) * W) (hc : c ≤ R + 1)
    (hW : 0 ≤ W) : M * Real.exp (-(π * u ^ 2 * t)) ≤ B * Ebnd t R * W := by
  rw [gauss_split, ← mul_assoc]
  calc M * Real.exp (-(π * t / 2 * u ^ 2)) * Real.exp (-(π * t / 2 * u ^ 2))
      ≤ B * (Real.exp (π * t / 2 * c) * W) := mul_le_mul hm he (Real.exp_pos _).le hB
    _ ≤ B * (Ebnd t R * W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_mono_R t R c ht hc) hW) hB
    _ = B * Ebnd t R * W := by ring

/-- ORACLE: spectral-theory/GaussPeriodLip.v : mom1R.
`|x+k|·gR ≤ (√(πt/2))⁻¹ · Ebnd R · wᵏ` on `[−R, R]`. -/
theorem mom1R (t R x : ℝ) (k : ℕ) (ht : 0 < t) (_hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    |x + k| * gR t x k ≤ (Real.sqrt (π * t / 2))⁻¹ * Ebnd t R * wt t ^ k := by
  have ha := hp2 t ht
  exact mom_aux t (x + k) |x + k| _ (4⁻¹ - x) R _ ht (abs_gauss_bound _ _ ha) (by positivity)
    (by rw [← wt_eq]; exact exp_sq_geom_R _ x k ha) (by linarith [hx.1])
    (pow_nonneg (wt_nonneg t) k)

/-- ORACLE: spectral-theory/GaussPeriodLip.v : mom3R.
`|x+k|·(x+k)²·gR ≤ (√(πt/4))⁻¹(πt/4)⁻¹ · Ebnd R · wᵏ` on `[−R, R]`. -/
theorem mom3R (t R x : ℝ) (k : ℕ) (ht : 0 < t) (_hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    |x + k| * (x + k) ^ 2 * gR t x k ≤
      (Real.sqrt (π * t / 4))⁻¹ * (π * t / 4)⁻¹ * Ebnd t R * wt t ^ k := by
  have ha := hp2 t ht
  have hc := cube_gauss_bound (π * t / 2) (x + k) ha
  rw [show π * t / 2 / 2 = π * t / 4 by ring] at hc
  have h4 : 0 < π * t / 4 := by have := pi_pos; positivity
  exact mom_aux t (x + k) _ _ (4⁻¹ - x) R _ ht hc (by positivity)
    (by rw [← wt_eq]; exact exp_sq_geom_R _ x k ha) (by linarith [hx.1])
    (pow_nonneg (wt_nonneg t) k)

/-- ORACLE: spectral-theory/GaussPeriodLip.v : mom1L. -/
theorem mom1L (t R x : ℝ) (k : ℕ) (ht : 0 < t) (_hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    |x - ((k : ℝ) + 1)| * gL t x k ≤ (Real.sqrt (π * t / 2))⁻¹ * Ebnd t R * wt t ^ k := by
  have ha := hp2 t ht
  exact mom_aux t (x - ((k : ℝ) + 1)) _ _ (x - 3 / 4) R _ ht (abs_gauss_bound _ _ ha)
    (by positivity) (by rw [← wt_eq]; exact exp_sq_geom_L _ x k ha) (by linarith [hx.2])
    (pow_nonneg (wt_nonneg t) k)

/-- ORACLE: spectral-theory/GaussPeriodLip.v : mom3L. -/
theorem mom3L (t R x : ℝ) (k : ℕ) (ht : 0 < t) (_hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    |x - ((k : ℝ) + 1)| * (x - ((k : ℝ) + 1)) ^ 2 * gL t x k ≤
      (Real.sqrt (π * t / 4))⁻¹ * (π * t / 4)⁻¹ * Ebnd t R * wt t ^ k := by
  have ha := hp2 t ht
  have hc := cube_gauss_bound (π * t / 2) (x - ((k : ℝ) + 1)) ha
  rw [show π * t / 2 / 2 = π * t / 4 by ring] at hc
  have h4 : 0 < π * t / 4 := by have := pi_pos; positivity
  exact mom_aux t (x - ((k : ℝ) + 1)) _ _ (x - 3 / 4) R _ ht hc (by positivity)
    (by rw [← wt_eq]; exact exp_sq_geom_L _ x k ha) (by linarith [hx.2])
    (pow_nonneg (wt_nonneg t) k)

/-- ORACLE: spectral-theory/GaussPeriodLip.v : sum_f_R0_minus. (`Finset.sum_sub_distrib`.) -/
theorem sum_f_R0_minus (a b : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), a k - ∑ k ∈ range (N + 1), b k =
      ∑ k ∈ range (N + 1), (a k - b k) :=
  (Finset.sum_sub_distrib _ _).symm

/-- `|3c²u − c³u³| ≤ 3c²|u| + c³|u|u²` for `c ≥ 0`. -/
theorem poly3_abs (t u : ℝ) (ht : 0 < t) :
    |3 * (2 * π * t) ^ 2 * u - (2 * π * t) ^ 3 * u ^ 3| ≤
      3 * (2 * π * t) ^ 2 * |u| + (2 * π * t) ^ 3 * (|u| * u ^ 2) := by
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_mul (3 * (2 * π * t) ^ 2) u, abs_mul ((2 * π * t) ^ 3) (u ^ 3),
    abs_of_nonneg (c2nn t), abs_of_nonneg (c3nn t ht), abs_pow, ← sq_abs u]
  ring

/-- Common shape of `gRq3_bound`, `gLq3_bound`. -/
theorem q3_bound_aux (t R u g k : ℝ) (ht : 0 < t) (hg : 0 ≤ g)
    (h1 : |u| * g ≤ (Real.sqrt (π * t / 2))⁻¹ * Ebnd t R * k)
    (h3 : |u| * u ^ 2 * g ≤ (Real.sqrt (π * t / 4))⁻¹ * (π * t / 4)⁻¹ * Ebnd t R * k) :
    |(3 * (2 * π * t) ^ 2 * u - (2 * π * t) ^ 3 * u ^ 3) * g| ≤ K3 t R * k := by
  rw [abs_mul, abs_of_nonneg hg]
  calc |3 * (2 * π * t) ^ 2 * u - (2 * π * t) ^ 3 * u ^ 3| * g
      ≤ (3 * (2 * π * t) ^ 2 * |u| + (2 * π * t) ^ 3 * (|u| * u ^ 2)) * g :=
        mul_le_mul_of_nonneg_right (poly3_abs t u ht) hg
    _ = 3 * (2 * π * t) ^ 2 * (|u| * g) + (2 * π * t) ^ 3 * (|u| * u ^ 2 * g) := by ring
    _ ≤ 3 * (2 * π * t) ^ 2 * ((Real.sqrt (π * t / 2))⁻¹ * Ebnd t R * k) +
        (2 * π * t) ^ 3 * ((Real.sqrt (π * t / 4))⁻¹ * (π * t / 4)⁻¹ * Ebnd t R * k) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (c2nn t))
          (mul_le_mul_of_nonneg_left h3 (c3nn t ht))
    _ = K3 t R * k := by unfold K3 D3; ring

/-- ORACLE: spectral-theory/GaussPeriodLip.v : gRq3_bound.
`|gRq3 x k| ≤ K3(R)·wᵏ` on `[−R, R]`. -/
theorem gRq3_bound (t R x : ℝ) (k : ℕ) (ht : 0 < t) (hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    |gRq3 t x k| ≤ K3 t R * wt t ^ k :=
  q3_bound_aux t R (x + k) (gR t x k) _ ht (Real.exp_pos _).le (mom1R t R x k ht hR hx)
    (mom3R t R x k ht hR hx)

/-- ORACLE: spectral-theory/GaussPeriodLip.v : gLq3_bound. -/
theorem gLq3_bound (t R x : ℝ) (k : ℕ) (ht : 0 < t) (hR : 0 ≤ R) (hx : x ∈ Icc (-R) R) :
    |gLq3 t x k| ≤ K3 t R * wt t ^ k :=
  q3_bound_aux t R (x - ((k : ℝ) + 1)) (gL t x k) _ ht (Real.exp_pos _).le
    (mom1L t R x k ht hR hx) (mom3L t R x k ht hR hx)

/-! ### Termwise Lipschitz bounds (mean value theorem) -/

/-- ORACLE: spectral-theory/GaussPeriodLip.v : termR_lip. -/
theorem termR_lip (t R : ℝ) (k : ℕ) (x1 x2 : ℝ) (ht : 0 < t) (hR : 0 ≤ R)
    (h1 : x1 ∈ Icc (-R) R) (h2 : x2 ∈ Icc (-R) R) :
    |gRq2 t x1 k - gRq2 t x2 k| ≤ K3 t R * wt t ^ k * |x1 - x2| :=
  mvt_lip (fun s => gRq2 t s k) (fun s => gRq3 t s k) _ (-R) R (fun x => dgRq2 t x k)
    (fun x hx => gRq3_bound t R x k ht hR hx) x1 x2 h1 h2

/-- ORACLE: spectral-theory/GaussPeriodLip.v : termL_lip. -/
theorem termL_lip (t R : ℝ) (k : ℕ) (x1 x2 : ℝ) (ht : 0 < t) (hR : 0 ≤ R)
    (h1 : x1 ∈ Icc (-R) R) (h2 : x2 ∈ Icc (-R) R) :
    |gLq2 t x1 k - gLq2 t x2 k| ≤ K3 t R * wt t ^ k * |x1 - x2| :=
  mvt_lip (fun s => gLq2 t s k) (fun s => gLq3 t s k) _ (-R) R (fun x => dgLq2 t x k)
    (fun x hx => gLq3_bound t R x k ht hR hx) x1 x2 h1 h2

/-- ORACLE: spectral-theory/GaussPeriodLip.v : K3_nonneg. -/
theorem K3_nonneg (t R : ℝ) (ht : 0 < t) : 0 ≤ K3 t R := by
  have := pi_pos
  unfold K3 D3 Ebnd; positivity

/-- ORACLE: spectral-theory/GaussPeriodLip.v : side_partial_lip.
Termwise `K3(R)·wᵏ`-Lipschitz on `[−R, R]` gives partial sums `K3(R)/(1−w)`-Lipschitz. -/
theorem side_partial_lip (t : ℝ) (ht : 0 < t) (g3 : ℝ → ℕ → ℝ) (R : ℝ) (_hR : 0 ≤ R)
    (hlip : ∀ k x1 x2, x1 ∈ Icc (-R) R → x2 ∈ Icc (-R) R →
      |g3 x1 k - g3 x2 k| ≤ K3 t R * wt t ^ k * |x1 - x2|)
    (N : ℕ) (x1 x2 : ℝ) (h1 : x1 ∈ Icc (-R) R) (h2 : x2 ∈ Icc (-R) R) :
    |∑ k ∈ range (N + 1), g3 x1 k - ∑ k ∈ range (N + 1), g3 x2 k| ≤
      K3 t R / (1 - wt t) * |x1 - x2| := by
  have hw1 : 0 < 1 - wt t := by linarith [wt_lt1 t ht]
  rw [sum_f_R0_minus]
  refine (sum_f_R0_Rabs _ N).trans ?_
  calc ∑ k ∈ range (N + 1), |g3 x1 k - g3 x2 k|
      ≤ ∑ k ∈ range (N + 1), K3 t R * |x1 - x2| * wt t ^ k :=
        Finset.sum_le_sum fun k _ => (hlip k x1 x2 h1 h2).trans_eq (by ring)
    _ = K3 t R * |x1 - x2| * ∑ k ∈ range (N + 1), wt t ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ K3 t R * |x1 - x2| * (1 - wt t)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_partial_bound _ N (wt_nonneg t) (wt_lt1 t ht))
          (mul_nonneg (K3_nonneg t R ht) (abs_nonneg _))
    _ = K3 t R / (1 - wt t) * |x1 - x2| := by rw [div_eq_mul_inv]; ring

/-! ### `Θ_t''` is Lipschitz on `[−R, R]` -/

/-- ORACLE: spectral-theory/GaussPeriodLip.v : GTheta2_lip.
`|Θ_t''(x₁) − Θ_t''(x₂)| ≤ 2·K3(R)/(1 − e^{−πt/2}) · |x₁ − x₂|` on `[−R, R]`. -/
theorem GTheta2_lip (t : ℝ) (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) (x1 x2 : ℝ)
    (h1 : x1 ∈ Icc (-R) R) (h2 : x2 ∈ Icc (-R) R) :
    |GTheta2 t x1 - GTheta2 t x2| ≤ 2 * (K3 t R / (1 - wt t)) * |x1 - x2| := by
  have hlim : Tendsto (fun N => |gTheta_deriv2_partial t x1 N - gTheta_deriv2_partial t x2 N|)
      atTop (𝓝 |GTheta2 t x1 - GTheta2 t x2|) :=
    ((GTheta2_spec t ht x1).sub (GTheta2_spec t ht x2)).abs
  refine le_of_tendsto' hlim fun N => ?_
  unfold gTheta_deriv2_partial
  rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [two_mul, add_mul]
  exact add_le_add
    (side_partial_lip t ht (fun x k => gRq2 t x k) R hR
      (fun k a b ha hb => termR_lip t R k a b ht hR ha hb) N x1 x2 h1 h2)
    (side_partial_lip t ht (fun x k => gLq2 t x k) R hR
      (fun k a b ha hb => termL_lip t R k a b ht hR ha hb) N x1 x2 h1 h2)

theorem GTheta2_lipConst_nonneg (t R : ℝ) (ht : 0 < t) : 0 ≤ 2 * (K3 t R / (1 - wt t)) :=
  mul_nonneg zero_le_two (div_nonneg (K3_nonneg t R ht) (by linarith [wt_lt1 t ht]))

/-- `GTheta2_lip` as mathlib's `LipschitzOnWith` on `Icc (−R) R`. -/
theorem GTheta2_lipschitzOnWith (t : ℝ) (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨_, GTheta2_lipConst_nonneg t R ht⟩ (GTheta2 t) (Icc (-R) R) :=
  LipschitzOnWith.of_dist_le_mul fun x1 h1 x2 h2 => by
    rw [Real.dist_eq, Real.dist_eq]; exact GTheta2_lip t ht R hR x1 x2 h1 h2

/-! ### `ftil''` is Lipschitz on bounded sets -/

/-- ORACLE: spectral-theory/GaussPeriodLip.v : scale_in. -/
theorem scale_in (a R : ℝ) (h : a ∈ Icc (-R) R) :
    a / (2 * π) ∈ Icc (-(R / (2 * π))) (R / (2 * π)) := by
  have h2 : 0 < 2 * π := twoPI_pos
  refine ⟨?_, div_le_div_of_nonneg_right h.2 h2.le⟩
  rw [← neg_div]; exact div_le_div_of_nonneg_right h.1 h2.le

/-- The explicit Lipschitz constant of `ftil2 t` on `[−R, R]`. -/
noncomputable def ftil2Const (t R : ℝ) : ℝ :=
  (2 * π)⁻¹ ^ 2 * (2 * (K3 t (R / (2 * π)) / (1 - wt t))) * (2 * π)⁻¹

theorem ftil2Const_nonneg (t R : ℝ) (ht : 0 < t) : 0 ≤ ftil2Const t R := by
  have := GTheta2_lipConst_nonneg t (R / (2 * π)) ht
  have h2 : 0 < (2 * π)⁻¹ := inv_pos.2 twoPI_pos
  unfold ftil2Const; exact mul_nonneg (mul_nonneg (by positivity) this) h2.le

/-- `ftil2 t` is `ftil2Const t R`-Lipschitz on `[−R, R]`. -/
theorem ftil2_lip_explicit (t : ℝ) (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) (u1 u2 : ℝ)
    (h1 : u1 ∈ Icc (-R) R) (h2 : u2 ∈ Icc (-R) R) :
    |ftil2 t u1 - ftil2 t u2| ≤ ftil2Const t R * |u1 - u2| := by
  have hpi : 0 < 2 * π := twoPI_pos
  have hR' : 0 ≤ R / (2 * π) := div_nonneg hR hpi.le
  have hG := GTheta2_lip t ht _ hR' _ _ (scale_in u1 R h1) (scale_in u2 R h2)
  have he : ftil2 t u1 - ftil2 t u2 =
      (2 * π)⁻¹ ^ 2 * (GTheta2 t (u1 / (2 * π)) - GTheta2 t (u2 / (2 * π))) := by
    unfold ftil2; ring
  have hu : |u1 / (2 * π) - u2 / (2 * π)| = |u1 - u2| * (2 * π)⁻¹ := by
    rw [← sub_div, abs_div, abs_of_pos hpi, div_eq_mul_inv]
  have hsq : 0 ≤ (2 * π)⁻¹ ^ 2 := sq_nonneg _
  rw [hu] at hG
  rw [he, abs_mul, abs_of_nonneg hsq]
  calc (2 * π)⁻¹ ^ 2 * |GTheta2 t (u1 / (2 * π)) - GTheta2 t (u2 / (2 * π))|
      ≤ (2 * π)⁻¹ ^ 2 * (2 * (K3 t (R / (2 * π)) / (1 - wt t)) * (|u1 - u2| * (2 * π)⁻¹)) :=
        mul_le_mul_of_nonneg_left hG hsq
    _ = ftil2Const t R * |u1 - u2| := by unfold ftil2Const; ring

/-- ORACLE: spectral-theory/GaussPeriodLip.v : ftil2_lip.
`ftil'' = ftil2 t` is Lipschitz on every `[−R, R]`. -/
theorem ftil2_lip (t : ℝ) (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) :
    ∃ L, 0 ≤ L ∧ ∀ u1 u2, u1 ∈ Icc (-R) R → u2 ∈ Icc (-R) R →
      |ftil2 t u1 - ftil2 t u2| ≤ L * |u1 - u2| :=
  ⟨ftil2Const t R, ftil2Const_nonneg t R ht, ftil2_lip_explicit t ht R hR⟩

/-- `ftil2_lip` as mathlib's `LipschitzOnWith` on `Icc (−R) R`. -/
theorem ftil2_lipschitzOnWith (t : ℝ) (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨_, ftil2Const_nonneg t R ht⟩ (ftil2 t) (Icc (-R) R) :=
  LipschitzOnWith.of_dist_le_mul fun u1 h1 u2 h2 => by
    rw [Real.dist_eq, Real.dist_eq]; exact ftil2_lip_explicit t ht R hR u1 u2 h1 h2

end TDLean.Spectral.GaussPeriodLip
