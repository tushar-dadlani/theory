/-
  TDLean.Spectral.CCauchyAnalytic

  ORACLE: spectral-theory/CCauchyAnalytic.v

  What the Rocq file proves. Differentiation under the Cauchy integral, by hand: for `0 < R`,
  `‖w₀‖ < R`, `g` continuous along paths (`CcontC`) and bounded by `Mg` on the circle, with
  `z = arc R u` (`u ∈ [0, 2π]`):
  * the kernel remainders `(ζ−h)⁻¹ − ζ⁻¹ − hζ⁻² = h²/((ζ−h)ζ²)` (`cauchy_bracket`, with modulus
    and bound `cauchy_bracket_mod`, `cauchy_bracket_bound`), and for every power `n` the
    remainder `Bn ζ h n = (ζ−h)⁻ⁿ − ζ⁻ⁿ − n h ζ^{−(n+1)}` with its recurrence
    (`bracket_recur`) and bound `‖Bn‖ ≤ ‖h‖² Wn` (`Wn`, `Wn_nonneg`, `bracket_gen_bound`);
  * `n = 1`: the integrands `Kw`, `K2`, `Brem`, continuity, the pointwise identity
    (`Brem_eq`), the integral identity (`cauchy_diff_int`), the `O(‖h‖²)` estimate
    (`cauchy_est`) and `cauchy_type_holo1`: any `Φ` agreeing near `w₀` with
    `w ↦ ∫₀^{2π} g(z)/(z − w) z' du` has derivative `∫₀^{2π} g(z)/(z − w₀)² z' du` at `w₀`;
  * general `n` (`Kwn`, `Dn`, `Bremn`, …, `cauchy_est_gen`, `cauchy_type_holo_gen`): the
    derivative of `w ↦ ∫ g(z)/(z − w)ⁿ z'` at `w₀` is `∫ g(z) · n/(z − w₀)^{n+1} z'`;
  * the radial clamp `clampw` (`rho`, `clampw_mod`, `clamp_ne`, `clampw_id`) making the
    integral a total function `PhiN`, holomorphic at `w₀` (`cauchy_integral_holo`).

  mathlib identifications.
  * The integrals are mathlib circle integrals (`CPathIntegral.pathint_arc_eq_circleIntegral`):
    `∫ Kwn w = ∮_{|z|=R} g z / (z − w)ⁿ` (`Kwn_integral_eq`). The headline, for continuous
    `g`, is `hasDerivAt_circleIntegral`:
    `d/dw ∮ g z/(z − w)ⁿ = n ∮ g z/(z − w₀)^{n+1}` at every `‖w₀‖ < R`, proved by the Rocq
    estimate.
  * For `n = 1` this is the derivative of mathlib's Cauchy integral, which mathlib shows is
    analytic on the disc (`hasFPowerSeriesOn_cauchy_integral`, the power series
    `cauchyPowerSeries`): `cauchy_integral_analyticOnNhd`. When `g` is holomorphic on the disc
    and continuous on its closure, the integral is `2πi g(w)` (Cauchy's integral formula,
    `DiffContOnCl.circleIntegral_sub_inv_smul`; `cauchy_integral_formula`).
  * `is_Cderiv` is `HasDerivAt` (`Holomorphic.is_Cderiv_iff_hasDerivAt`); the `O(‖h‖²)`
    to-derivative step is `hasDerivAt_of_sq_bound`.

  Findings. All true as stated. Lean's integral needs no continuity witness, so the
  witnesses in `cauchy_diff_int`, `cauchy_est`, `cauchy_type_holo*` are dropped (each
  integrand is continuous here). The boundedness hypothesis `Hgb` of `cauchy_integral_holo`
  is redundant: `u ↦ g(arc R u)` is continuous and `2π`-periodic, hence bounded
  (`bound_exists`, `cauchy_integral_holo'`). The clamp is an artefact of Rocq's
  witness-carrying integral: in Lean `w ↦ ∫ Kwn w` is already total and has the same
  derivative (`cauchy_integral_holo_noclamp`). `Bremn_eq` needs no hypothesis on `h`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CTaylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Instances.Real.Lemmas

namespace TDLean.Spectral.CCauchyAnalytic

open Complex Set Metric TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CSegInt TDLean.Spectral.CWindingOffCenter

/-! ## The kernel remainder -/

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_bracket. -/
theorem cauchy_bracket (ζ h : ℂ) (hz : ζ ≠ 0) (hzh : ζ - h ≠ 0) :
    (ζ - h)⁻¹ - ζ⁻¹ - h * (ζ * ζ)⁻¹ = (h * h) * ((ζ - h) * (ζ * ζ))⁻¹ := by
  field_simp; ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_bracket_mod. -/
theorem cauchy_bracket_mod (ζ h : ℂ) (_hz : ζ ≠ 0) (_hzh : ζ - h ≠ 0) :
    ‖(h * h) * ((ζ - h) * (ζ * ζ))⁻¹‖ = ‖h‖ * ‖h‖ * (‖ζ - h‖ * (‖ζ‖ * ‖ζ‖))⁻¹ := by
  simp only [norm_mul, norm_inv]

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_bracket_bound. -/
theorem cauchy_bracket_bound (ζ h : ℂ) (m mp : ℝ) (hz : ζ ≠ 0) (hzh : ζ - h ≠ 0)
    (hmp : 0 < mp) (hmpb : mp ≤ ‖ζ - h‖) (hm : 0 < m) (hmb : m ≤ ‖ζ‖) :
    ‖(h * h) * ((ζ - h) * (ζ * ζ))⁻¹‖ ≤ ‖h‖ * ‖h‖ * (mp * (m * m))⁻¹ := by
  rw [cauchy_bracket_mod ζ h hz hzh]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
  exact mul_le_mul hmpb (mul_le_mul hmb hmb hm.le (norm_nonneg _)) (by positivity)
    (norm_nonneg _)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Bn.
`(ζ − h)⁻ⁿ − ζ⁻ⁿ − n h ζ^{−(n+1)}`. -/
noncomputable def Bn (ζ h : ℂ) (n : ℕ) : ℂ :=
  ((ζ - h) ^ n)⁻¹ - (ζ ^ n)⁻¹ - (n : ℂ) * (h * (ζ ^ (n + 1))⁻¹)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : bracket_recur. -/
theorem bracket_recur (ζ h : ℂ) (n : ℕ) (hz : ζ ≠ 0) (hzh : ζ - h ≠ 0) :
    Bn ζ h (n + 1) = (ζ - h)⁻¹ * Bn ζ h n +
      ((n + 1 : ℕ) : ℂ) * ((h * h) * ((ζ - h)⁻¹ * (ζ ^ (n + 2))⁻¹)) := by
  unfold Bn
  have hP := pow_ne_zero n hzh
  have hQ := pow_ne_zero n hz
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Cmod_Cpow. -/
theorem Cmod_Cpow (a : ℂ) (k : ℕ) : ‖a ^ k‖ = ‖a‖ ^ k := norm_pow a k

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Wn. The bound sequence. -/
noncomputable def Wn (mp m : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => mp⁻¹ * Wn mp m k + ((k + 1 : ℕ) : ℝ) * (mp * m ^ (k + 2))⁻¹

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Wn_nonneg. -/
theorem Wn_nonneg (mp m : ℝ) (n : ℕ) (hmp : 0 < mp) (hm : 0 < m) : 0 ≤ Wn mp m n := by
  induction n with
  | zero => simp [Wn]
  | succ n ih => simp only [Wn]; positivity

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : bracket_gen_bound. `‖Bn‖ ≤ ‖h‖² Wn`. -/
theorem bracket_gen_bound (n : ℕ) (ζ h : ℂ) (mp m : ℝ) (hz : ζ ≠ 0) (hzh : ζ - h ≠ 0)
    (hmp : 0 < mp) (hmpb : mp ≤ ‖ζ - h‖) (hm : 0 < m) (hmb : m ≤ ‖ζ‖) :
    ‖Bn ζ h n‖ ≤ ‖h‖ * ‖h‖ * Wn mp m n := by
  induction n with
  | zero => simp [Bn, Wn]
  | succ n ih =>
    rw [bracket_recur ζ h n hz hzh]
    refine (norm_add_le _ _).trans ?_
    have Ha : ‖ζ - h‖⁻¹ ≤ mp⁻¹ := inv_anti₀ hmp hmpb
    have Hb : (‖ζ‖ ^ (n + 2))⁻¹ ≤ (m ^ (n + 2))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hmb _)
    have hW := Wn_nonneg mp m n hmp hm
    have Ht1 : ‖(ζ - h)⁻¹ * Bn ζ h n‖ ≤ mp⁻¹ * (‖h‖ * ‖h‖ * Wn mp m n) := by
      rw [norm_mul, norm_inv]
      exact mul_le_mul Ha ih (norm_nonneg _) (by positivity)
    have Ht2 : ‖((n + 1 : ℕ) : ℂ) * ((h * h) * ((ζ - h)⁻¹ * (ζ ^ (n + 2))⁻¹))‖ ≤
        ‖h‖ * ‖h‖ * (((n + 1 : ℕ) : ℝ) * (mp * m ^ (n + 2))⁻¹) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
        Complex.norm_natCast, mul_inv]
      have := mul_le_mul Ha Hb (by positivity) (by positivity)
      have h2 : 0 ≤ ‖h‖ * ‖h‖ := by positivity
      calc ((n + 1 : ℕ) : ℝ) * (‖h‖ * ‖h‖ * (‖ζ - h‖⁻¹ * (‖ζ‖ ^ (n + 2))⁻¹))
          ≤ ((n + 1 : ℕ) : ℝ) * (‖h‖ * ‖h‖ * (mp⁻¹ * (m ^ (n + 2))⁻¹)) := by gcongr
        _ = _ := by ring
    refine (add_le_add Ht1 Ht2).trans (le_of_eq ?_)
    simp only [Wn]; ring

/-! ## From an `O(‖h‖²)` remainder to a derivative -/

/-- An `O(‖h‖²)` first-order remainder gives `HasDerivAt` (the Rocq ε–δ step). -/
theorem hasDerivAt_of_sq_bound {Φ : ℂ → ℂ} {w0 D : ℂ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (H : ∀ h : ℂ, ‖h‖ < δ → ‖Φ (w0 + h) - Φ w0 - h * D‖ ≤ C * (‖h‖ * ‖h‖)) :
    HasDerivAt Φ D w0 := by
  rw [← Holomorphic.is_Cderiv_iff_hasDerivAt]
  intro eps heps
  refine ⟨min δ (eps / (C + 1)), lt_min hδ (by positivity), fun h hh => ?_⟩
  have h1 := H h (hh.trans_le (min_le_left _ _))
  have h2 : ‖h‖ * (C + 1) < eps := by
    have := hh.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by linarith)] at this
  rw [mul_comm D h]
  refine h1.trans ?_
  nlinarith [norm_nonneg h]

/-- Continuity of `g` along the arc, from `CcontC g`. -/
theorem continuous_comp_arc {g : ℂ → ℂ} (Hg : CcontC g) (Rr : ℝ) :
    Continuous fun u => g (arc Rr u) :=
  (Ccont_iff _).1 (Hg _ ((Ccont_iff _).2 (continuous_arc Rr)))

theorem arc_periodic (Rr : ℝ) : Function.Periodic (arc Rr) (2 * Real.pi) := fun u => by
  simp [arc, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Finding: the bound `Mg` always exists (`g ∘ arc` is continuous and periodic). -/
theorem bound_exists {g : ℂ → ℂ} (Hg : CcontC g) (Rr : ℝ) :
    ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖g (arc Rr u)‖ ≤ Mg := by
  have hp : Function.Periodic (fun u => g (arc Rr u)) (2 * Real.pi) := fun u => by
    simp only [arc_periodic Rr u]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hp.isBounded_of_continuous (by positivity) (continuous_comp_arc Hg Rr))
  exact ⟨max C 0, le_max_right _ _, fun u => (hC _ ⟨u, rfl⟩).trans (le_max_left _ _)⟩

/-! ## `n = 1` -/

section CauchyEst

variable (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : dd. The distance to the circle. -/
noncomputable def dd : ℝ := Rr - ‖w0‖

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Kw. `g(z)/(z − w) · z'`. -/
noncomputable def Kw (w : ℂ) (u : ℝ) : ℂ := g (arc Rr u) * (arc Rr u - w)⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : K2. `g(z)/(z − w₀)² · z'`. -/
noncomputable def K2 (u : ℝ) : ℂ :=
  g (arc Rr u) * ((arc Rr u - w0) * (arc Rr u - w0))⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Brem. The second-order remainder. -/
noncomputable def Brem (h : ℂ) (u : ℝ) : ℂ :=
  g (arc Rr u) * ((h * h) * (((arc Rr u - w0) - h) *
    ((arc Rr u - w0) * (arc Rr u - w0)))⁻¹) * arc' Rr u

variable {g Rr w0}

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : dd_pos. -/
theorem dd_pos (Hw0 : ‖w0‖ < Rr) : 0 < dd Rr w0 := by unfold dd; linarith

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arc_w0_lb. -/
theorem arc_w0_lb (HR : 0 < Rr) (u : ℝ) : dd Rr w0 ≤ ‖arc Rr u - w0‖ := by
  have := norm_sub_norm_le (arc Rr u) w0
  rw [norm_arc HR] at this; unfold dd; linarith

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arc_w0_ne. -/
theorem arc_w0_ne (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (u : ℝ) : arc Rr u - w0 ≠ 0 := by
  intro h; have := arc_w0_lb (w0 := w0) HR u; rw [h, norm_zero] at this
  linarith [dd_pos Hw0]

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arc_w0h_lb. -/
theorem arc_w0h_lb (HR : 0 < Rr) (u : ℝ) (h : ℂ) :
    dd Rr w0 - ‖h‖ ≤ ‖arc Rr u - (w0 + h)‖ := by
  have := norm_sub_norm_le (arc Rr u) (w0 + h)
  have := norm_add_le w0 h
  rw [norm_arc HR] at *; unfold dd; linarith

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arc_w0h_ne. -/
theorem arc_w0h_ne (HR : 0 < Rr) (u : ℝ) (h : ℂ) (hh : ‖h‖ < dd Rr w0) :
    arc Rr u - (w0 + h) ≠ 0 := by
  intro e; have := arc_w0h_lb (w0 := w0) HR u h; rw [e, norm_zero] at this; linarith

theorem sub_sub_eq (u : ℝ) (h : ℂ) : arc Rr u - w0 - h = arc Rr u - (w0 + h) := by ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Kw_cont. -/
theorem Kw_cont (Hg : CcontC g) (w : ℂ) (Hne : ∀ u, arc Rr u - w ≠ 0) :
    Continuous (Kw g Rr w) :=
  ((continuous_comp_arc Hg Rr).mul (((continuous_arc Rr).sub continuous_const).inv₀ Hne)).mul
    (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : K2_cont. -/
theorem K2_cont (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) : Continuous (K2 g Rr w0) :=
  ((continuous_comp_arc Hg Rr).mul
    ((((continuous_arc Rr).sub continuous_const).mul
      ((continuous_arc Rr).sub continuous_const)).inv₀
      fun u => mul_ne_zero (arc_w0_ne HR Hw0 u) (arc_w0_ne HR Hw0 u))).mul
    (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Brem_cont. -/
theorem Brem_cont (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (h : ℂ)
    (hh : ‖h‖ < dd Rr w0) : Continuous (Brem g Rr w0 h) := by
  have hb : Continuous fun u => arc Rr u - w0 := (continuous_arc Rr).sub continuous_const
  refine ((continuous_comp_arc Hg Rr).mul (continuous_const.mul
    (((hb.sub continuous_const).mul (hb.mul hb)).inv₀ fun u => ?_))).mul (continuous_arc' Rr)
  change (arc Rr u - w0 - h) * ((arc Rr u - w0) * (arc Rr u - w0)) ≠ 0
  refine mul_ne_zero ?_ (mul_ne_zero (arc_w0_ne HR Hw0 u) (arc_w0_ne HR Hw0 u))
  rw [sub_sub_eq]; exact arc_w0h_ne HR u h hh

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Brem_eq. -/
theorem Brem_eq (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (h : ℂ) (u : ℝ) (hh : ‖h‖ < dd Rr w0) :
    Kw g Rr (w0 + h) u - Kw g Rr w0 u - h * K2 g Rr w0 u = Brem g Rr w0 h u := by
  have hz := arc_w0_ne HR Hw0 u
  have hzh : arc Rr u - w0 - h ≠ 0 := by rw [sub_sub_eq]; exact arc_w0h_ne HR u h hh
  simp only [Kw, K2, Brem, ← sub_sub_eq]
  rw [← cauchy_bracket _ _ hz hzh]; ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_diff_int. -/
theorem cauchy_diff_int (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (h : ℂ)
    (hh : ‖h‖ < dd Rr w0) :
    (∫ u in (0 : ℝ)..2 * Real.pi, Kw g Rr (w0 + h) u) -
        (∫ u in (0 : ℝ)..2 * Real.pi, Kw g Rr w0 u) -
        h * ∫ u in (0 : ℝ)..2 * Real.pi, K2 g Rr w0 u =
      ∫ u in (0 : ℝ)..2 * Real.pi, Brem g Rr w0 h u := by
  have i1 := (Kw_cont Hg (w0 + h) fun u => arc_w0h_ne HR u h hh).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have i2 := (Kw_cont Hg w0 fun u => arc_w0_ne HR Hw0 u).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have i3 : IntervalIntegrable (fun u => h * K2 g Rr w0 u) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (K2_cont HR Hw0 Hg)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_congr (fun u _ => Brem_eq HR Hw0 h u hh),
    intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2]
  congr 1
  exact (intervalIntegral.integral_const_mul h _).symm

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_est. The `O(‖h‖²)` estimate. -/
theorem cauchy_est (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (Mg : ℝ) (HMg : 0 ≤ Mg)
    (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (h : ℂ) (hh : ‖h‖ < dd Rr w0 / 2) :
    ‖(∫ u in (0 : ℝ)..2 * Real.pi, Kw g Rr (w0 + h) u) -
        (∫ u in (0 : ℝ)..2 * Real.pi, Kw g Rr w0 u) -
        h * ∫ u in (0 : ℝ)..2 * Real.pi, K2 g Rr w0 u‖ ≤
      2 * (Mg * Rr * (dd Rr w0 / 2 * (dd Rr w0 * dd Rr w0))⁻¹) * (2 * Real.pi) *
        (‖h‖ * ‖h‖) := by
  have Hdd := dd_pos Hw0
  rw [cauchy_diff_int HR Hw0 Hg h (by linarith)]
  set M := Mg * Rr * (dd Rr w0 / 2 * (dd Rr w0 * dd Rr w0))⁻¹ * (‖h‖ * ‖h‖)
  have HB : ∀ u, 0 ≤ u → u ≤ 2 * Real.pi → ‖Brem g Rr w0 h u‖ ≤ M := fun u _ _ => by
    simp only [Brem]
    rw [norm_mul, norm_mul, norm_arc' HR]
    have hz := arc_w0_ne HR Hw0 u
    have hzh : arc Rr u - w0 - h ≠ 0 := by rw [sub_sub_eq]; exact arc_w0h_ne HR u h (by linarith)
    have Hbb := cauchy_bracket_bound (arc Rr u - w0) h (dd Rr w0) (dd Rr w0 / 2) hz hzh
      (by linarith) (by rw [sub_sub_eq]; linarith [arc_w0h_lb (w0 := w0) HR u h]) Hdd
      (arc_w0_lb HR u)
    calc ‖g (arc Rr u)‖ * ‖h * h * ((arc Rr u - w0 - h) * ((arc Rr u - w0) * (arc Rr u - w0)))⁻¹‖
          * Rr ≤ Mg * (‖h‖ * ‖h‖ * (dd Rr w0 / 2 * (dd Rr w0 * dd Rr w0))⁻¹) * Rr := by
          gcongr; exact Hgb u
      _ = M := by simp only [M]; ring
  refine (Cintf_ML _ 0 (2 * Real.pi) M (by positivity) HB).trans (le_of_eq ?_)
  simp only [M]; ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_type_holo1.
Any `Φ` agreeing near `w₀` with `w ↦ ∫ Kw w` has derivative `∫ K2` at `w₀`. -/
theorem cauchy_type_holo1 (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (Mg : ℝ)
    (HMg : 0 ≤ Mg) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (Φ : ℂ → ℂ)
    (Hagree : ∀ w, ‖w - w0‖ < dd Rr w0 / 2 → Φ w = ∫ u in (0 : ℝ)..2 * Real.pi, Kw g Rr w u) :
    HasDerivAt Φ (∫ u in (0 : ℝ)..2 * Real.pi, K2 g Rr w0 u) w0 := by
  have Hdd := dd_pos Hw0
  refine hasDerivAt_of_sq_bound (δ := dd Rr w0 / 2)
    (C := 2 * (Mg * Rr * (dd Rr w0 / 2 * (dd Rr w0 * dd Rr w0))⁻¹) * (2 * Real.pi))
    (by positivity) (by positivity) fun h hh => ?_
  rw [Hagree (w0 + h) (by simpa using hh), Hagree w0 (by simpa using by positivity)]
  exact cauchy_est HR Hw0 Hg Mg HMg Hgb h hh

end CauchyEst

/-! ## General `n` -/

section CauchyEstGen

variable (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ) (n : ℕ)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : ddn. -/
noncomputable def ddn : ℝ := Rr - ‖w0‖

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Kwn. `g(z)/(z − w)ⁿ · z'`. -/
noncomputable def Kwn (w : ℂ) (u : ℝ) : ℂ :=
  g (arc Rr u) * ((arc Rr u - w) ^ n)⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Dn. `g(z) · n/(z − w₀)^{n+1} · z'`. -/
noncomputable def Dn (u : ℝ) : ℂ :=
  g (arc Rr u) * ((n : ℂ) * ((arc Rr u - w0) ^ (n + 1))⁻¹) * arc' Rr u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Bremn. -/
noncomputable def Bremn (h : ℂ) (u : ℝ) : ℂ :=
  g (arc Rr u) * Bn (arc Rr u - w0) h n * arc' Rr u

variable {g Rr w0 n}

theorem ddn_eq : ddn Rr w0 = dd Rr w0 := rfl

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : ddn_pos. -/
theorem ddn_pos (Hw0 : ‖w0‖ < Rr) : 0 < ddn Rr w0 := dd_pos Hw0

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arcn_w0_lb. -/
theorem arcn_w0_lb (HR : 0 < Rr) (u : ℝ) : ddn Rr w0 ≤ ‖arc Rr u - w0‖ := arc_w0_lb HR u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arcn_w0_ne. -/
theorem arcn_w0_ne (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (u : ℝ) : arc Rr u - w0 ≠ 0 :=
  arc_w0_ne HR Hw0 u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arcn_w0h_lb. -/
theorem arcn_w0h_lb (HR : 0 < Rr) (u : ℝ) (h : ℂ) :
    ddn Rr w0 - ‖h‖ ≤ ‖arc Rr u - (w0 + h)‖ := arc_w0h_lb HR u h

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : arcn_w0h_ne. -/
theorem arcn_w0h_ne (HR : 0 < Rr) (u : ℝ) (h : ℂ) (hh : ‖h‖ < ddn Rr w0) :
    arc Rr u - (w0 + h) ≠ 0 := arc_w0h_ne HR u h hh

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Cpow_cont. -/
theorem Cpow_cont (base : ℝ → ℂ) (k : ℕ) (Hb : Continuous base) :
    Continuous fun u => base u ^ k := Hb.pow k

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : base_w_cont. -/
theorem base_w_cont (w : ℂ) : Continuous fun u => arc Rr u - w :=
  (continuous_arc Rr).sub continuous_const

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Kwn_cont. -/
theorem Kwn_cont (Hg : CcontC g) (w : ℂ) (Hne : ∀ u, arc Rr u - w ≠ 0) :
    Continuous (Kwn g Rr n w) :=
  ((continuous_comp_arc Hg Rr).mul (((base_w_cont w).pow n).inv₀
    fun u => pow_ne_zero n (Hne u))).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Dn_cont. -/
theorem Dn_cont (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) : Continuous (Dn g Rr w0 n) :=
  ((continuous_comp_arc Hg Rr).mul (continuous_const.mul (((base_w_cont w0).pow (n + 1)).inv₀
    fun u => pow_ne_zero _ (arcn_w0_ne HR Hw0 u)))).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Bremn_cont. -/
theorem Bremn_cont (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (h : ℂ)
    (hh : ‖h‖ < ddn Rr w0) : Continuous (Bremn g Rr w0 n h) := by
  have hne : ∀ u, arc Rr u - w0 - h ≠ 0 := fun u => by
    rw [sub_sub_eq]; exact arcn_w0h_ne HR u h hh
  have hB : Continuous fun u => Bn (arc Rr u - w0) h n := by
    unfold Bn
    exact ((((base_w_cont w0).sub continuous_const).pow n).inv₀
      fun u => pow_ne_zero n (hne u)).sub ((((base_w_cont w0).pow n).inv₀
      fun u => pow_ne_zero n (arcn_w0_ne HR Hw0 u))) |>.sub (continuous_const.mul
      (continuous_const.mul (((base_w_cont w0).pow (n + 1)).inv₀
      fun u => pow_ne_zero _ (arcn_w0_ne HR Hw0 u))))
  exact ((continuous_comp_arc Hg Rr).mul hB).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : Bremn_eq. (No hypothesis on `h`.) -/
theorem Bremn_eq (h : ℂ) (u : ℝ) :
    Kwn g Rr n (w0 + h) u - Kwn g Rr n w0 u - h * Dn g Rr w0 n u = Bremn g Rr w0 n h u := by
  simp only [Kwn, Dn, Bremn, Bn, ← sub_sub_eq]; ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_diff_int_gen. -/
theorem cauchy_diff_int_gen (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (h : ℂ)
    (hh : ‖h‖ < ddn Rr w0) :
    (∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n (w0 + h) u) -
        (∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n w0 u) -
        h * ∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u =
      ∫ u in (0 : ℝ)..2 * Real.pi, Bremn g Rr w0 n h u := by
  have i1 := (Kwn_cont (n := n) Hg (w0 + h) fun u => arcn_w0h_ne HR u h hh).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have i2 := (Kwn_cont (n := n) Hg w0 fun u => arcn_w0_ne HR Hw0 u).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have i3 : IntervalIntegrable (fun u => h * Dn g Rr w0 n u) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (Dn_cont HR Hw0 Hg)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_congr (fun u _ => Bremn_eq h u),
    intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2]
  congr 1
  exact (intervalIntegral.integral_const_mul h _).symm

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_est_gen. -/
theorem cauchy_est_gen (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (Mg : ℝ)
    (HMg : 0 ≤ Mg) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (h : ℂ) (hh : ‖h‖ < ddn Rr w0 / 2) :
    ‖(∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n (w0 + h) u) -
        (∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n w0 u) -
        h * ∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u‖ ≤
      2 * (Mg * Wn (ddn Rr w0 / 2) (ddn Rr w0) n * Rr) * (2 * Real.pi) * (‖h‖ * ‖h‖) := by
  have Hdd := ddn_pos Hw0
  rw [cauchy_diff_int_gen HR Hw0 Hg h (by linarith)]
  set M := Mg * (‖h‖ * ‖h‖ * Wn (ddn Rr w0 / 2) (ddn Rr w0) n) * Rr
  have HB : ∀ u, 0 ≤ u → u ≤ 2 * Real.pi → ‖Bremn g Rr w0 n h u‖ ≤ M := fun u _ _ => by
    simp only [Bremn]
    rw [norm_mul, norm_mul, norm_arc' HR]
    have hz := arcn_w0_ne HR Hw0 u
    have hzh : arc Rr u - w0 - h ≠ 0 := by
      rw [sub_sub_eq]; exact arcn_w0h_ne HR u h (by linarith)
    have Hbb := bracket_gen_bound n (arc Rr u - w0) h (ddn Rr w0 / 2) (ddn Rr w0) hz hzh
      (by linarith) (by rw [sub_sub_eq]; linarith [arcn_w0h_lb (w0 := w0) HR u h]) Hdd
      (arcn_w0_lb HR u)
    simp only [M]
    gcongr
    exact Hgb u
  refine (Cintf_ML _ 0 (2 * Real.pi) M (by positivity) HB).trans (le_of_eq ?_)
  simp only [M]; ring

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_type_holo_gen.
Any `Φ` agreeing near `w₀` with `w ↦ ∫ Kwn w` has derivative `∫ Dn` at `w₀`. -/
theorem cauchy_type_holo_gen (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (Mg : ℝ)
    (HMg : 0 ≤ Mg) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (Φ : ℂ → ℂ)
    (Hagree : ∀ w, ‖w - w0‖ < ddn Rr w0 / 2 →
      Φ w = ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n w u) :
    HasDerivAt Φ (∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u) w0 := by
  have Hdd := ddn_pos Hw0
  have HW := Wn_nonneg (ddn Rr w0 / 2) (ddn Rr w0) n (by positivity) Hdd
  refine hasDerivAt_of_sq_bound (δ := ddn Rr w0 / 2)
    (C := 2 * (Mg * Wn (ddn Rr w0 / 2) (ddn Rr w0) n * Rr) * (2 * Real.pi))
    (by positivity) (by positivity) fun h hh => ?_
  rw [Hagree (w0 + h) (by simpa using hh), Hagree w0 (by simpa using by positivity)]
  exact cauchy_est_gen HR Hw0 Hg Mg HMg Hgb h hh

end CauchyEstGen

/-! ## The radial clamp -/

section CauchyClamp

variable (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ) (n : ℕ)

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : rho. -/
noncomputable def rho : ℝ := (‖w0‖ + Rr) / 2

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : clampw. The radial clamp to `‖w‖ ≤ ρ`. -/
noncomputable def clampw (w : ℂ) : ℂ :=
  if ‖w‖ ≤ rho Rr w0 then w else ((rho Rr w0 / ‖w‖ : ℝ) : ℂ) * w

variable {g Rr w0 n}

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : rho_pos. -/
theorem rho_pos (HR : 0 < Rr) : 0 < rho Rr w0 := by
  unfold rho; have := norm_nonneg w0; linarith

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : rho_lt. -/
theorem rho_lt (Hw0 : ‖w0‖ < Rr) : rho Rr w0 < Rr := by unfold rho; linarith

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : clampw_mod. -/
theorem clampw_mod (HR : 0 < Rr) (w : ℂ) : ‖clampw Rr w0 w‖ ≤ rho Rr w0 := by
  unfold clampw
  split_ifs with h
  · exact h
  · push_neg at h
    have hr := rho_pos (w0 := w0) HR
    have hw : 0 < ‖w‖ := hr.trans h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hw.ne']

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : clamp_ne. -/
theorem clamp_ne (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (w : ℂ) (u : ℝ) :
    arc Rr u - clampw Rr w0 w ≠ 0 := by
  intro e
  have h1 := norm_sub_norm_le (arc Rr u) (clampw Rr w0 w)
  rw [e, norm_zero, norm_arc HR] at h1
  linarith [clampw_mod (w0 := w0) HR w, rho_lt Hw0]

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : clampw_id. -/
theorem clampw_id (w : ℂ) (Hw : ‖w - w0‖ < (Rr - ‖w0‖) / 2) : clampw Rr w0 w = w := by
  unfold clampw
  rw [if_pos]
  have := norm_le_insert' w w0
  unfold rho; linarith

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : PhiN. The clamped Cauchy-power integral. -/
noncomputable def PhiN (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n (clampw Rr w0 w) u

/-- ORACLE: spectral-theory/CCauchyAnalytic.v : cauchy_integral_holo.
The clamped Cauchy-power integral is holomorphic at `w₀`, with derivative `∫ Dn`. -/
theorem cauchy_integral_holo (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g)
    (Hgb : ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖g (arc Rr u)‖ ≤ Mg) :
    HasDerivAt (PhiN g Rr w0 n) (∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u) w0 := by
  obtain ⟨Mg, HMg, Hgbd⟩ := Hgb
  refine cauchy_type_holo_gen HR Hw0 Hg Mg HMg Hgbd _ fun w hw => ?_
  simp only [PhiN]
  rw [clampw_id w (by simpa [ddn] using hw)]

/-- `cauchy_integral_holo` without the (redundant) bound hypothesis. -/
theorem cauchy_integral_holo' (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) :
    HasDerivAt (PhiN g Rr w0 n) (∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u) w0 :=
  cauchy_integral_holo HR Hw0 Hg (bound_exists Hg Rr)

/-- In Lean the clamp is not needed: `w ↦ ∫ Kwn w` is total, with the same derivative. -/
theorem cauchy_integral_holo_noclamp (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) :
    HasDerivAt (fun w => ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n w u)
      (∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u) w0 := by
  obtain ⟨Mg, HMg, Hgbd⟩ := bound_exists Hg Rr
  exact cauchy_type_holo_gen HR Hw0 Hg Mg HMg Hgbd _ fun _ _ => rfl

end CauchyClamp

/-! ## mathlib: circle integrals, the Cauchy integral, Cauchy's formula -/

/-- `∫ Kwn w` is the mathlib circle integral `∮_{|z|=R} g z / (z − w)ⁿ`. -/
theorem Kwn_integral_eq {g : ℂ → ℂ} {Rr : ℝ} {w : ℂ} (n : ℕ) (HR : 0 < Rr) (Hw : ‖w‖ < Rr)
    (Hg : CcontC g) :
    ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr n w u = ∮ z in C(0, Rr), g z * ((z - w) ^ n)⁻¹ := by
  have hc := Kwn_cont (n := n) Hg w fun u => arc_w0_ne HR Hw u
  rw [← pathint_arc_eq_circleIntegral Rr (fun z => g z * ((z - w) ^ n)⁻¹) hc,
    pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fun z => g z * ((z - w) ^ n)⁻¹)
      ((Ccont_iff _).2 hc)]
  rfl

/-- The derivative of the Cauchy-power integral, over mathlib's `circleIntegral`:
`d/dw ∮ g z/(z − w)ⁿ = n ∮ g z/(z − w₀)^{n+1}` for continuous `g`, `‖w₀‖ < R`. -/
theorem hasDerivAt_circleIntegral {g : ℂ → ℂ} {Rr : ℝ} {w0 : ℂ} (n : ℕ) (Hg : Continuous g)
    (Hw0 : ‖w0‖ < Rr) :
    HasDerivAt (fun w => ∮ z in C(0, Rr), g z * ((z - w) ^ n)⁻¹)
      ((n : ℂ) * ∮ z in C(0, Rr), g z * ((z - w0) ^ (n + 1))⁻¹) w0 := by
  have HR : 0 < Rr := (norm_nonneg w0).trans_lt Hw0
  have Hg' := CcontC_of_continuous Hg
  obtain ⟨Mg, HMg, Hgbd⟩ := bound_exists Hg' Rr
  have hD : ∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr w0 n u =
      (n : ℂ) * ∮ z in C(0, Rr), g z * ((z - w0) ^ (n + 1))⁻¹ := by
    rw [← Kwn_integral_eq (n + 1) HR Hw0 Hg']
    refine (intervalIntegral.integral_congr fun u _ => ?_).trans
      (intervalIntegral.integral_const_mul _ _)
    simp only [Dn, Kwn]; ring
  rw [← hD]
  refine cauchy_type_holo_gen HR Hw0 Hg' Mg HMg Hgbd _ fun w hw => ?_
  have : ‖w‖ < Rr := by
    have := norm_le_insert' w w0
    simp only [ddn] at hw; linarith
  exact (Kwn_integral_eq n HR this Hg').symm

/-- mathlib: the Cauchy integral `w ↦ ∮ g z/(z − w)` of a continuous `g` is analytic on the
disc (`hasFPowerSeriesOn_cauchy_integral`, power series `cauchyPowerSeries`). -/
theorem cauchy_integral_analyticOnNhd {g : ℂ → ℂ} {Rr : ℝ} (Hg : Continuous g) (HR : 0 < Rr) :
    AnalyticOnNhd ℂ (fun w => ∮ z in C(0, Rr), g z * (z - w)⁻¹) (ball 0 Rr) := by
  set R' : NNReal := ⟨Rr, HR.le⟩
  have hci : CircleIntegrable g 0 R' := Hg.continuousOn.circleIntegrable HR.le
  have hP := (hasFPowerSeriesOn_cauchy_integral hci (by exact_mod_cast HR)).analyticOnNhd
  intro w hw
  have hw' : w ∈ Metric.eball (0 : ℂ) (R' : ENNReal) := by
    rw [Metric.eball_coe]; exact hw
  have h := (hP w hw').const_smul (c := (2 * Real.pi * I : ℂ))
  convert h using 1
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, R', NNReal.coe_mk]
  rw [← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
  congr 1; funext z; ring

/-- Cauchy's integral formula (mathlib): for `g` holomorphic on the disc and continuous on
its closure, `∮ g z/(z − w) = 2πi g(w)`. -/
theorem cauchy_integral_formula {g : ℂ → ℂ} {Rr : ℝ} {w : ℂ}
    (Hg : DiffContOnCl ℂ g (ball 0 Rr)) (Hw : w ∈ ball (0 : ℂ) Rr) :
    (∮ z in C(0, Rr), g z * (z - w)⁻¹) = 2 * Real.pi * I * g w := by
  have h := Hg.circleIntegral_sub_inv_smul Hw
  simp only [smul_eq_mul] at h
  rw [← h]; congr 1; funext z; ring

end TDLean.Spectral.CCauchyAnalytic
