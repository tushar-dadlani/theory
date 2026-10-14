/-
  TDLean.Spectral.GaussValue

  ORACLE: spectral-theory/GaussValue.v

  WHAT THE ROCQ FILE PROVES. The finale of the Gaussian-integral stack, by the Wallis squeeze
  `√n · W_{2n+1} ≤ ∫_0^{√n} e^{−x²} dx ≤ √n · W_{2n−2}` (`n ≥ 1`):
  * plumbing: `Un_cv_2n` (subsequence `2n`), `Un_cv_unshift` (drop a shift), `Un_cv_sandwich`
    (squeeze from some `N0` on), `ratio_half_cv2` (`(m+1)/(2m+1) → 1/2`);
  * `sqrt_wallis_2nm2_cv`: `√n · W_{2(n−1)} → √π/2` (the upper flank's limit);
  * `gauss_partial_cv`: `∫_0^{√n} e^{−x²} dx → √π/2` (for every family of Riemann witnesses);
  * `exp_sq x = e^{−x²}`, `cont_exp_sq`, `exp_sq_int` (integrable on every interval),
    `cv_infty_sqrt` (`√k → ∞`);
  * `gauss_improper`: `∫_0^∞ e^{−x²} dx = √π/2` as a Rocq improper integral (`ImproperCv`:
    `∫_0^{b_k} → √π/2` along every sequence `b_k ≥ 0`, `b_k → ∞`).
  All 10 results and the definition `exp_sq` ported, by the Rocq route (Wallis squeeze,
  not mathlib's Gaussian integral).

  MATHLIB IDENTIFICATIONS. `Un_cv` is `Tendsto · atTop (𝓝 ·)` and `cv_infty` is
  `Tendsto · atTop atTop` (`CoqReals`); `RiemannInt pr` is the interval integral for every
  witness; `ImproperCv f I ↔ Tendsto (fun A ↦ ∫_0^A f) atTop (𝓝 I)`
  (`GaussImproper.ImproperCv_iff`). The squeeze is `tendsto_of_tendsto_of_tendsto_of_le_of_le'`.
  Graph edge: the value agrees with mathlib's `integral_gaussian_Ioi`
  (`∫ x in Ioi 0, e^{−x²} = √π/2`, `gauss_improper_eq_integral_Ioi`), and the full-line
  `∫ e^{−x²} = √π` follows (`integral_gaussian_eq`, mathlib's `integral_gaussian`).

  FINDINGS. All true and correctly stated. `π` here is mathlib's `Real.pi` (Rocq's `PI`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussSqrtStep
import TDLean.Spectral.GaussUpperSubst
import TDLean.Spectral.GaussImproper

namespace TDLean.Spectral.GaussValue

open Real Filter Topology MeasureTheory TDLean.Spectral.WallisIntegral
  TDLean.Spectral.GaussSqrtStep TDLean.Spectral.GaussWallis TDLean.Spectral.GaussSqueeze
  TDLean.Spectral.GaussUpperSubst TDLean.Spectral.GaussImproper TDLean.Spectral.CoqReals

/-! ## Plumbing -/

/-- ORACLE: spectral-theory/GaussValue.v : Un_cv_2n. -/
theorem Un_cv_2n (u : ℕ → ℝ) (L : ℝ) (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => u (2 * n)) atTop (𝓝 L) :=
  h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))

/-- ORACLE: spectral-theory/GaussValue.v : Un_cv_unshift. -/
theorem Un_cv_unshift (f : ℕ → ℝ) (L : ℝ) (h : Tendsto (fun n => f (n + 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) :=
  (tendsto_add_atTop_iff_nat 1).1 h

/-- ORACLE: spectral-theory/GaussValue.v : Un_cv_sandwich. -/
theorem Un_cv_sandwich (a b c : ℕ → ℝ) (L : ℝ) (N0 : ℕ) (ha : Tendsto a atTop (𝓝 L))
    (hc : Tendsto c atTop (𝓝 L)) (hmid : ∀ n, N0 ≤ n → a n ≤ b n ∧ b n ≤ c n) :
    Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hc
    (eventually_atTop.2 ⟨N0, fun n hn => (hmid n hn).1⟩)
    (eventually_atTop.2 ⟨N0, fun n hn => (hmid n hn).2⟩)

/-- ORACLE: spectral-theory/GaussValue.v : ratio_half_cv2. `(m+1)/(2m+1) → 1/2`. -/
theorem ratio_half_cv2 :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (2 * m + 1)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ + (2 * (2 * m + 1) : ℝ)⁻¹) atTop
      (𝓝 (2⁻¹ + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))))
  rw [add_zero, ← one_div] at h
  refine h.congr fun m => ?_
  have : (0 : ℝ) < 2 * m + 1 := by positivity
  field_simp
  ring

/-! ## The upper flank's limit -/

/-- ORACLE: spectral-theory/GaussValue.v : sqrt_wallis_2nm2_cv. `√n · W_{2(n−1)} → √π/2`. -/
theorem sqrt_wallis_2nm2_cv :
    Tendsto (fun n : ℕ => Real.sqrt n * Wallis (2 * (n - 1))) atTop (𝓝 (Real.sqrt π / 2)) := by
  apply Un_cv_unshift
  have ha := Un_cv_2n _ _ wallis_sqrt_cv
  have hr := (Real.continuous_sqrt.tendsto _).comp ratio_half_cv2
  have hm := hr.mul ha
  have hval : Real.sqrt (1 / 2) * Real.sqrt (π / 2) = Real.sqrt π / 2 := by
    rw [← Real.sqrt_mul (by norm_num), show 1 / 2 * (π / 2) = π / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hval] at hm
  refine hm.congr fun m => ?_
  simp only [Function.comp_apply]
  have hD : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [show m + 1 - 1 = m by omega, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2
  push_cast
  field_simp

/-! ## The squeeze -/

/-- `gauss_partial_cv` with mathlib's interval integral: `∫_0^{√n} e^{−x²} dx → √π/2`. -/
theorem gauss_partial_tendsto :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..Real.sqrt n, Real.exp (-x ^ 2)) atTop
      (𝓝 (Real.sqrt π / 2)) := by
  refine Un_cv_sandwich _ _ _ _ 1 sqrt_wallis_2np1_cv sqrt_wallis_2nm2_cv fun n hn => ⟨?_, ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← gauss_lower_wallis_all n]
    refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg _)
      ((GaussSubst.cont_gaussp n).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2)).intervalIntegrable _ _)
      fun x hx => gauss_lower_pt n x hn' ?_
    have h := pow_le_pow_left₀ hx.1 hx.2 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h
  · exact gauss_upper_bound n hn

/-- ORACLE: spectral-theory/GaussValue.v : gauss_partial_cv.
    `∫_0^{√n} e^{−x²} dx → √π/2`, for every family of Rocq witnesses. -/
theorem gauss_partial_cv
    (pr : ∀ n : ℕ, RiemannInt.Riemann_integrable (fun x => Real.exp (-x ^ 2)) 0 (Real.sqrt n)) :
    Tendsto (fun n => RiemannInt.RiemannInt (pr n)) atTop (𝓝 (Real.sqrt π / 2)) := by
  simp only [RiemannInt.RiemannInt_eq]
  exact gauss_partial_tendsto

/-! ## The improper integral -/

/-- ORACLE: spectral-theory/GaussValue.v : exp_sq. `x ↦ e^{−x²}`. -/
noncomputable def exp_sq (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- ORACLE: spectral-theory/GaussValue.v : cont_exp_sq. -/
theorem cont_exp_sq (x : ℝ) : ContinuousAt exp_sq x := by unfold exp_sq; fun_prop

/-- ORACLE: spectral-theory/GaussValue.v : exp_sq_int.
    (Rocq builds a `Riemann_integrable` witness; here mathlib's `IntervalIntegrable`.) -/
theorem exp_sq_int (a b : ℝ) : IntervalIntegrable exp_sq volume a b :=
  (continuous_iff_continuousAt.2 cont_exp_sq).intervalIntegrable a b

/-- ORACLE: spectral-theory/GaussValue.v : cv_infty_sqrt. `√k → ∞`. -/
theorem cv_infty_sqrt : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- `gauss_improper` in mathlib's language: `∫_0^A e^{−x²} dx → √π/2` as `A → ∞`. -/
theorem gauss_improper_tendsto :
    Tendsto (fun A => ∫ x in (0 : ℝ)..A, exp_sq x) atTop (𝓝 (Real.sqrt π / 2)) :=
  improper_welldef exp_sq exp_sq_int (fun _ _ => (Real.exp_pos _).le) (fun k => Real.sqrt k)
    _ (fun _ => Real.sqrt_nonneg _) cv_infty_sqrt gauss_partial_tendsto

/-- ORACLE: spectral-theory/GaussValue.v : gauss_improper.
    `∫_0^∞ e^{−x²} dx = √π/2` as a Rocq improper integral (`ImproperCv`). -/
theorem gauss_improper : ImproperCv exp_sq (Real.sqrt π / 2) :=
  (ImproperCv_iff _ _).2 gauss_improper_tendsto

/-- `gauss_improper` with the literal Rocq definition, for every witness `Hint`. -/
theorem gauss_improper_coq (Hint : ∀ a b, RiemannInt.Riemann_integrable exp_sq a b) :
    ImproperCv_coq exp_sq Hint (Real.sqrt π / 2) :=
  (ImproperCv_coq_iff _ _ _).2 gauss_improper_tendsto

/-- Graph edge: the Rocq value is mathlib's half-line Gaussian integral. -/
theorem gauss_improper_eq_integral_Ioi :
    ∫ x in Set.Ioi (0 : ℝ), exp_sq x = Real.sqrt π / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  exact h

/-- The full-line value `∫ e^{−x²} = √π` (mathlib's `integral_gaussian`). -/
theorem integral_gaussian_eq : ∫ x : ℝ, exp_sq x = Real.sqrt π := by
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  exact h

end TDLean.Spectral.GaussValue
