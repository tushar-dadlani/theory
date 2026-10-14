/-
  TDLean.Spectral.GaussLeibnizCVU

  ORACLE: spectral-theory/GaussLeibnizCVU.v

  WHAT THE ROCQ FILE PROVES ("Leibniz-gap Phase 3"). The whole-line Gaussian cosine transform
  `F(ξ) = ∫_ℝ e^{−πx²} cos(2πxξ) dx` (`GaussTransform.F_transform`) is differentiable with
  `F'(ξ) = g(ξ) = ∫_ℝ −2πx e^{−πx²} sin(2πxξ) dx` (`GaussDerivValue.g_deriv`): `fourier_deriv`.
  The Rocq route is the stdlib interchange theorem `derivable_pt_lim_CVU` on the unit ball at
  `ξ`: the partial transforms `S_transform ξ n` have derivatives `S_deriv ξ n`
  (`GaussLeibniz.leibniz_bounded`), converge pointwise (`F_transform_cv`), the derivatives
  converge uniformly (`g_deriv_cvu`), and each `S_deriv · n` is continuous because it is
  Lipschitz in the parameter (`S_deriv_lip`, `S_deriv_cont`) with constant
  `∫_{−n}^{n} mbnd`, `mbnd x = e^{−πx²}(2πx)²` (`mbnd`, `cont_mbnd`, `mbnd_int`,
  `fsin_diff_bound`), and Lipschitz implies continuous (`lipschitz_continuity`).
  All 7 Rocq results and the definition `mbnd` are ported.

  TRANSCRIPTION. `continuity_pt f y` is `ContinuousAt f y`, `continuity` is `Continuous`,
  `derivable_pt_lim` is `HasDerivAt` (`CoqReals.continuity_pt_iff`, `continuity_iff`,
  `derivable_pt_lim_iff`). `mbnd_int` (a Rocq `Riemann_integrable` witness, a `Type`) is a
  `noncomputable def` built by `GaussDerivValue.riemann_integrable_of_continuous`;
  `RiemannInt (mbnd_int a b) = ∫ x in a..b, mbnd x` (`RiemannInt.RiemannInt_eq`), and
  `S_deriv_lip` is stated with the Rocq `RiemannInt` (`S_deriv_lip_integral`: with `∫`).
  `fourier_deriv_coq` is the literal Rocq `derivable_pt_lim` form.

  MATHLIB IDENTIFICATIONS. `fourier_deriv` is wave 7's
  `GaussDerivValue.hasDerivAt_cosine_transform` (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  differentiation under the Lebesgue integral); the Rocq route itself is mathlib's
  `hasDerivAt_of_tendstoUniformly` (the stdlib `derivable_pt_lim_CVU`), proved here as
  `fourier_deriv_via_uniform` from `leibniz_bounded`, `F_transform_cv` and
  `GaussDerivValue.tendstoUniformly_S_deriv` — continuity of the `S_deriv · n` is not even
  needed for mathlib's version. `S_deriv_lip` is `intervalIntegral.norm_integral_le_of_norm_le`
  with `Real.abs_sin_sub_sin_le`; `S_deriv_lip` gives `LipschitzWith`
  (`S_deriv_lipschitzWith`). The value `F'(ξ) = −2πξ e^{−πξ²}` is `GaussDerivValue.g_deriv_eq`.

  FINDINGS. All true as stated; nothing vacuous. `lipschitz_continuity` holds without
  `0 ≤ K` (`lipschitz_continuity'`). Rocq "no new axioms (classical Reals only)"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussLeibniz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace TDLean.Spectral.GaussLeibnizCVU

open Real Filter Topology MeasureTheory TDLean.Spectral.GaussPiValue
  TDLean.Spectral.GaussTransform TDLean.Spectral.GaussDerivValue TDLean.Spectral.RiemannInt

/-! ## Lipschitz ⇒ continuity -/

/-- Lipschitz at `y` with any constant gives continuity at `y`. -/
theorem lipschitz_continuity' (f : ℝ → ℝ) (y K : ℝ)
    (hlip : ∀ x, |f x - f y| ≤ K * |x - y|) : ContinuousAt f y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (|K| + 1), by positivity, fun {x} hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  calc |f x - f y| ≤ K * |x - y| := hlip x
    _ ≤ |K| * |x - y| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
    _ ≤ (|K| + 1) * |x - y| := by nlinarith [abs_nonneg (x - y)]
    _ < (|K| + 1) * (ε / (|K| + 1)) := by
        exact mul_lt_mul_of_pos_left hx (by positivity)
    _ = ε := by field_simp

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : lipschitz_continuity.
`|f x − f y| ≤ K|x − y|` for all `x` (`K ≥ 0`) gives continuity at `y`. -/
theorem lipschitz_continuity (f : ℝ → ℝ) (y K : ℝ) (_hK : 0 ≤ K)
    (hlip : ∀ x, |f x - f y| ≤ K * |x - y|) : ContinuousAt f y :=
  lipschitz_continuity' f y K hlip

/-- `lipschitz_continuity` with Rocq's `continuity_pt`. -/
theorem lipschitz_continuity_coq (f : ℝ → ℝ) (y K : ℝ) (hK : 0 ≤ K)
    (hlip : ∀ x, |f x - f y| ≤ K * |x - y|) : CoqReals.continuity_pt f y :=
  (CoqReals.continuity_pt_iff f y).2 (lipschitz_continuity f y K hK hlip)

/-! ## The Lipschitz-constant integrand -/

/-- ORACLE (definition): spectral-theory/GaussLeibnizCVU.v : mbnd.
`mbnd x = e^{−πx²}(2πx)²`. -/
noncomputable def mbnd (x : ℝ) : ℝ := exp_pi x * (2 * π * x) ^ 2

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : cont_mbnd. -/
theorem cont_mbnd : Continuous mbnd := by unfold mbnd exp_pi; fun_prop

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : mbnd_int.
A Rocq `Riemann_integrable` witness for `mbnd` on every interval (either orientation). -/
noncomputable def mbnd_int (a b : ℝ) : Riemann_integrable mbnd a b :=
  riemann_integrable_of_continuous cont_mbnd a b

theorem mbnd_nonneg (x : ℝ) : 0 ≤ mbnd x :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : fsin_diff_bound.
`|fsin s x − fsin y x| ≤ mbnd x · |s − y|`. -/
theorem fsin_diff_bound (y s x : ℝ) : |fsin s x - fsin y x| ≤ mbnd x * |s - y| := by
  have hsin := Real.abs_sin_sub_sin_le (2 * π * x * s) (2 * π * x * y)
  have he : fsin s x - fsin y x =
      -(2 * π * x * exp_pi x) * (sin (2 * π * x * s) - sin (2 * π * x * y)) := by
    simp only [fsin]; ring
  have hpos : 0 < exp_pi x := Real.exp_pos _
  rw [he, abs_mul, show 2 * π * x * s - 2 * π * x * y = (2 * π * x) * (s - y) by ring,
    abs_mul] at *
  rw [abs_neg, abs_mul (2 * π * x), abs_of_pos hpos]
  calc |2 * π * x| * exp_pi x * |sin (2 * π * x * s) - sin (2 * π * x * y)|
      ≤ |2 * π * x| * exp_pi x * (|2 * π * x| * |s - y|) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = mbnd x * |s - y| := by
        unfold mbnd; rw [← sq_abs (2 * π * x)]; ring

/-! ## `S_deriv · n` is Lipschitz, hence continuous -/

/-- `S_deriv_lip` with the interval integral as the constant. -/
theorem S_deriv_lip_integral (n : ℕ) (y s : ℝ) :
    |S_deriv s n - S_deriv y n| ≤ (∫ x in -(n : ℝ)..n, mbnd x) * |s - y| := by
  have hn : -(n : ℝ) ≤ n := by have := n.cast_nonneg (α := ℝ); linarith
  rw [S_deriv_eq, S_deriv_eq, ← intervalIntegral.integral_sub (fsin_int' s) (fsin_int' y),
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le (f := fun x => fsin s x - fsin y x)
    (g := fun x => mbnd x * |s - y|) hn
    (ae_of_all _ fun x _ => by rw [Real.norm_eq_abs]; exact fsin_diff_bound y s x) ?_
  exact (cont_mbnd.mul continuous_const).intervalIntegrable _ _
where
  fsin_int' (ξ : ℝ) : IntervalIntegrable (fsin ξ) volume (-(n : ℝ)) n :=
    (cont_fsin ξ).intervalIntegrable _ _

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : S_deriv_lip.
`|S_deriv s n − S_deriv y n| ≤ (∫_{−n}^{n} mbnd) · |s − y|` (the Rocq `RiemannInt` of the
witness `mbnd_int`). -/
theorem S_deriv_lip (n : ℕ) (y s : ℝ) :
    |S_deriv s n - S_deriv y n| ≤ RiemannInt (mbnd_int (-(n : ℝ)) n) * |s - y| := by
  rw [RiemannInt_eq]; exact S_deriv_lip_integral n y s

theorem integral_mbnd_nonneg (n : ℕ) : 0 ≤ ∫ x in -(n : ℝ)..n, mbnd x :=
  intervalIntegral.integral_nonneg (by have := n.cast_nonneg (α := ℝ); linarith)
    fun x _ => mbnd_nonneg x

/-- `S_deriv · n` is globally Lipschitz (mathlib `LipschitzWith`). -/
theorem S_deriv_lipschitzWith (n : ℕ) :
    LipschitzWith ⟨_, integral_mbnd_nonneg n⟩ (fun s => S_deriv s n) :=
  LipschitzWith.of_dist_le_mul fun s y => by
    rw [Real.dist_eq, Real.dist_eq]; exact S_deriv_lip_integral n y s

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : S_deriv_cont. -/
theorem S_deriv_cont (n : ℕ) : Continuous fun s => S_deriv s n :=
  continuous_iff_continuousAt.2 fun y =>
    lipschitz_continuity _ y _ (integral_mbnd_nonneg n) fun s => S_deriv_lip_integral n y s

/-! ## `F'(ξ) = g(ξ)` -/

/-- ORACLE: spectral-theory/GaussLeibnizCVU.v : fourier_deriv.
The Gaussian cosine transform `F` has derivative `g_deriv ξ` at every `ξ`
(wave 7's `GaussDerivValue.hasDerivAt_cosine_transform`). -/
theorem fourier_deriv (xi : ℝ) : HasDerivAt F_transform (g_deriv xi) xi :=
  hasDerivAt_cosine_transform xi

/-- `fourier_deriv` by the Rocq route: termwise derivatives (`leibniz_bounded`), pointwise
convergence (`F_transform_cv`), uniform convergence of the derivatives
(`tendstoUniformly_S_deriv`), via mathlib's `hasDerivAt_of_tendstoUniformly`. -/
theorem fourier_deriv_via_uniform (xi : ℝ) : HasDerivAt F_transform (g_deriv xi) xi := by
  refine hasDerivAt_of_tendstoUniformly (f := fun n s => S_transform s n)
    (f' := fun n s => S_deriv s n) tendstoUniformly_S_deriv
    (Eventually.of_forall fun n x => ?_) (fun x => (CoqReals.Un_cv_iff _ _).1
      (F_transform_cv x)) xi
  change HasDerivAt (fun s => S_transform s n) (S_deriv x n) x
  rw [S_deriv_eq]
  exact GaussLeibniz.leibniz_bounded (n : ℝ) x n.cast_nonneg

/-- `fourier_deriv` in the literal Rocq form (`derivable_pt_lim`). -/
theorem fourier_deriv_coq (xi : ℝ) : CoqReals.derivable_pt_lim F_transform xi (g_deriv xi) :=
  (CoqReals.derivable_pt_lim_iff _ _ _).2 (fourier_deriv xi)

end TDLean.Spectral.GaussLeibnizCVU
