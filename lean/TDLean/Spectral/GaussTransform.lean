/-
  TDLean.Spectral.GaussTransform

  ORACLE: spectral-theory/GaussTransform.v

  WHAT IS PROVED. The cosine transform of the normalised Gaussian exists as a limit of
  symmetric partial integrals. With `fcos ξ x = e^{−πx²} cos(2πxξ)`,
  `S_transform ξ k = ∫_{−k}^{k} fcos ξ` and `Dseq k = ∫_{−k}^{k} e^{−πx²}`:
  * `cont_fcos`, `fcos_int`: continuity, integrability on every interval;
  * `abs_int_fcos_le`: `|∫_a^b fcos ξ| ≤ ∫_a^b e^{−πx²}` for `a ≤ b`;
  * `D_cv'`: `Dseq k → 1` (`GaussCauchy.D_cv`);
  * `transform_tail`, `transform_tail_sym`: `|S i − S j| ≤ |D i − D j|`;
  * `F_transform_cv`: `S_transform ξ k → F_transform ξ`.
  All 7 Rocq results and the 4 definitions ported. (This file is not the theta transformation
  formula; that is `TDLean.FE.Theta.Transform`.)

  TRANSCRIPTION. `RiemannInt` over `[a, b]` is `∫ x in a..b` for every witness
  (`RiemannInt.RiemannInt_eq`); Rocq's `Riemann_integrable` witnesses `fcos_int`,
  `exp_pi_int` become `IntervalIntegrable` (as in `GaussPiValue.exp_pi_int`), and
  `abs_int_fcos_le` drops its witness arguments. `continuity` is `Continuous`, `Un_cv` is
  `CoqReals.Un_cv` (`= Tendsto`, `Un_cv_iff`).
  Rocq defines `F_transform ξ` as the limit chosen by `cauchy_dominated_cv`; limits in ℝ are
  unique, so here `F_transform ξ` is defined directly as the Lebesgue integral
  `∫ x : ℝ, fcos ξ x`, and `F_transform_cv` proves it is the limit (so it is Rocq's value).

  MATHLIB IDENTIFICATIONS.
  * `F_transform_cv` is `MeasureTheory.intervalIntegral_tendsto_integral` for the integrable
    `fcos ξ` (dominated by `e^{−πx²}`, `integrable_exp_neg_mul_sq`).
  * `F_transform_eq : F_transform ξ = e^{−πξ²}` — the value the Rocq file leaves open — is
    `GaussFourier.cosine_transform_exp_pi` (mathlib's Gaussian Fourier transform,
    `fourierIntegral_gaussian`; not the banned `PoissonSummation`).
  * `abs_int_fcos_le` is `intervalIntegral.norm_integral_le_of_norm_le`.

  FINDINGS. All true as stated; nothing vacuous. `transform_tail`'s hypothesis `i ≤ j` is
  removed by `transform_tail_sym`, as in Rocq. Rocq "no new axioms (classical Reals only)";
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussCauchy
import TDLean.Spectral.GaussFourier

namespace TDLean.Spectral.GaussTransform

open Real Filter Topology MeasureTheory TDLean.Spectral.CoqReals TDLean.Spectral.GaussFull
  TDLean.Spectral.GaussPiValue

/-- ORACLE (definition): spectral-theory/GaussTransform.v : fcos. -/
noncomputable def fcos (xi : ℝ) : ℝ → ℝ := fun x => exp_pi x * Real.cos (2 * π * x * xi)

/-- ORACLE: spectral-theory/GaussTransform.v : cont_fcos. -/
theorem cont_fcos (xi : ℝ) : Continuous (fcos xi) := by
  unfold fcos exp_pi; fun_prop

/-- ORACLE: spectral-theory/GaussTransform.v : fcos_int.
(Rocq builds a `Riemann_integrable` witness; here `IntervalIntegrable`.) -/
theorem fcos_int (xi a b : ℝ) : IntervalIntegrable (fcos xi) volume a b :=
  (cont_fcos xi).intervalIntegrable a b

theorem abs_fcos_le (xi x : ℝ) : |fcos xi x| ≤ exp_pi x := by
  unfold fcos
  rw [abs_mul, abs_of_pos (show 0 < exp_pi x from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- ORACLE: spectral-theory/GaussTransform.v : abs_int_fcos_le.
`|∫_a^b fcos ξ| ≤ ∫_a^b e^{−πx²}` for `a ≤ b` (witnesses dropped: `RiemannInt_eq`). -/
theorem abs_int_fcos_le (xi a b : ℝ) (hab : a ≤ b) :
    |∫ x in a..b, fcos xi x| ≤ ∫ x in a..b, exp_pi x :=
  intervalIntegral.norm_integral_le_of_norm_le (f := fcos xi) hab
    (Eventually.of_forall fun x _ => abs_fcos_le xi x) (exp_pi_int a b)

/-- ORACLE (definition): spectral-theory/GaussTransform.v : S_transform. -/
noncomputable def S_transform (xi : ℝ) (k : ℕ) : ℝ := ∫ x in -(k : ℝ)..k, fcos xi x

/-- ORACLE (definition): spectral-theory/GaussTransform.v : Dseq. -/
noncomputable def Dseq (k : ℕ) : ℝ := ∫ x in -(k : ℝ)..k, exp_pi x

/-- ORACLE: spectral-theory/GaussTransform.v : D_cv'. -/
theorem D_cv' : Un_cv Dseq 1 := GaussCauchy.D_cv

/-- Splitting `∫_{−j}^{j} = ∫_{−j}^{−i} + ∫_{−i}^{i} + ∫_i^j`. -/
theorem split_sym (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) (i j : ℝ) :
    (∫ x in -j..j, f x) - ∫ x in -i..i, f x
      = (∫ x in -j..-i, f x) + ∫ x in i..j, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-j) (-i)) (hf (-i) j),
    ← intervalIntegral.integral_add_adjacent_intervals (hf (-i) i) (hf i j)]
  ring

/-- ORACLE: spectral-theory/GaussTransform.v : transform_tail. -/
theorem transform_tail (xi : ℝ) (i j : ℕ) (hij : i ≤ j) :
    |S_transform xi i - S_transform xi j| ≤ |Dseq i - Dseq j| := by
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hS := split_sym (fcos xi) (fcos_int xi) i j
  have hD := split_sym exp_pi exp_pi_int i j
  have h1 := abs_int_fcos_le xi (-(j : ℝ)) (-(i : ℝ)) (by linarith)
  have h2 := abs_int_fcos_le xi (i : ℝ) j hij'
  have hpos1 : 0 ≤ ∫ x in -(j : ℝ)..-(i : ℝ), exp_pi x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => (Real.exp_pos _).le
  have hpos2 : 0 ≤ ∫ x in (i : ℝ)..j, exp_pi x :=
    intervalIntegral.integral_nonneg hij' fun x _ => (Real.exp_pos _).le
  unfold S_transform Dseq
  rw [abs_sub_comm, hS, abs_sub_comm, hD, abs_of_nonneg (add_nonneg hpos1 hpos2)]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- ORACLE: spectral-theory/GaussTransform.v : transform_tail_sym. -/
theorem transform_tail_sym (xi : ℝ) (i j : ℕ) :
    |S_transform xi i - S_transform xi j| ≤ |Dseq i - Dseq j| := by
  rcases le_total i j with h | h
  · exact transform_tail xi i j h
  · rw [abs_sub_comm, abs_sub_comm (Dseq i)]; exact transform_tail xi j i h

/-- `fcos ξ` is Lebesgue integrable on ℝ (dominated by `e^{−πx²}`). -/
theorem integrable_fcos (xi : ℝ) : Integrable (fcos xi) := by
  have hg : Integrable exp_pi := by
    have := integrable_exp_neg_mul_sq (b := π) pi_pos
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [exp_pi, neg_mul]
  refine hg.mono (cont_fcos xi).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < exp_pi x from Real.exp_pos _)]
  exact abs_fcos_le xi x

/-- ORACLE (definition): spectral-theory/GaussTransform.v : F_transform.
Rocq: the limit of `S_transform ξ` chosen by `cauchy_dominated_cv`. Here the Lebesgue
integral, which `F_transform_cv` shows is that limit. -/
noncomputable def F_transform (xi : ℝ) : ℝ := ∫ x : ℝ, fcos xi x

/-- ORACLE: spectral-theory/GaussTransform.v : F_transform_cv.
`∫_{−k}^{k} e^{−πx²} cos(2πxξ) dx → F_transform ξ`. -/
theorem F_transform_cv (xi : ℝ) : Un_cv (S_transform xi) (F_transform xi) := by
  rw [Un_cv_iff]
  exact intervalIntegral_tendsto_integral (integrable_fcos xi)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

/-- Rocq's existence statement, with Rocq's form of the limit (`cauchy_dominated_cv`). -/
theorem S_transform_converges (xi : ℝ) : ∃ l, Tendsto (S_transform xi) atTop (𝓝 l) :=
  GaussCauchy.cauchy_dominated_cv _ Dseq 1 (transform_tail_sym xi) ((Un_cv_iff _ _).1 D_cv')

/-- Beyond Rocq: the transform's value, `F(ξ) = e^{−πξ²}` (`GaussFourier`). -/
theorem F_transform_eq (xi : ℝ) : F_transform xi = exp_pi xi :=
  GaussFourier.cosine_transform_exp_pi xi

/-- Beyond Rocq: `∫_{−k}^{k} e^{−πx²} cos(2πxξ) dx → e^{−πξ²}`. -/
theorem S_transform_tendsto (xi : ℝ) : Tendsto (S_transform xi) atTop (𝓝 (exp_pi xi)) := by
  rw [← F_transform_eq, ← Un_cv_iff]; exact F_transform_cv xi

end TDLean.Spectral.GaussTransform
