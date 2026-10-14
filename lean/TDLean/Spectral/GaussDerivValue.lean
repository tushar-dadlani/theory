/-
  TDLean.Spectral.GaussDerivValue

  ORACLE: spectral-theory/GaussDerivValue.v

  WHAT THE ROCQ FILE PROVES. The "sin side" of the Gaussian Leibniz-gap plan. With
  `fsin ξ x = −2πx·e^{−πx²}·sin(2πxξ)` (the `ξ`-derivative of `e^{−πx²} cos(2πxξ)`):
  * helpers: `exp_pi` is even (`exp_pi_even`), `fsin ξ` and `x ↦ −2πx e^{−πx²}` are continuous
    (`cont_fsin`, `cont_neg_deriv_integrand`), `fsin ξ` is Riemann integrable on every interval
    (`fsin_int`), `(e^{−πx²})' = −2πx e^{−πx²}` (`dexp_pi'`), and
    `∫_a^b −2πx e^{−πx²} = e^{−πb²} − e^{−πa²}` (`gauss_deriv_ftc2`);
  * `|∫_a^b fsin ξ| ≤ e^{−πa²} − e^{−πb²}` on `0 ≤ a ≤ b` and `≤ e^{−πb²} − e^{−πa²}` on
    `a ≤ b ≤ 0` (`abs_int_fsin_pos`, `abs_int_fsin_neg`);
  * the partial integrals `S_deriv ξ k = ∫_{−k}^{k} fsin ξ` satisfy
    `|S_deriv ξ i − S_deriv ξ j| ≤ |2e^{−πi²} − 2e^{−πj²}|` (`deriv_tail`, `deriv_tail_sym`),
    so they converge (`g_deriv_cv`, through `GaussCauchy.cauchy_dominated_cv`; `Lg`, `E2_cv`
    are the limit of `2e^{−πk²}`), and the convergence is uniform in `ξ`
    (`deriv_uniform_tail`, `g_deriv_cvu`).
  All 13 Rocq lemmas/theorems (and the definitions `fsin`, `S_deriv`, `Lg`, `g_deriv`) are
  ported.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt`, `continuity` is `Continuous`, `Un_cv` is
  `Tendsto · atTop (𝓝 ·)` (`DICTIONARY.md`). `Riemann_integrable` is the repository's literal
  `RiemannInt.Riemann_integrable` (a `Type`); the witness `fsin_int` is built from
  `RiemannSumGeneral.riemann_integrable_of_continuousOn` and, for `b < a`, the Rocq
  `RiemannInt_P1` swap (`riemannSwap` below). `RiemannInt pr = ∫ x in a..b`
  for every witness (`RiemannInt.RiemannInt_eq`), so `S_deriv ξ k = ∫ x in -k..k, fsin ξ x`
  (`S_deriv_eq`). `proj1_sig` of a `{ l | … }` is `Classical.choose` of the `∃`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). `fsin ξ` is Lebesgue integrable on `ℝ`
  (`integrable_fsin`) and `g_deriv ξ = ∫ x : ℝ, fsin ξ x` (`g_deriv_eq_integral`, via
  `intervalIntegral_tendsto_integral`). Differentiating the cosine transform under the
  integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, dominated by `2π|x|e^{−πx²}`)
  gives `HasDerivAt (η ↦ ∫ e^{−πx²} cos(2πxη)) (g_deriv ξ) ξ`
  (`hasDerivAt_cosine_transform`), and with `GaussFourier.cosine_transform_exp_pi`
  the closed form `g_deriv ξ = −2πξ·e^{−πξ²}` (`g_deriv_eq`) — the step the Rocq header
  leaves to "Phase 3". `Lg = 0` (`Lg_eq_zero`, `GaussCauchy.E_tendsto_zero`), so the uniform
  tail is `|S_deriv ξ n − g_deriv ξ| ≤ 2e^{−πn²}` (`deriv_uniform_tail'`), and `g_deriv_cvu`
  is mathlib's `TendstoUniformly` (`tendstoUniformly_S_deriv`).

  FINDINGS. All true as stated, nothing vacuous. `fsin ξ` is even in `x`
  (`fsin_even`). Rocq "no new axioms (classical Reals only)"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussCauchy
import TDLean.Spectral.GaussFourier
import TDLean.Spectral.RiemannSumGeneral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace TDLean.Spectral.GaussDerivValue

open Real Filter Topology MeasureTheory Set TDLean.Spectral.GaussPiValue
  TDLean.Spectral.GaussDeriv TDLean.Spectral.GaussCauchy TDLean.Spectral.RiemannInt

/-! ## Rocq's `RiemannInt_P1`: swapping the endpoints of a witness -/

/-- A step function on `[a, b]` is one on `[b, a]` (`adapted_couple` uses `min`/`max`). -/
def stepSwap {a b : ℝ} (φ : StepFun a b) : StepFun b a :=
  ⟨φ.fe, φ.subdivision, φ.subdivision_val, by
    have h := φ.pre
    unfold adapted_couple at h ⊢
    rwa [min_comm, max_comm]⟩

theorem abs_RiemannInt_SF_swap {a b : ℝ} (φ : StepFun a b) :
    |RiemannInt_SF (stepSwap φ)| = |RiemannInt_SF φ| := by
  unfold RiemannInt_SF stepSwap
  split_ifs <;> simp [abs_neg]

/-- Rocq `RiemannInt_P1`: a witness on `[a, b]` gives one on `[b, a]`. -/
def riemannSwap {f : ℝ → ℝ} {a b : ℝ} (pr : Riemann_integrable f a b) :
    Riemann_integrable f b a := fun ε hε =>
  ⟨(stepSwap (pr ε hε).1.1, stepSwap (pr ε hε).1.2),
    fun t ht => (pr ε hε).2.1 t (by rwa [min_comm, max_comm]),
    by rw [abs_RiemannInt_SF_swap]; exact (pr ε hε).2.2⟩

/-- A function continuous on `ℝ` is Rocq-Riemann integrable on every interval. -/
noncomputable def riemann_integrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Riemann_integrable f a b :=
  if h : a ≤ b then RiemannSumGeneral.riemann_integrable_of_continuousOn h hf.continuousOn
  else riemannSwap (RiemannSumGeneral.riemann_integrable_of_continuousOn (le_of_not_ge h)
    hf.continuousOn)

/-! ## The derivative integrand -/

/-- ORACLE (definition): spectral-theory/GaussDerivValue.v : fsin.
`fsin ξ x = −2πx·e^{−πx²}·sin(2πxξ)`. -/
noncomputable def fsin (ξ : ℝ) : ℝ → ℝ := fun x => -(2 * π * x * exp_pi x) * sin (2 * π * x * ξ)

/-- ORACLE: spectral-theory/GaussDerivValue.v : exp_pi_even. -/
theorem exp_pi_even (x : ℝ) : exp_pi (-x) = exp_pi x := by unfold exp_pi; ring_nf

/-- `fsin ξ` is even in `x`. -/
theorem fsin_even (ξ x : ℝ) : fsin ξ (-x) = fsin ξ x := by
  simp only [fsin, exp_pi_even]
  rw [show 2 * π * -x * ξ = -(2 * π * x * ξ) by ring, Real.sin_neg]; ring

/-- ORACLE: spectral-theory/GaussDerivValue.v : cont_fsin. -/
theorem cont_fsin (ξ : ℝ) : Continuous (fsin ξ) := by unfold fsin exp_pi; fun_prop

/-- ORACLE: spectral-theory/GaussDerivValue.v : fsin_int.
A Rocq `Riemann_integrable` witness for `fsin ξ` on every interval (either orientation). -/
noncomputable def fsin_int (ξ a b : ℝ) : Riemann_integrable (fsin ξ) a b :=
  riemann_integrable_of_continuous (cont_fsin ξ) a b

/-- ORACLE: spectral-theory/GaussDerivValue.v : dexp_pi'. -/
theorem dexp_pi' (x : ℝ) : HasDerivAt exp_pi (-(2 * π * x * exp_pi x)) x := by
  convert dexp_pi x using 1; ring

/-- ORACLE: spectral-theory/GaussDerivValue.v : cont_neg_deriv_integrand. -/
theorem cont_neg_deriv_integrand : Continuous fun x => -(2 * π * x * exp_pi x) :=
  cont_deriv_integrand.neg

/-- `∫_a^b −2πx e^{−πx²} = e^{−πb²} − e^{−πa²}` for all `a, b`. -/
theorem neg_deriv_integral (a b : ℝ) :
    ∫ x in a..b, -(2 * π * x * exp_pi x) = exp_pi b - exp_pi a := by
  rw [intervalIntegral.integral_neg, gauss_deriv_integral]; ring

/-- ORACLE: spectral-theory/GaussDerivValue.v : gauss_deriv_ftc2. Every witness. -/
theorem gauss_deriv_ftc2 (a b : ℝ)
    (pr : Riemann_integrable (fun x => -(2 * π * x * exp_pi x)) a b) (_hab : a ≤ b) :
    RiemannInt pr = exp_pi b - exp_pi a := by
  rw [RiemannInt_eq, neg_deriv_integral]

/-! ## Bounds on sign-definite intervals -/

theorem norm_fsin_le (ξ x : ℝ) : ‖fsin ξ x‖ ≤ ‖2 * π * x * exp_pi x‖ := by
  rw [fsin, norm_mul, norm_neg]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_sin_le_one _)

/-- Interval-integral form of `abs_int_fsin_pos`. -/
theorem abs_integral_fsin_pos (ξ a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ x in a..b, fsin ξ x| ≤ exp_pi a - exp_pi b := by
  rw [← gauss_deriv_integral, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le (f := fsin ξ) hab (ae_of_all _ fun x hx => ?_)
    (cont_deriv_integrand.intervalIntegrable (μ := volume) a b)
  refine (norm_fsin_le ξ x).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  have : 0 ≤ exp_pi x := (Real.exp_pos _).le
  have : 0 ≤ x := ha.trans hx.1.le
  positivity

/-- ORACLE: spectral-theory/GaussDerivValue.v : abs_int_fsin_pos. Every witness. -/
theorem abs_int_fsin_pos (ξ a b : ℝ) (prF : Riemann_integrable (fsin ξ) a b) (ha : 0 ≤ a)
    (hab : a ≤ b) : |RiemannInt prF| ≤ exp_pi a - exp_pi b := by
  rw [RiemannInt_eq]; exact abs_integral_fsin_pos ξ a b ha hab

/-- Interval-integral form of `abs_int_fsin_neg`. -/
theorem abs_integral_fsin_neg (ξ a b : ℝ) (hb : b ≤ 0) (hab : a ≤ b) :
    |∫ x in a..b, fsin ξ x| ≤ exp_pi b - exp_pi a := by
  rw [← neg_deriv_integral, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le (f := fsin ξ) hab (ae_of_all _ fun x hx => ?_)
    (cont_neg_deriv_integrand.intervalIntegrable (μ := volume) a b)
  refine (norm_fsin_le ξ x).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos]
  have : 0 ≤ exp_pi x := (Real.exp_pos _).le
  have : x ≤ 0 := hx.2.trans hb
  have : 2 * π * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  exact mul_nonpos_of_nonpos_of_nonneg this (by assumption)

/-- ORACLE: spectral-theory/GaussDerivValue.v : abs_int_fsin_neg. Every witness. -/
theorem abs_int_fsin_neg (ξ a b : ℝ) (prF : Riemann_integrable (fsin ξ) a b) (hb : b ≤ 0)
    (hab : a ≤ b) : |RiemannInt prF| ≤ exp_pi b - exp_pi a := by
  rw [RiemannInt_eq]; exact abs_integral_fsin_neg ξ a b hb hab

/-! ## Partial integrals, the tail bound, and the value -/

/-- ORACLE (definition): spectral-theory/GaussDerivValue.v : S_deriv.
`S_deriv ξ k = ∫_{−k}^{k} fsin ξ` (Rocq: `RiemannInt` of the witness `fsin_int`). -/
noncomputable def S_deriv (ξ : ℝ) (k : ℕ) : ℝ := RiemannInt (fsin_int ξ (-(k : ℝ)) k)

theorem S_deriv_eq (ξ : ℝ) (k : ℕ) : S_deriv ξ k = ∫ x in -(k : ℝ)..k, fsin ξ x :=
  RiemannInt_eq _

/-- ORACLE: spectral-theory/GaussDerivValue.v : deriv_tail. -/
theorem deriv_tail (ξ : ℝ) (i j : ℕ) (hij : i ≤ j) :
    |S_deriv ξ i - S_deriv ξ j| ≤ |2 * exp_pi i - 2 * exp_pi j| := by
  have hAB : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hA0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hint : ∀ a b : ℝ, IntervalIntegrable (fsin ξ) volume a b :=
    fun a b => (cont_fsin ξ).intervalIntegrable a b
  have hsplit : (∫ x in -(j : ℝ)..j, fsin ξ x) = (∫ x in -(j : ℝ)..-(i : ℝ), fsin ξ x) +
      (∫ x in -(i : ℝ)..i, fsin ξ x) + ∫ x in (i : ℝ)..j, fsin ξ x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have h1 := abs_integral_fsin_neg ξ (-(j : ℝ)) (-(i : ℝ)) (by linarith) (by linarith)
  have h2 := abs_integral_fsin_pos ξ i j hA0 hAB
  rw [exp_pi_even, exp_pi_even] at h1
  have hdec := exp_pi_decr _ _ hA0 hAB
  rw [S_deriv_eq, S_deriv_eq, hsplit,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 * exp_pi i - 2 * exp_pi j by linarith)]
  have := abs_add_le (∫ x in -(j : ℝ)..-(i : ℝ), fsin ξ x) (∫ x in (i : ℝ)..j, fsin ξ x)
  have e : (∫ x in -(i : ℝ)..i, fsin ξ x) - ((∫ x in -(j : ℝ)..-(i : ℝ), fsin ξ x) +
      (∫ x in -(i : ℝ)..i, fsin ξ x) + ∫ x in (i : ℝ)..j, fsin ξ x) =
      -((∫ x in -(j : ℝ)..-(i : ℝ), fsin ξ x) + ∫ x in (i : ℝ)..j, fsin ξ x) := by ring
  rw [e, abs_neg]
  linarith

/-- ORACLE: spectral-theory/GaussDerivValue.v : deriv_tail_sym. -/
theorem deriv_tail_sym (ξ : ℝ) (i j : ℕ) :
    |S_deriv ξ i - S_deriv ξ j| ≤ |2 * exp_pi i - 2 * exp_pi j| := by
  rcases le_total i j with h | h
  · exact deriv_tail ξ i j h
  · rw [abs_sub_comm, abs_sub_comm (2 * exp_pi i)]; exact deriv_tail ξ j i h

/-- ORACLE (definition): spectral-theory/GaussDerivValue.v : Lg.
`2 ·` the limit of `e^{−πk²}` chosen by `GaussCauchy.E_cv`. -/
noncomputable def Lg : ℝ := 2 * Classical.choose E_cv

/-- ORACLE: spectral-theory/GaussDerivValue.v : E2_cv. -/
theorem E2_cv : Tendsto (fun k : ℕ => 2 * exp_pi k) atTop (𝓝 Lg) :=
  (Classical.choose_spec E_cv).const_mul 2

/-- Beyond Rocq: `Lg = 0`. -/
theorem Lg_eq_zero : Lg = 0 := by
  have h := tendsto_nhds_unique (Classical.choose_spec E_cv) E_tendsto_zero
  rw [Lg, h, mul_zero]

/-- ORACLE (definition): spectral-theory/GaussDerivValue.v : g_deriv.
The limit of `S_deriv ξ k`, chosen through `GaussCauchy.cauchy_dominated_cv`. -/
noncomputable def g_deriv (ξ : ℝ) : ℝ :=
  Classical.choose (cauchy_dominated_cv (S_deriv ξ) (fun k => 2 * exp_pi k) Lg
    (deriv_tail_sym ξ) E2_cv)

/-- ORACLE: spectral-theory/GaussDerivValue.v : g_deriv_cv. -/
theorem g_deriv_cv (ξ : ℝ) : Tendsto (S_deriv ξ) atTop (𝓝 (g_deriv ξ)) :=
  Classical.choose_spec (cauchy_dominated_cv (S_deriv ξ) (fun k => 2 * exp_pi k) Lg
    (deriv_tail_sym ξ) E2_cv)

/-- `g_deriv_cv` with Rocq's `Un_cv`. -/
theorem g_deriv_cv_coq (ξ : ℝ) : CoqReals.Un_cv (S_deriv ξ) (g_deriv ξ) :=
  (CoqReals.Un_cv_iff _ _).2 (g_deriv_cv ξ)

/-! ## The `ξ`-uniform tail -/

/-- ORACLE: spectral-theory/GaussDerivValue.v : deriv_uniform_tail. -/
theorem deriv_uniform_tail (ξ : ℝ) (n : ℕ) :
    |S_deriv ξ n - g_deriv ξ| ≤ |2 * exp_pi n - Lg| := by
  refine le_of_tendsto_of_tendsto (((g_deriv_cv ξ).const_sub (S_deriv ξ n)).abs)
    ((E2_cv.const_sub (2 * exp_pi n)).abs) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact deriv_tail ξ n m hm

/-- Beyond Rocq (`Lg = 0`): `|S_deriv ξ n − g_deriv ξ| ≤ 2e^{−πn²}`. -/
theorem deriv_uniform_tail' (ξ : ℝ) (n : ℕ) : |S_deriv ξ n - g_deriv ξ| ≤ 2 * exp_pi n := by
  have h := deriv_uniform_tail ξ n
  have h0 : 0 ≤ 2 * exp_pi n := by unfold exp_pi; positivity
  rwa [Lg_eq_zero, sub_zero, abs_of_nonneg h0] at h

/-- ORACLE: spectral-theory/GaussDerivValue.v : g_deriv_cvu. -/
theorem g_deriv_cvu (ε : ℝ) (hε : ε > 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ ξ, |g_deriv ξ - S_deriv ξ n| < ε := by
  have h : Tendsto (fun n : ℕ => |2 * exp_pi n - Lg|) atTop (𝓝 0) := by
    simpa using (E2_cv.sub_const Lg).abs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  exact ⟨N, fun n hn ξ => by
    rw [abs_sub_comm]; exact (deriv_uniform_tail ξ n).trans_lt (hN n hn)⟩

/-- `g_deriv_cvu` is mathlib's uniform convergence. -/
theorem tendstoUniformly_S_deriv :
    TendstoUniformly (fun n ξ => S_deriv ξ n) g_deriv atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := g_deriv_cvu ε hε
  filter_upwards [eventually_ge_atTop N] with n hn ξ
  rw [Real.dist_eq]; exact hN n hn ξ

/-! ## mathlib: the value `g_deriv ξ = ∫ fsin ξ = −2πξ e^{−πξ²}` -/

theorem integrable_deriv_integrand : Integrable fun x : ℝ => 2 * π * x * exp_pi x := by
  have := (integrable_mul_exp_neg_mul_sq pi_pos).const_mul (2 * π)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [exp_pi, neg_mul]; ring

/-- `fsin ξ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_fsin (ξ : ℝ) : Integrable (fsin ξ) :=
  integrable_deriv_integrand.norm.mono' (cont_fsin ξ).aestronglyMeasurable
    (ae_of_all _ fun x => norm_fsin_le ξ x)

/-- `g_deriv ξ` is the Lebesgue integral `∫ x : ℝ, fsin ξ x`. -/
theorem g_deriv_eq_integral (ξ : ℝ) : g_deriv ξ = ∫ x : ℝ, fsin ξ x := by
  have h := intervalIntegral_tendsto_integral (integrable_fsin ξ)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique (g_deriv_cv ξ) ?_
  have e : S_deriv ξ = fun i : ℕ => ∫ x in -(i : ℝ)..i, fsin ξ x := funext (S_deriv_eq ξ)
  rw [e]; simpa only [Function.comp_def] using h

theorem integrable_exp_pi : Integrable exp_pi := by
  refine (integrable_exp_neg_mul_sq pi_pos).congr (Eventually.of_forall fun x => ?_)
  simp only [exp_pi, neg_mul]

theorem hasDerivAt_cos_integrand (x η : ℝ) :
    HasDerivAt (fun η => exp_pi x * Real.cos (2 * π * x * η)) (fsin η x) η := by
  have h : HasDerivAt (fun η => 2 * π * x * η) (2 * π * x) η := by
    simpa using (hasDerivAt_id η).const_mul (2 * π * x)
  convert h.cos.const_mul (exp_pi x) using 1
  simp only [fsin]; ring

/-- **Differentiation under the integral**: the Gaussian cosine transform has derivative
`g_deriv ξ` (the Rocq "Phase 3" target). -/
theorem hasDerivAt_cosine_transform (ξ : ℝ) :
    HasDerivAt (fun η => ∫ x : ℝ, exp_pi x * Real.cos (2 * π * x * η)) (g_deriv ξ) ξ := by
  rw [g_deriv_eq_integral]
  have hcont : ∀ η, Continuous fun x => exp_pi x * Real.cos (2 * π * x * η) := fun η => by
    unfold exp_pi; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := ξ)
    (F := fun η x => exp_pi x * Real.cos (2 * π * x * η)) (F' := fun η x => fsin η x)
    (bound := fun x => ‖2 * π * x * exp_pi x‖) Filter.univ_mem
    (Eventually.of_forall fun η => (hcont η).aestronglyMeasurable) ?_
    (cont_fsin ξ).aestronglyMeasurable (ae_of_all _ fun x η _ => norm_fsin_le η x)
    integrable_deriv_integrand.norm
    (ae_of_all _ fun x η _ => hasDerivAt_cos_integrand x η)).2
  refine integrable_exp_pi.mono' (hcont ξ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hpos : 0 < exp_pi x := Real.exp_pos _
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hpos]
  exact mul_le_of_le_one_right hpos.le (by simpa using abs_cos_le_one _)

/-- **The value**: `g_deriv ξ = ∫ −2πx e^{−πx²} sin(2πxξ) dx = −2πξ·e^{−πξ²}`. -/
theorem g_deriv_eq (ξ : ℝ) : g_deriv ξ = -(2 * π * ξ) * exp_pi ξ := by
  have h := hasDerivAt_cosine_transform ξ
  simp only [GaussFourier.cosine_transform_exp_pi] at h
  exact h.unique (dexp_pi ξ)

/-- Non-vacuity / sanity: `g_deriv 0 = 0`. -/
theorem g_deriv_zero : g_deriv 0 = 0 := by simp [g_deriv_eq]

end TDLean.Spectral.GaussDerivValue
