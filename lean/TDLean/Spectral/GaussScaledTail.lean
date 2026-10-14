/-
  TDLean.Spectral.GaussScaledTail

  ORACLE: spectral-theory/GaussScaledTail.v

  WHAT THE ROCQ FILE PROVES. The Gaussian cosine transform's symmetric partial integrals
  `Tpart ξ A = ∫_{−A}^{A} e^{−πx²} cos(2πxξ) dx` converge to `F_transform ξ` along every real
  sequence `b k → ∞`, not only along the integers (`Tpart_cv_all`). Steps:
  * `exp_pi_small`, `exp_pi_tail_cv0`: `e^{−πa²} → 0` and `e^{−πa²}/(πa) → 0` as `a → ∞`;
  * `exp_pi_tail`, `exp_pi_tail_neg`: `∫_a^b e^{−πx²} ≤ e^{−πa²}/(2πa)` and
    `∫_{−b}^{−a} e^{−πx²} ≤ e^{−πa²}/(2πa)` for `0 < a ≤ b`;
  * `Tpart_tail`: `|Tpart ξ a − Tpart ξ b| ≤ e^{−πa²}/(πa)` for `1 ≤ a ≤ b`, uniformly in `ξ`;
  * `cauchy_real_transfer`: a uniform Cauchy tail plus convergence along one sequence
    `u k ≥ 1`, `u k → ∞`, gives convergence along every sequence `b k → ∞`.
  All 8 Rocq lemmas and the definition `Tpart` are ported.

  TRANSCRIPTION. `RiemannInt (exp_pi_int a b)` and `RiemannInt (fcos_int ξ a b)` are interval
  integrals (`RiemannInt.RiemannInt_eq`; the Lean `exp_pi_int`, `fcos_int` are already
  `IntervalIntegrable`). `Un_cv` is `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`) and
  `cv_infty` is `Tendsto · atTop atTop` (`CoqReals.cv_infty_iff`); `cauchy_real_transfer` and
  `Tpart_cv_all` are stated with `Tendsto`, and `Tpart_cv_all_coq` is the literal form.

  MATHLIB IDENTIFICATIONS.
  * `Tpart_tendsto`: `Tendsto (fun A ↦ ∫_{−A}^{A} fcos ξ) atTop (𝓝 (F_transform ξ))` along the
    real filter `atTop`, which is `intervalIntegral_tendsto_integral` for the Lebesgue
    integrable `fcos ξ`; `Tpart_cv_all` is its composition with `b`. With
    `GaussTransform.F_transform_eq` (mathlib's Gaussian Fourier transform via
    `GaussFourier`) the limit is `e^{−πξ²}` (`Tpart_tendsto_exp_pi`).
  * `exp_pi_tail` is the comparison `e^{−πx²} ≤ 2πx e^{−πx²}/(2πa)` on `[a, b]` with the
    exact antiderivative `GaussDeriv.gauss_deriv_integral`; `exp_pi_tail_neg` is the
    reflection `intervalIntegral.integral_comp_neg`.

  FINDINGS. All true as stated. In `cauchy_real_transfer` the hypothesis `u k ≥ 1` is used
  (the tail bound is only assumed for `1 ≤ a`). Rocq "no new axioms (classical Reals only)";
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussTransform
import TDLean.Spectral.GaussDerivValue

namespace TDLean.Spectral.GaussScaledTail

open Real Filter Topology MeasureTheory TDLean.Spectral.GaussPiValue
  TDLean.Spectral.GaussTransform TDLean.Spectral.GaussDerivValue TDLean.Spectral.GaussDeriv

/-! ## `e^{−πa²}` and `e^{−πa²}/(πa)` tend to `0` -/

/-- ORACLE: spectral-theory/GaussScaledTail.v : exp_pi_small. -/
theorem exp_pi_small (eps : ℝ) (he : eps > 0) : ∃ M, ∀ a, M ≤ a → exp_pi a < eps :=
  Filter.eventually_atTop.1 ((tendsto_order.1 tendsto_exp_pi_atTop).2 eps he)

/-- `e^{−πa²}/(πa) → 0` as `a → ∞`. -/
theorem tendsto_exp_pi_div : Tendsto (fun a => exp_pi a / (π * a)) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => (π * a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop pi_pos)
  simpa [div_eq_mul_inv] using tendsto_exp_pi_atTop.mul h

/-- ORACLE: spectral-theory/GaussScaledTail.v : exp_pi_tail_cv0. -/
theorem exp_pi_tail_cv0 (eps : ℝ) (he : eps > 0) :
    ∃ M, ∀ a, M ≤ a → exp_pi a / (π * a) < eps :=
  Filter.eventually_atTop.1 ((tendsto_order.1 tendsto_exp_pi_div).2 eps he)

/-! ## Gaussian tail integrals -/

/-- ORACLE: spectral-theory/GaussScaledTail.v : exp_pi_tail.
`∫_a^b e^{−πx²} dx ≤ e^{−πa²}/(2πa)` for `0 < a ≤ b`. -/
theorem exp_pi_tail (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, exp_pi x ≤ exp_pi a / (2 * π * a) := by
  have h2 : 0 < 2 * π * a := by positivity
  calc ∫ x in a..b, exp_pi x ≤ ∫ x in a..b, (2 * π * x * exp_pi x) / (2 * π * a) := by
        refine intervalIntegral.integral_mono_on hab (exp_pi_int a b)
          ((cont_deriv_integrand.div_const _).intervalIntegrable a b) fun x hx => ?_
        rw [le_div_iff₀ h2]
        have : 0 < exp_pi x := Real.exp_pos _
        have hxa : 2 * π * a ≤ 2 * π * x := by nlinarith [pi_pos, hx.1]
        nlinarith
    _ = (exp_pi a - exp_pi b) / (2 * π * a) := by
        rw [intervalIntegral.integral_div, gauss_deriv_integral]
    _ ≤ exp_pi a / (2 * π * a) := by
        gcongr; linarith [show 0 < exp_pi b from Real.exp_pos _]

/-- ORACLE: spectral-theory/GaussScaledTail.v : exp_pi_tail_neg.
`∫_{−b}^{−a} e^{−πx²} dx ≤ e^{−πa²}/(2πa)` for `0 < a ≤ b`. -/
theorem exp_pi_tail_neg (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in -b..-a, exp_pi x ≤ exp_pi a / (2 * π * a) := by
  rw [← intervalIntegral.integral_comp_neg (fun x => exp_pi x)]
  simp only [exp_pi_even]
  exact exp_pi_tail a b ha hab

/-! ## The real-bound partial integral and its uniform tail -/

/-- ORACLE: spectral-theory/GaussScaledTail.v : Tpart.
`Tpart ξ A = ∫_{−A}^{A} e^{−πx²} cos(2πxξ) dx`. -/
noncomputable def Tpart (xi A : ℝ) : ℝ := ∫ x in -A..A, fcos xi x

/-- ORACLE: spectral-theory/GaussScaledTail.v : Tpart_tail.
`|Tpart ξ a − Tpart ξ b| ≤ e^{−πa²}/(πa)` for `1 ≤ a ≤ b`, uniformly in `ξ`. -/
theorem Tpart_tail (xi a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    |Tpart xi a - Tpart xi b| ≤ exp_pi a / (π * a) := by
  have ha0 : 0 < a := by linarith
  have hi := fcos_int xi
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (-b) (-a)) (hi (-a) b)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi (-a) a) (hi a b)
  have heq : Tpart xi a - Tpart xi b =
      -((∫ x in -b..-a, fcos xi x) + ∫ x in a..b, fcos xi x) := by
    unfold Tpart; linarith
  rw [heq, abs_neg]
  have b1 := (abs_int_fcos_le xi (-b) (-a) (by linarith)).trans (exp_pi_tail_neg a b ha0 hab)
  have b2 := (abs_int_fcos_le xi a b hab).trans (exp_pi_tail a b ha0 hab)
  calc _ ≤ |∫ x in -b..-a, fcos xi x| + |∫ x in a..b, fcos xi x| := abs_add_le _ _
    _ ≤ exp_pi a / (2 * π * a) + exp_pi a / (2 * π * a) := add_le_add b1 b2
    _ = exp_pi a / (π * a) := by field_simp; ring

/-! ## One sequence to all sequences -/

/-- ORACLE: spectral-theory/GaussScaledTail.v : cauchy_real_transfer.
A uniform Cauchy tail `|T a − T b| ≤ φ a` (`1 ≤ a ≤ b`) with `φ → 0`, and convergence of
`T ∘ u` for one `u ≥ 1` tending to `∞`, give convergence of `T ∘ b` for every `b → ∞`. -/
theorem cauchy_real_transfer (T : ℝ → ℝ) (L : ℝ) (phi : ℝ → ℝ)
    (htail : ∀ a b, 1 ≤ a → a ≤ b → |T a - T b| ≤ phi a)
    (hphi : ∀ eps > 0, ∃ M, ∀ a, M ≤ a → phi a < eps)
    (u : ℕ → ℝ) (hu1 : ∀ k, 1 ≤ u k) (huinf : Tendsto u atTop atTop)
    (huL : Tendsto (fun k => T (u k)) atTop (𝓝 L))
    (b : ℕ → ℝ) (hbinf : Tendsto b atTop atTop) : Tendsto (fun k => T (b k)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro eps he
  obtain ⟨M, hM⟩ := hphi (eps / 2) (by linarith)
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.1 huL (eps / 2) (by linarith)
  obtain ⟨Nu, hNu⟩ := Filter.eventually_atTop.1 (huinf.eventually_ge_atTop (max M 1))
  set k0 := max Nu K1
  have hu0 : max M 1 ≤ u k0 := hNu k0 (le_max_left _ _)
  have hL0 := hK1 k0 (le_max_right _ _)
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.1 (hbinf.eventually_ge_atTop (u k0))
  refine ⟨Nb, fun n hn => ?_⟩
  have hbn := hNb n hn
  have h1 : |T (u k0) - T (b n)| ≤ phi (u k0) := htail _ _ (hu1 k0) hbn
  have h2 : phi (u k0) < eps / 2 := hM _ ((le_max_left _ _).trans hu0)
  rw [Real.dist_eq] at hL0 ⊢
  calc |T (b n) - L| ≤ |T (u k0) - T (b n)| + |T (u k0) - L| := by
        rw [abs_sub_comm (T (u k0)) (T (b n))]
        exact (abs_sub_le _ _ _)
    _ < eps / 2 + eps / 2 := by linarith
    _ = eps := by ring

/-! ## The transform converges along every `A → ∞` -/

/-- Beyond Rocq: convergence along the real filter `atTop`
(`intervalIntegral_tendsto_integral`). -/
theorem Tpart_tendsto (xi : ℝ) : Tendsto (Tpart xi) atTop (𝓝 (F_transform xi)) :=
  intervalIntegral_tendsto_integral (integrable_fcos xi) tendsto_neg_atTop_atBot tendsto_id

/-- ORACLE: spectral-theory/GaussScaledTail.v : Tpart_cv_all.
`∫_{−b_k}^{b_k} e^{−πx²} cos(2πxξ) dx → F_transform ξ` for every real `b k → ∞`. -/
theorem Tpart_cv_all (xi : ℝ) (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => Tpart xi (b k)) atTop (𝓝 (F_transform xi)) := by
  -- the Rocq route: transfer from the integer bounds `k + 1`
  refine cauchy_real_transfer (Tpart xi) (F_transform xi) (fun a => exp_pi a / (π * a))
    (Tpart_tail xi) exp_pi_tail_cv0 (fun k => ((k + 1 : ℕ) : ℝ)) (fun k => by simp)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) ?_ b hb
  have h := (CoqReals.Un_cv_iff _ _).1 (F_transform_cv xi)
  exact h.comp (tendsto_add_atTop_nat 1)

/-- `Tpart_cv_all` with Rocq's `cv_infty` and `Un_cv`. -/
theorem Tpart_cv_all_coq (xi : ℝ) (b : ℕ → ℝ) (hb : CoqReals.cv_infty b) :
    CoqReals.Un_cv (fun k => Tpart xi (b k)) (F_transform xi) := by
  rw [CoqReals.Un_cv_iff]; exact Tpart_cv_all xi b ((CoqReals.cv_infty_iff b).1 hb)

/-- With the value `F_transform ξ = e^{−πξ²}` (`GaussTransform.F_transform_eq`):
`∫_{−A}^{A} e^{−πx²} cos(2πxξ) dx → e^{−πξ²}` as `A → ∞` through the reals. -/
theorem Tpart_tendsto_exp_pi (xi : ℝ) : Tendsto (Tpart xi) atTop (𝓝 (exp_pi xi)) := by
  rw [← F_transform_eq]; exact Tpart_tendsto xi

end TDLean.Spectral.GaussScaledTail
