/-
  TDLean.Spectral.JensenOrthogonality

  ORACLE: spectral-theory/JensenOrthogonality.v

  What is proved. The orthogonality of the Fourier modes on one period:
  `∫₀^{2π} cos (n t) dt = 0` and `∫₀^{2π} sin (n t) dt = 0` for `n ≥ 1`
  (`cos_int_2PI`, `sin_int_2PI`), by the fundamental theorem of calculus with antiderivatives
  `sin (n t) / n`, `-cos (n t) / n`, together with the supporting derivative, continuity
  and integrability lemmas. All 8 results are ported, none pending.

  mathlib identifications.
  * `derivable_pt_lim f x l` ↦ `HasDerivAt f l x` (`CoqReals.derivable_pt_lim_iff`),
    `continuity` ↦ `Continuous` (`CoqReals.continuity_iff`);
    `dsin_scaled`, `dcos_scaled` are `HasDerivAt.sin/.cos` of `hasDerivAt_mul_const`.
  * `Riemann_integrable f a b` ↦ `IntervalIntegrable f volume a b` (the convention of
    `CoqReals`; `RiemannInt.Riemann_integrable.intervalIntegrable` is the one-way bridge).
    `cos_scaled_int`, `sin_scaled_int` are `Continuous.intervalIntegrable`.
  * `RiemannInt pr` ↦ `∫ t in 0..2π`. `cos_int_2PI`, `sin_int_2PI` are stated over mathlib's
    integral; `cos_int_2PI_coq`, `sin_int_2PI_coq` restate them for every Coq witness `pr`
    via `RiemannInt.RiemannInt_eq`.

  Findings.
  * `sin_int_2PI` also holds at `n = 0` (the integrand is `0`); the hypothesis `n ≥ 1` is
    needed only for `cos` (`∫₀^{2π} cos 0 = 2π`, `cos_int_2PI_zero`). Both hold for every
    nonzero integer frequency, not only natural ones (`cos_int_2PI_int`, `sin_int_2PI_int`).
  * The Rocq file is Jensen's-formula preparation; it proves orthogonality only (no
    `ln |1 - w e^{iθ}|` integral appears).
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RiemannInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace TDLean.Spectral.JensenOrthogonality

open Real MeasureTheory Set

/-- ORACLE: spectral-theory/JensenOrthogonality.v : dsin_scaled. -/
theorem dsin_scaled (c x : ℝ) : HasDerivAt (fun t => sin (c * t)) (c * cos (c * x)) x := by
  have := ((hasDerivAt_id x).const_mul c).sin
  simpa [mul_comm] using this

/-- ORACLE: spectral-theory/JensenOrthogonality.v : dcos_scaled. -/
theorem dcos_scaled (c x : ℝ) :
    HasDerivAt (fun t => cos (c * t)) (-(c * sin (c * x))) x := by
  have := ((hasDerivAt_id x).const_mul c).cos
  simpa [mul_comm] using this

/-- `dsin_scaled` with the Coq `derivable_pt_lim` literally. -/
theorem dsin_scaled_coq (c x : ℝ) :
    CoqReals.derivable_pt_lim (fun t => sin (c * t)) x (c * cos (c * x)) :=
  (CoqReals.derivable_pt_lim_iff _ _ _).2 (dsin_scaled c x)

/-- `dcos_scaled` with the Coq `derivable_pt_lim` literally. -/
theorem dcos_scaled_coq (c x : ℝ) :
    CoqReals.derivable_pt_lim (fun t => cos (c * t)) x (-(c * sin (c * x))) :=
  (CoqReals.derivable_pt_lim_iff _ _ _).2 (dcos_scaled c x)

/-- ORACLE: spectral-theory/JensenOrthogonality.v : cont_cos_scaled. -/
theorem cont_cos_scaled (c : ℝ) : Continuous fun t => cos (c * t) := by fun_prop

/-- ORACLE: spectral-theory/JensenOrthogonality.v : cont_sin_scaled. -/
theorem cont_sin_scaled (c : ℝ) : Continuous fun t => sin (c * t) := by fun_prop

/-- `cont_cos_scaled` with the Coq `continuity` literally. -/
theorem cont_cos_scaled_coq (c : ℝ) : CoqReals.continuity fun t => cos (c * t) :=
  (CoqReals.continuity_iff _).2 (cont_cos_scaled c)

/-- `cont_sin_scaled` with the Coq `continuity` literally. -/
theorem cont_sin_scaled_coq (c : ℝ) : CoqReals.continuity fun t => sin (c * t) :=
  (CoqReals.continuity_iff _).2 (cont_sin_scaled c)

/-- ORACLE: spectral-theory/JensenOrthogonality.v : cos_scaled_int.
    (`Riemann_integrable` ↦ `IntervalIntegrable`.) -/
theorem cos_scaled_int (c a b : ℝ) : IntervalIntegrable (fun t => cos (c * t)) volume a b :=
  (cont_cos_scaled c).intervalIntegrable a b

/-- ORACLE: spectral-theory/JensenOrthogonality.v : sin_scaled_int.
    (`Riemann_integrable` ↦ `IntervalIntegrable`.) -/
theorem sin_scaled_int (c a b : ℝ) : IntervalIntegrable (fun t => sin (c * t)) volume a b :=
  (cont_sin_scaled c).intervalIntegrable a b

/-- `∫₀^{2π} cos (c t) dt = sin (2π c) / c` for `c ≠ 0`. -/
theorem integral_cos_scaled {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, cos (c * t) = sin (c * (2 * π)) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => c⁻¹ * sin (c * t))
    (fun x _ => by
      have := (dsin_scaled c x).const_mul c⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at this)
    (cos_scaled_int c _ _)]
  simp [div_eq_inv_mul]

/-- `∫₀^{2π} sin (c t) dt = (1 - cos (2π c)) / c` for `c ≠ 0`. -/
theorem integral_sin_scaled {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, sin (c * t) = (1 - cos (c * (2 * π))) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -c⁻¹ * cos (c * t))
    (fun x _ => by
      have := (dcos_scaled c x).const_mul (-c⁻¹)
      rwa [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at this)
    (sin_scaled_int c _ _)]
  simp only [mul_zero, cos_zero]
  field_simp
  ring

/-- Both modes vanish on a period for every nonzero integer frequency. -/
theorem cos_int_2PI_int {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, cos ((n : ℝ) * t) = 0 := by
  rw [integral_cos_scaled (by exact_mod_cast hn)]
  rw [show (n : ℝ) * (2 * π) = (2 * n : ℤ) * π by push_cast; ring, sin_int_mul_pi, zero_div]

/-- Both modes vanish on a period for every nonzero integer frequency. -/
theorem sin_int_2PI_int {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, sin ((n : ℝ) * t) = 0 := by
  rw [integral_sin_scaled (by exact_mod_cast hn)]
  rw [show (n : ℝ) * (2 * π) = (n : ℤ) * (2 * π) by rfl, cos_int_mul_two_pi, sub_self,
    zero_div]

/-- ORACLE: spectral-theory/JensenOrthogonality.v : cos_int_2PI. -/
theorem cos_int_2PI (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..2 * π, cos ((n : ℝ) * t) = 0 := by
  have := cos_int_2PI_int (n := (n : ℤ)) (by omega)
  simpa using this

/-- ORACLE: spectral-theory/JensenOrthogonality.v : sin_int_2PI. -/
theorem sin_int_2PI (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..2 * π, sin ((n : ℝ) * t) = 0 := by
  have := sin_int_2PI_int (n := (n : ℤ)) (by omega)
  simpa using this

/-- `cos_int_2PI` for every Coq Riemann-integrability witness. -/
theorem cos_int_2PI_coq (n : ℕ) (hn : 1 ≤ n)
    (pr : RiemannInt.Riemann_integrable (fun t => cos ((n : ℝ) * t)) 0 (2 * π)) :
    RiemannInt.RiemannInt pr = 0 := by
  rw [RiemannInt.RiemannInt_eq]; exact cos_int_2PI n hn

/-- `sin_int_2PI` for every Coq Riemann-integrability witness. -/
theorem sin_int_2PI_coq (n : ℕ) (hn : 1 ≤ n)
    (pr : RiemannInt.Riemann_integrable (fun t => sin ((n : ℝ) * t)) 0 (2 * π)) :
    RiemannInt.RiemannInt pr = 0 := by
  rw [RiemannInt.RiemannInt_eq]; exact sin_int_2PI n hn

/-- The hypothesis `1 ≤ n` of `cos_int_2PI` is needed: at `n = 0` the integral is `2π`. -/
theorem cos_int_2PI_zero : ∫ t in (0 : ℝ)..2 * π, cos ((0 : ℕ) * t) = 2 * π := by simp

/-- … but not for `sin_int_2PI`: at `n = 0` the integrand is `0`. -/
theorem sin_int_2PI_zero : ∫ t in (0 : ℝ)..2 * π, sin ((0 : ℕ) * t) = 0 := by simp

end TDLean.Spectral.JensenOrthogonality
