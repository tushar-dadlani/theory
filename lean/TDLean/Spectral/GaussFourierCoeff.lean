/-
  TDLean.Spectral.GaussFourierCoeff

  ORACLE: spectral-theory/GaussFourierCoeff.v

  WHAT IS PROVED. For `t > 0` and `m ∈ ℕ`, the cosine Fourier coefficient on `[−π, π]` of the
  `2π`-rescaled periodised Gaussian `ftil t u = Θ_t(u/2π)` is
  `a_m = π⁻¹ ∫_{−π}^{π} ftil t (y) cos(my) dy = 2 · (1/√t) e^{−πm²/t}` (`acoef_value`).
  Rocq route: the substitution `y = 2πx` (`cov_step`: `∫_{−π}^{π} ftil·cos = 2π ∫_{−1/2}^{1/2}
  Θ_t(x) cos(2πxm) dx`), the period shift `∫_{−1/2}^{1/2} = ∫_0^1` (`shift_half`,
  `period_shift`) of the 1-periodic integrand `fper` (`fper_per`), and
  `GaussCoeffTrue.coeff_true`. All 15 Rocq results and the definitions `fper`, `inv2pi`,
  `shiftm1` are ported (`fper_int`, a Rocq `Lemma` returning a witness, is a `def`).

  TRANSCRIPTION. The section variable `t` and hypothesis `Ht : 0 < t` are explicit arguments,
  `Ht` only where used (Rocq's `GTheta t Ht` is the proof-free `GaussPeriodTotal.GTheta t`).
  `RiemannInt pr` is `∫ x in a..b` (`RiemannInt.RiemannInt_eq`, every witness); `acoef` is
  `FourierKernelRep.acoef` at `f = ftil t`; the Rocq `C1_fun`s `inv2pi`, `shiftm1` are
  `FourierRL.C1_fun`s and `derive g (diff0 g)` is `deriv g.c1`. The change of variables is
  mathlib's `intervalIntegral.integral_comp_div` and `integral_comp_add_right`.

  BEYOND ROCQ. `bcoef_value`: the sine coefficients vanish (`ftil t` is even, `ftil_neg`), so
  every real Fourier coefficient of `ftil t` on `[−π, π]` is identified; `acoef_value_int`:
  the cosine coefficients for `m ∈ ℤ` written with `|m|`; `acoef_value_integral`: the value
  as a mathlib interval integral with no witness.

  FINDINGS. True as stated, not vacuous. `fper_per`, `cov_step`'s substitution and the period
  shift need no `0 < t` (`GTheta` is 1-periodic for every `t`, `GTheta_add_one`); continuity
  (for the Rocq witnesses) is the only use of `Ht` before `coeff_true`. Nothing about the
  Fourier series of `ftil t` converging is in this file.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussCoeffTrue
import TDLean.Spectral.GaussPeriodDeriv2
import TDLean.Spectral.GaussPiValue
import TDLean.Spectral.GaussDerivValue
import TDLean.Spectral.FourierKernelRep

namespace TDLean.Spectral.GaussFourierCoeff

open Real
open TDLean.Spectral.FourierRL (C1_fun)
open TDLean.Spectral.GaussPeriodTotal (GTheta GTheta_add_one)
open TDLean.Spectral.GaussPeriodDeriv (GTheta_cont)
open TDLean.Spectral.GaussPeriodDeriv2 (ftil ftil_cont dcov)
open TDLean.Spectral.FourierKernelRep (acoef bcoef acoef_eq bcoef_eq ri_fcos)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.GaussDerivValue (riemann_integrable_of_continuous)

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : RInt_bounds_eq.
The Riemann integral depends only on the (equal) bounds, not on the witnesses. -/
theorem RInt_bounds_eq (f : ℝ → ℝ) (a b a' b' : ℝ) (pr : Riemann_integrable f a b)
    (pr' : Riemann_integrable f a' b') (Ha : a = a') (Hb : b = b') :
    RiemannInt pr = RiemannInt pr' := by
  subst Ha Hb; rw [RiemannInt_eq, RiemannInt_eq]

/-! ## The 1-periodic integrand -/

/-- ORACLE (definition): spectral-theory/GaussFourierCoeff.v : fper. `Θ_t(x) cos(2πxm)`. -/
noncomputable def fper (t : ℝ) (m : ℕ) (x : ℝ) : ℝ := GTheta t x * cos (2 * π * x * m)

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : cont_fper. -/
theorem cont_fper (t : ℝ) (Ht : 0 < t) (m : ℕ) : Continuous (fper t m) :=
  (GTheta_cont t Ht).mul (GaussCoeffTrue.cont_cosm m)

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : fper_int.
`fper` is Riemann integrable on every interval (the witness, either orientation). -/
noncomputable def fper_int (t : ℝ) (Ht : 0 < t) (m : ℕ) (a b : ℝ) :
    Riemann_integrable (fper t m) a b :=
  riemann_integrable_of_continuous (cont_fper t Ht m) a b

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : fper_per. (No `0 < t` needed.) -/
theorem fper_per (t : ℝ) (m : ℕ) (x : ℝ) : fper t m (x + 1) = fper t m x := by
  unfold fper
  rw [GTheta_add_one, show 2 * π * (x + 1) * m = 2 * π * x * m + (m : ℕ) * (2 * π) by ring,
    cos_add_nat_mul_two_pi]

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : twoPI_ne. -/
theorem twoPI_ne : 2 * π ≠ 0 := GaussPeriodDeriv2.twoPI_ne

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : cont_cosm'. -/
theorem cont_cosm' (m : ℕ) : Continuous fun x : ℝ => cos ((m : ℝ) * x) := by fun_prop

/-! ## The substitution `u ↦ u/2π` -/

/-- ORACLE (definition): spectral-theory/GaussFourierCoeff.v : inv2pi. `u ↦ u/(2π)`. -/
noncomputable def inv2pi : C1_fun := C1_fun.ofContDiff (fun u => u / (2 * π)) (by fun_prop)

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : inv2pi_val. -/
theorem inv2pi_val (x : ℝ) : inv2pi.c1 x = x / (2 * π) := rfl

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : inv2pi_der. -/
theorem inv2pi_der (x : ℝ) : deriv inv2pi.c1 x = (2 * π)⁻¹ := (dcov x).deriv

/-- `∫_{−π}^{π} ftil(y) cos(my) dy = 2π ∫_{−1/2}^{1/2} Θ_t(x) cos(2πxm) dx` (any `t`). -/
theorem cov_step_integral (t : ℝ) (m : ℕ) :
    ∫ y in -π..π, ftil t y * cos ((m : ℝ) * y) = 2 * π * ∫ x in -(1 / 2)..(1 / 2), fper t m x := by
  have e : ∀ y, ftil t y * cos ((m : ℝ) * y) = fper t m (y / (2 * π)) := by
    intro y
    simp only [ftil, fper]
    congr 2
    field_simp [twoPI_ne]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_div _ twoPI_ne, smul_eq_mul,
    show -π / (2 * π) = -(1 / 2) by field_simp [pi_ne_zero],
    show π / (2 * π) = 1 / 2 by field_simp [pi_ne_zero]]

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : cov_step.
`∫_{−π}^{π} ftil·cos(m·) = 2π ∫_{−1/2}^{1/2} Θ_t(x) cos(2πxm) dx`. -/
theorem cov_step (t : ℝ) (Ht : 0 < t) (m : ℕ) :
    RiemannInt (ri_fcos (ftil t) (ftil_cont t Ht) m)
      = 2 * π * RiemannInt (fper_int t Ht m (-(1 / 2)) (1 / 2)) := by
  rw [RiemannInt_eq, RiemannInt_eq, cov_step_integral]

/-! ## The period shift -/

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : dshift. `d/dy (y − 1) = 1`. -/
theorem dshift (y : ℝ) : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id y).sub_const 1

/-- ORACLE (definition): spectral-theory/GaussFourierCoeff.v : shiftm1. `y ↦ y − 1`. -/
noncomputable def shiftm1 : C1_fun := C1_fun.ofContDiff (fun y => y - 1) (by fun_prop)

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : shiftm1_val. -/
theorem shiftm1_val (y : ℝ) : shiftm1.c1 y = y - 1 := rfl

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : shiftm1_der. -/
theorem shiftm1_der (y : ℝ) : deriv shiftm1.c1 y = 1 := (dshift y).deriv

/-- `∫_{−1/2}^{0} fper = ∫_{1/2}^{1} fper` (any `t`). -/
theorem shift_half_integral (t : ℝ) (m : ℕ) :
    ∫ x in -(1 / 2)..0, fper t m x = ∫ x in (1 / 2 : ℝ)..1, fper t m x := by
  have h := intervalIntegral.integral_comp_add_right (fper t m) (1 : ℝ) (a := -(1 / 2)) (b := 0)
  simp only [fper_per] at h
  rw [h]; norm_num

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : shift_half. -/
theorem shift_half (t : ℝ) (Ht : 0 < t) (m : ℕ) :
    RiemannInt (fper_int t Ht m (-(1 / 2)) 0) = RiemannInt (fper_int t Ht m (1 / 2) 1) := by
  rw [RiemannInt_eq, RiemannInt_eq, shift_half_integral]

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : period_shift. `∫_{−1/2}^{1/2} = ∫_0^1`. -/
theorem period_shift (t : ℝ) (Ht : 0 < t) (m : ℕ) :
    RiemannInt (fper_int t Ht m (-(1 / 2)) (1 / 2)) = RiemannInt (fper_int t Ht m 0 1) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fper t m) MeasureTheory.volume a b :=
    fun a b => (cont_fper t Ht m).intervalIntegrable a b
  rw [RiemannInt_eq, RiemannInt_eq,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1 / 2)) 0) (hi 0 (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1),
    shift_half_integral]
  ring

/-! ## The coefficient value -/

/-- ORACLE: spectral-theory/GaussFourierCoeff.v : acoef_value.
**`a_m(ftil t) = 2 · (1/√t) e^{−πm²/t}`** for `t > 0`, `m ∈ ℕ`. -/
theorem acoef_value (t : ℝ) (Ht : 0 < t) (m : ℕ) :
    acoef (ftil t) (ftil_cont t Ht) m
      = 2 * ((Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t))) := by
  rw [acoef, cov_step t Ht, period_shift t Ht,
    show RiemannInt (fper_int t Ht m 0 1) = _ from GaussCoeffTrue.coeff_true t Ht m _]
  field_simp [pi_ne_zero]

/-! ## Beyond Rocq -/

/-- The value over mathlib's interval integral:
`π⁻¹ ∫_{−π}^{π} Θ_t(y/2π) cos(my) dy = 2 (1/√t) e^{−πm²/t}`. -/
theorem acoef_value_integral (t : ℝ) (Ht : 0 < t) (m : ℕ) :
    π⁻¹ * ∫ y in -π..π, GTheta t (y / (2 * π)) * cos ((m : ℝ) * y)
      = 2 * ((Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t))) := by
  rw [← acoef_value t Ht m, acoef_eq]; rfl

/-- The cosine coefficients for `m ∈ ℤ`: `π⁻¹ ∫_{−π}^{π} ftil(y) cos(my) dy = 2 e^{−πm²/t}/√t`. -/
theorem acoef_value_int (t : ℝ) (Ht : 0 < t) (m : ℤ) :
    π⁻¹ * ∫ y in -π..π, ftil t y * cos ((m : ℝ) * y)
      = 2 * ((Real.sqrt t)⁻¹ * Real.exp (-(π * (m : ℝ) ^ 2 / t))) := by
  have e1 : ∀ y : ℝ, cos ((m : ℝ) * y) = cos (((m.natAbs : ℕ) : ℝ) * y) := by
    intro y
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (m : ℝ) with h | h <;> rw [h]
    rw [neg_mul, cos_neg]
  have e2 : (m : ℝ) ^ 2 = ((m.natAbs : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  simp_rw [e1]
  rw [e2, ← acoef_value t Ht, acoef_eq]

/-- `ftil t` is even. -/
theorem ftil_neg (t u : ℝ) : ftil t (-u) = ftil t u := by
  simp only [ftil, neg_div, GaussCoeffTrue.GTheta_neg]

/-- **The sine coefficients vanish**: `b_m(ftil t) = 0`. -/
theorem bcoef_value (t : ℝ) (Ht : 0 < t) (m : ℕ) : bcoef (ftil t) (ftil_cont t Ht) m = 0 := by
  rw [bcoef_eq]
  set F : ℝ → ℝ := fun y => ftil t y * sin ((m : ℝ) * y)
  have hF : ∀ y, F (-y) = -F y := by
    intro y; simp only [F, ftil_neg, mul_neg, sin_neg]
  have h := intervalIntegral.integral_comp_neg F (a := -π) (b := π)
  simp only [hF, intervalIntegral.integral_neg, neg_neg] at h
  change π⁻¹ * ∫ y in -π..π, F y = 0
  rw [show ∫ y in -π..π, F y = 0 by linarith, mul_zero]

end TDLean.Spectral.GaussFourierCoeff
