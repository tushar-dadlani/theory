/-
  TDLean.Spectral.ExpTailIntegral

  ORACLE: spectral-theory/ExpTailIntegral.v

  WHAT IS PROVED. The improper integral of `edk u = e^{−πu}` on `[1, ∞)`:
  `∫₁^A edk = −π⁻¹e^{−πA} + π⁻¹e^{−π}` (`edk_pint`) and `∫₁^∞ edk = e^{−π}/π`
  (`edk_improper`, Rocq's `ImproperCv1`, the limit of `∫₁^A` as `A → ∞`). Supporting lemmas:
  positivity, the derivative of the antiderivative and of `edk`, continuity, integrability,
  `e^{−πn} = (e^{−π})ⁿ`, `e^{−π} < 1`, `e^{−π(k+1)} → 0`. All 10 Rocq results are ported.

  TRANSCRIPTION. `derivable_pt_lim f x l` is `HasDerivAt f l x`, `continuity` is
  `Continuous`, `Riemann_integrable` becomes the interval integrability it implies,
  `pint1`/`ImproperCv1` are `ImproperCv1.pint1`/`ImproperCv1.ImproperCv1` (`ImproperCv1_iff`:
  the limit of `∫ x in 1..A`), as in `MellinElem`.

  MATHLIB IDENTIFICATION. The value is the Lebesgue integral:
  `IntegrableOn edk (Ioi 1)` and `∫ x in Ioi 1, edk x = e^{−π}/π` (`edk_integral_Ioi`, via
  `ImproperCv1.ImproperCv1_iff_integral_Ioi`); `edk_pint` is the FTC
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).

  FINDINGS. All true as stated, none vacuous. The hypothesis `1 ≤ A` of `edk_pint` is
  unnecessary (`edk_pint_all`). The header's application (domination of the Mellin kernel,
  `MellinTailBound.improper_tail_le`) is not in the file. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.MellinElem
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.LogGeomSeries

namespace TDLean.Spectral.ExpTailIntegral

open Real Filter Topology MeasureTheory Set TDLean.Spectral.ImproperCv1

/-- ORACLE (definition): spectral-theory/ExpTailIntegral.v : edk. `e^{−πu}`. -/
noncomputable def edk (u : ℝ) : ℝ := Real.exp (-(π * u))

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_pos. -/
theorem edk_pos (u : ℝ) : 0 < edk u := Real.exp_pos _

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_deriv.
`(−π⁻¹ e^{−πy})' = edk`. -/
theorem edk_deriv (x : ℝ) :
    HasDerivAt (fun y => -π⁻¹ * Real.exp (-(π * y))) (edk x) x := by
  have h : HasDerivAt (fun y => -(π * y)) (-(π * 1)) x :=
    ((hasDerivAt_id x).const_mul π).neg
  have := (h.exp).const_mul (-π⁻¹)
  convert this using 1
  rw [edk]; field_simp

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_deriv_self. -/
theorem edk_deriv_self (x : ℝ) : HasDerivAt edk (edk x * -π) x := by
  have h : HasDerivAt (fun y => -(π * y)) (-(π * 1)) x :=
    ((hasDerivAt_id x).const_mul π).neg
  simpa [edk] using h.exp

/-- ORACLE: spectral-theory/ExpTailIntegral.v : cont_edk. -/
theorem cont_edk : Continuous edk := by
  unfold edk; fun_prop

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_int. (Rocq: `Riemann_integrable` on every
interval; here the interval integrability it implies.) -/
theorem edk_int (x y : ℝ) : IntervalIntegrable edk volume x y :=
  cont_edk.intervalIntegrable x y

/-- `∫₁^A edk = −π⁻¹e^{−πA} − (−π⁻¹e^{−π})`, for every `A`. -/
theorem edk_pint_all (A : ℝ) :
    pint1 edk A = -π⁻¹ * Real.exp (-(π * A)) - -π⁻¹ * Real.exp (-(π * 1)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => edk_deriv x) (edk_int 1 A)

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_pint. -/
theorem edk_pint (A : ℝ) (_hA : 1 ≤ A) :
    pint1 edk A = -π⁻¹ * Real.exp (-(π * A)) - -π⁻¹ * Real.exp (-(π * 1)) :=
  edk_pint_all A

/-- ORACLE: spectral-theory/ExpTailIntegral.v : exp_neg_pow. `e^{−πn} = (e^{−π})ⁿ`. -/
theorem exp_neg_pow (n : ℕ) : Real.exp (-(π * n)) = Real.exp (-π) ^ n := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- ORACLE: spectral-theory/ExpTailIntegral.v : exp_neg_PI_lt1. -/
theorem exp_neg_PI_lt1 : Real.exp (-π) < 1 := by
  have := Real.exp_lt_exp.2 (neg_lt_zero.2 Real.pi_pos); rwa [Real.exp_zero] at this

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_seq_cv0. `e^{−π(k+1)} → 0`. -/
theorem edk_seq_cv0 :
    Tendsto (fun k : ℕ => Real.exp (-(π * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
  simp only [exp_neg_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le exp_neg_PI_lt1).comp
    (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/ExpTailIntegral.v : edk_improper.
`∫₁^∞ e^{−πu} du = e^{−π}/π`. -/
theorem edk_improper : ImproperCv1 edk (Real.exp (-π) / π) := by
  rw [ImproperCv1_iff]
  have h : Tendsto (fun A : ℝ => -π⁻¹ * Real.exp (-(π * A)) - -π⁻¹ * Real.exp (-(π * 1)))
      atTop (𝓝 (-π⁻¹ * 0 - -π⁻¹ * Real.exp (-(π * 1)))) := by
    refine (Tendsto.const_mul _ ?_).sub tendsto_const_nhds
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))
  rw [show -π⁻¹ * 0 - -π⁻¹ * Real.exp (-(π * 1)) = Real.exp (-π) / π by
    rw [mul_one]; ring] at h
  exact h.congr fun A => (edk_pint_all A).symm

/-- **Identification**: `e^{−πu}` is Lebesgue integrable on `(1, ∞)` with
`∫ x in Ioi 1, e^{−πx} = e^{−π}/π`. -/
theorem edk_integral_Ioi :
    IntegrableOn edk (Ioi 1) ∧ ∫ x in Ioi (1 : ℝ), edk x = Real.exp (-π) / π :=
  (ImproperCv1_iff_integral_Ioi edk_int (fun x _ => (edk_pos x).le) _).1 edk_improper

end TDLean.Spectral.ExpTailIntegral
