/-
  TDLean.Spectral.CExpEntire

  ORACLE: spectral-theory/CExpEntire.v

  WHAT THE ROCQ FILE PROVES. The function `E(u) = (e^u − 1)/u`, `E(0) = 1` (defined by a
  guard on decidable equality, `Ceq_dc`), satisfies `u · E(u) = e^u − 1` for every `u`
  (`Eexp_spec`), is complex-differentiable away from `0` by the quotient rule
  (`Eexp_deriv_ne0`) and at `0` with `E'(0) = 1/2` from the second-order remainder of `exp`
  (`Eexp_deriv_at0`), hence is entire (`Eexp_entire`). Helpers: `Cmod_pos'`, `Cexpf_at0`,
  `Eexp_at0`, `Eexp_ne0`. The header's application (the factorisation
  `(b^w − a^w)/w = a^w L E(wL)` for the zeta terms) is motivation only: nothing about it is
  stated in the file.

  MATHLIB IDENTIFICATIONS. `Cexpf = Complex.exp` (`CexpFull.Cexpf_eq`); `E` is
  `dslope Complex.exp 0`, i.e. the repository's `CExpQuot.expQuot` (`Eexp_eq_expQuot`),
  whose entireness is the removable-singularity theorem (`CExpQuot.expQuot_differentiable`).
  `Eexp_deriv_at0` is also `deriv (dslope exp 0) 0 = exp''(0)/2` — proved here directly by
  the Rocq route (second-order remainder, `CExpQuot.Cexpf_remainder2_sharp`, as a little-o).
  `Ceq_dc` is classical decidable equality on `ℂ`.

  FINDINGS. All true as stated.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CExpQuot
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CCutoff

namespace TDLean.Spectral.CExpEntire

open Complex Filter Topology Asymptotics

/-- Transcription of `Ceq_dc`: decidable equality on `ℂ` (classical, as in Rocq where it
goes through `Req_EM_T`). -/
noncomputable def Ceq_dc (a b : ℂ) : Decidable (a = b) := Classical.dec _

/-- ORACLE: spectral-theory/CExpEntire.v : Cmod_pos'. -/
theorem Cmod_pos' (c : ℂ) (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 hc

/-- ORACLE: spectral-theory/CExpEntire.v : Cexpf_at0. -/
theorem Cexpf_at0 : Complex.exp 0 = 1 := Complex.exp_zero

/-- Transcription of `Eexp`: `(e^u − 1)·u⁻¹` off `0`, `1` at `0`. -/
noncomputable def Eexp (u : ℂ) : ℂ := by
  classical
  exact if u = 0 then 1 else (Complex.exp u - 1) * u⁻¹

/-- ORACLE: spectral-theory/CExpEntire.v : Eexp_at0. -/
theorem Eexp_at0 : Eexp 0 = 1 := by simp [Eexp]

/-- ORACLE: spectral-theory/CExpEntire.v : Eexp_ne0. -/
theorem Eexp_ne0 (u : ℂ) (hu : u ≠ 0) : Eexp u = (Complex.exp u - 1) * u⁻¹ := by
  simp [Eexp, hu]

/-- Bridge: `Eexp` is `dslope Complex.exp 0`, the repository's `CExpQuot.expQuot`. -/
theorem Eexp_eq_expQuot : Eexp = CExpQuot.expQuot := by
  funext u
  by_cases hu : u = 0
  · subst hu; rw [Eexp_at0, CExpQuot.expQuot_zero]
  · rw [Eexp_ne0 u hu, CExpQuot.expQuot_of_ne hu, div_eq_mul_inv]

/-- ORACLE: spectral-theory/CExpEntire.v : Eexp_spec. `E(u)·u = e^u − 1`, also at `0`. -/
theorem Eexp_spec (u : ℂ) : Eexp u * u = Complex.exp u - 1 := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [Eexp_ne0 u hu, mul_assoc, inv_mul_cancel₀ hu, mul_one]

/-- ORACLE: spectral-theory/CExpEntire.v : Eexp_deriv_ne0. -/
theorem Eexp_deriv_ne0 (u : ℂ) (hu : u ≠ 0) : ∃ d, HasDerivAt Eexp d u := by
  refine ⟨_, CCutoff.is_Cderiv_ext_local (G := fun w => (Complex.exp w - 1) * w⁻¹)
    (Cmod_pos' u hu) (fun w hw => Eexp_ne0 w ?_)
    (CHoloCalculus.Cderiv_div ((Complex.hasDerivAt_exp u).sub_const 1)
      (hasDerivAt_id u) hu)⟩
  rintro rfl
  simp at hw

/-- ORACLE: spectral-theory/CExpEntire.v : Eexp_deriv_at0. `E'(0) = 1/2`, from the
second-order remainder `‖e^h − 1 − h − h²/2‖ ≤ ‖h‖³e^{‖h‖}`. -/
theorem Eexp_deriv_at0 : HasDerivAt Eexp ((2⁻¹ : ℝ) : ℂ) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun h : ℂ => Eexp (0 + h) - Eexp 0 - h • ((2⁻¹ : ℝ) : ℂ)) =O[𝓝 0]
      fun h : ℂ => h ^ 2 := by
    refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with h hh
    have hh1 : ‖h‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hh; exact hh.le
    rw [zero_add, Eexp_at0, norm_pow]
    by_cases h0 : h = 0
    · subst h0; simp [Eexp_at0]
    · have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
      have key : Eexp h - 1 - h • ((2⁻¹ : ℝ) : ℂ)
          = (Complex.exp h - 1 - h - ((2⁻¹ : ℝ) : ℂ) * (h * h)) * h⁻¹ := by
        rw [Eexp_ne0 h h0, smul_eq_mul]; field_simp
      rw [key, norm_mul, norm_inv]
      calc ‖Complex.exp h - 1 - h - ((2⁻¹ : ℝ) : ℂ) * (h * h)‖ * ‖h‖⁻¹
          ≤ ‖h‖ ^ 3 * Real.exp ‖h‖ * ‖h‖⁻¹ := by
            gcongr; exact CExpQuot.Cexpf_remainder2_sharp h
        _ = Real.exp ‖h‖ * ‖h‖ ^ 2 := by field_simp
        _ ≤ Real.exp 1 * ‖h‖ ^ 2 := by gcongr
  exact hbig.trans_isLittleO (isLittleO_pow_id (by norm_num))

/-- ORACLE: spectral-theory/CExpEntire.v : Eexp_entire. -/
theorem Eexp_entire (u : ℂ) : ∃ d, HasDerivAt Eexp d u := by
  by_cases hu : u = 0
  · subst hu; exact ⟨_, Eexp_deriv_at0⟩
  · exact Eexp_deriv_ne0 u hu

/-- `Eexp_entire` as `Differentiable`, and agreement with the removable-singularity route. -/
theorem Eexp_differentiable : Differentiable ℂ Eexp := fun u =>
  (Eexp_entire u).choose_spec.differentiableAt

theorem Eexp_differentiable_via_dslope : Differentiable ℂ Eexp :=
  Eexp_eq_expQuot ▸ CExpQuot.expQuot_differentiable

end TDLean.Spectral.CExpEntire
