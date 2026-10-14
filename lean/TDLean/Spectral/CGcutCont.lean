/-
  TDLean.Spectral.CGcutCont

  ORACLE: spectral-theory/CGcutCont.v

  WHAT THE ROCQ FILE PROVES. The radial cutoff of a function `g` holomorphic on `{|z| < R₂}`,
  `gcut g r₁ r_c z = g z · ψ(|z|)` with `CCutoff.psi` (`= 1` on `|z| ≤ r₁`, `= 0` on `|z| ≥ r_c`),
  for `0 < r₁ < r_c < R₂`: it equals `g` on the inner disc (`gcut_one`), is holomorphic there
  (`gcut_holo`), and is ε–δ continuous at every point of the plane (`gcut_cmod_cont`): inside
  `|z| < R₂` as a product of continuous functions, outside because it vanishes near the point.
  Helper: the reverse triangle inequality (`Cmod_revtri`). All 4 Rocq results are ported.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` the norm, `RtoC` the coercion, `is_Cderiv g z d` is
  `HasDerivAt g d z`; the Rocq section hypotheses become explicit, each only where used.

  MATHLIB IDENTIFICATIONS. `Cmod_revtri` is `abs_norm_sub_norm_le`. The ε–δ statement is
  `Continuous (gcut g r₁ r_c)` (`gcut_continuous`, from which `gcut_cmod_cont` is derived via
  `Metric.continuous_iff`); `gcut_holo` is `HasDerivAt.congr_of_eventuallyEq`
  (`CCutoff.is_Cderiv_ext_local`).

  FINDINGS. All true as stated, none vacuous. `0 < r₁` is never used; `gcut_one` holds on the
  closed disc `|z| ≤ r₁`, and only `r₁ < r_c` is needed there.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCutoff
import TDLean.Spectral.CPrimitiveDisk

namespace TDLean.Spectral.CGcutCont

open Complex Filter Topology TDLean.Spectral.CCutoff

/-- ORACLE: spectral-theory/CGcutCont.v : Cmod_revtri. `| |a| − |b| | ≤ |a − b|`
(mathlib `abs_norm_sub_norm_le`). -/
theorem Cmod_revtri (a b : ℂ) : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b

/-- ORACLE: spectral-theory/CGcutCont.v : gcut. `g z · ψ(|z|)`. -/
noncomputable def gcut (g : ℂ → ℂ) (r1 rc : ℝ) (z : ℂ) : ℂ := g z * (psi r1 rc ‖z‖ : ℂ)

section Gcut

variable {g : ℂ → ℂ} {r1 rc R2 : ℝ}

/-- ORACLE: spectral-theory/CGcutCont.v : gcut_one. (Holds on the closed disc.) -/
theorem gcut_one (Hr1c : r1 < rc) (z : ℂ) (hz : ‖z‖ ≤ r1) : gcut g r1 rc z = g z := by
  rw [gcut, psi_one Hr1c hz, ofReal_one, mul_one]

/-- ORACLE: spectral-theory/CGcutCont.v : gcut_holo. -/
theorem gcut_holo (Hr1c : r1 < rc) (HcR2 : rc < R2)
    (Hghol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt g d z) (z : ℂ) (hz : ‖z‖ < r1) :
    ∃ d, HasDerivAt (gcut g r1 rc) d z := by
  obtain ⟨d, hd⟩ := Hghol z (by linarith)
  refine ⟨d, is_Cderiv_ext_local (r := r1 - ‖z‖) (by linarith) (fun w hw => ?_) hd⟩
  refine gcut_one Hr1c w ?_
  have : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    simpa using norm_add_le (w - z) z
  linarith

/-- `ψ(|·|)` is continuous. -/
theorem continuous_psi_norm (Hr1c : r1 < rc) : Continuous fun z : ℂ => psi r1 rc ‖z‖ :=
  (psi_lipschitzWith Hr1c).continuous.comp continuous_norm

/-- mathlib form of `gcut_cmod_cont`: the cutoff is continuous on all of `ℂ`. -/
theorem gcut_continuous (Hr1c : r1 < rc) (HcR2 : rc < R2)
    (Hghol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt g d z) : Continuous (gcut g r1 rc) := by
  rw [continuous_iff_continuousAt]
  intro z0
  by_cases hin : ‖z0‖ < R2
  · exact (Hghol z0 hin).choose_spec.continuousAt.mul
      (continuous_ofReal.comp (continuous_psi_norm Hr1c)).continuousAt
  · have hev : gcut g r1 rc =ᶠ[𝓝 z0] fun _ => 0 := by
      have hopen : IsOpen {w : ℂ | rc < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show rc < ‖z0‖ by linarith [not_lt.1 hin])]
        with w hw
      rw [gcut, psi_zero Hr1c (le_of_lt hw), ofReal_zero, mul_zero]
    exact continuousAt_const.congr hev.symm

/-- ORACLE: spectral-theory/CGcutCont.v : gcut_cmod_cont. ε–δ continuity at every point
(derived from `gcut_continuous`). -/
theorem gcut_cmod_cont (Hr1c : r1 < rc) (HcR2 : rc < R2)
    (Hghol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt g d z) (z0 : ℂ) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ w, ‖w - z0‖ < del → ‖gcut g r1 rc w - gcut g r1 rc z0‖ < eps := by
  obtain ⟨del, hdel, h⟩ :=
    Metric.continuous_iff.1 (gcut_continuous Hr1c HcR2 Hghol) z0 eps heps
  exact ⟨del, hdel, fun w hw => by
    simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm] using hw)⟩

/-- Non-vacuity: for `g = id` (entire), `r₁ = 1`, `r_c = 2`, the cutoff is `z` on the unit
disc and `0` outside radius `2`. -/
theorem gcut_example :
    gcut (fun z => z) 1 2 (1 / 2) = 1 / 2 ∧ gcut (fun z => z) 1 2 3 = 0 := by
  refine ⟨gcut_one (by norm_num) _ (by norm_num), ?_⟩
  rw [gcut, psi_zero (by norm_num) (by norm_num), ofReal_zero, mul_zero]

end Gcut

end TDLean.Spectral.CGcutCont
