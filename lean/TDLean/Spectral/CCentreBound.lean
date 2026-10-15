/-
  TDLean.Spectral.CCentreBound

  ORACLE: spectral-theory/CCentreBound.v

  What the Rocq file proves. `centre_bound`: if `G` is (ε-δ) continuous everywhere,
  differentiable on `|z| < R + 1` and `|G| ≤ M` on the circle `|z| = R` (`R > 0`), then
  `|G(0)| ≤ 2M`. Route: Cauchy's formula at the centre (`CRemovableExtDom.cauchy_interior_dom`
  at `w = 0`) and the ML bound. Helpers: `x¹ = x` (`Cpow_one`), `|2πi| = 2π` (`Cmod_2PIi`).

  Mathlib identifications. The loop is `∮ z in C(0, R), G z / z`; the hypotheses imply
  `DiffContOnCl ℂ G (ball 0 R)` (`CRemovableExtDom.diffContOnCl_of_dom_hyps`).

  Findings. True as stated, but not sharp: the factor `2` is the Re/Im artefact of Rocq's
  `pathint_ML` (as the Rocq header says). With the sharp ML bound, `|G(0)| ≤ M`
  (`centre_bound_sharp`), the mean-value / maximum-modulus bound, under only
  `DiffContOnCl ℂ G (ball 0 R)` (`centre_bound_diffContOnCl`; no global continuity, no
  larger disc).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CWindingOffCenter

namespace TDLean.Spectral.CCentreBound

open Complex Metric TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CCentreBound.v : Cpow_one. -/
theorem Cpow_one (x : ℂ) : x ^ 1 = x := pow_one x

/-- ORACLE: spectral-theory/CCentreBound.v : Cmod_2PIi. `|2πi| = 2π`. -/
theorem Cmod_2PIi : ‖(⟨0, 2 * Real.pi⟩ : ℂ)‖ = 2 * Real.pi := by
  have h : (⟨0, 2 * Real.pi⟩ : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

/-- The sharp centre bound: for `G` holomorphic on the open disc `|z| < R` and continuous on
its closure, with `|G| ≤ M` on `|z| = R`, `|G(0)| ≤ M`. -/
theorem centre_bound_diffContOnCl {G : ℂ → ℂ} {Rr M : ℝ} (HR : 0 < Rr)
    (hG : DiffContOnCl ℂ G (ball 0 Rr)) (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) :
    ‖G 0‖ ≤ M := by
  have hpi := Real.pi_pos
  have hcauchy := CRemovableExtDom.cauchy_interior_dom_diffContOnCl hG
    (w := 0) (by simpa using HR)
  have hne : ∀ u, arc Rr u ≠ 0 := fun u h => by
    have := CWindingOffCenter.norm_arc HR u; rw [h, norm_zero] at this; linarith
  have hGc : Continuous fun u => G (arc Rr u) := by
    refine hG.continuousOn.comp_continuous ?_ fun u => ?_
    · rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr
    · rw [closure_ball _ HR.ne', mem_closedBall, dist_zero_right,
        CWindingOffCenter.norm_arc HR]
  have hc : Continuous fun u => G (arc Rr u) * (arc Rr u - 0)⁻¹ * arc' Rr u := by
    have ha : Continuous (arc Rr) := by rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr
    have ha' : Continuous (arc' Rr) := by rw [arc'_eq_deriv_circleMap]; exact Ccont_arc' Rr
    exact (hGc.mul ((ha.sub continuous_const).inv₀ fun u => by simpa using hne u)).mul ha'
  rw [pathint_eq (f := fun z => G z * (z - 0)⁻¹) ((Ccont_iff _).2 hc)] at hcauchy
  have hML := pathint_ML_sharp (arc Rr) (arc' Rr) (fun z => G z * (z - 0)⁻¹) 0 (2 * Real.pi) M
    (by positivity) fun u _ _ => by
      have h1 := CWindingOffCenter.norm_arc HR u
      have h2 : ‖arc' Rr u‖ = Rr := by
        rw [arc'_eq_deriv_circleMap]; exact Cmod_arc' Rr u HR.le
      simp only [sub_zero, norm_mul, norm_inv, h1, h2]
      rw [mul_assoc, inv_mul_cancel₀ HR.ne', mul_one]; exact Hbd u
  rw [hcauchy, norm_mul, Cmod_2PIi, sub_zero] at hML
  nlinarith

/-- `centre_bound` with the sharp constant `1` (same hypotheses as Rocq). -/
theorem centre_bound_sharp (G : ℂ → ℂ) (Rr M : ℝ) (HR : 0 < Rr)
    (Hptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (Hhol : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt G d z)
    (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) : ‖G 0‖ ≤ M := by
  obtain ⟨d0, Hd0⟩ := Hhol 0 (by simp; linarith)
  exact centre_bound_diffContOnCl HR
    (CRemovableExtDom.diffContOnCl_of_dom_hyps Hd0 Hptc fun z hz _ => Hhol z hz) Hbd

/-- ORACLE: spectral-theory/CCentreBound.v : centre_bound.
`|G(0)| ≤ 2M` (not sharp: `centre_bound_sharp` gives `|G(0)| ≤ M`). -/
theorem centre_bound (G : ℂ → ℂ) (Rr M : ℝ) (HR : 0 < Rr)
    (Hptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (Hhol : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt G d z)
    (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) : ‖G 0‖ ≤ 2 * M := by
  have h := centre_bound_sharp G Rr M HR Hptc Hhol Hbd
  have : 0 ≤ M := (norm_nonneg _).trans (Hbd 0)
  linarith

end TDLean.Spectral.CCentreBound
