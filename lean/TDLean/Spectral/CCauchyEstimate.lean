/-
  TDLean.Spectral.CCauchyEstimate

  ORACLE: spectral-theory/CCauchyEstimate.v

  What the Rocq file proves. Cauchy estimates off the centre. With `Rr > 0`, `G` (ε–δ)
  continuous, `|G| ≤ M` on the circle `|z| = Rr` and `|w| ≤ Rr/2`:
  * `disk_value_bound`: if `G` is complex-differentiable on `|z| < Rr + 1`, `|G(w)| ≤ 4M`;
  * `disk_deriv_bound`: if `G' = Fd` everywhere (`Fd` differentiable and `CcontC`),
    `|Fd(w)| ≤ 8M/Rr`.
  Route: Cauchy's formula at `w` (`CRemovableExtDom.cauchy_interior_dom`,
  `CCauchyDeriv.cauchy_deriv`) and the Re/Im ML bound, with the kernel bounded through
  `|arc Rr u − w| ≥ Rr/2` (`Hgap`, `Harcne`). Helpers: `Cpow_two`, `HGc` (`ptcont → CcontC`),
  `HwR` (`|w| < Rr`).

  Transcription. `Cmod`, `Cminus`, `is_Cderiv`, `arc` are `‖·‖`, `-`, `HasDerivAt`,
  `CPathIntegral.arc` (`= circleMap 0`); `ptcont` is `CZeroListFactor.ptcont`
  (`↔ Continuous`); `CcontC` is `CSegInt.CcontC`; `Cpow` is `RootsOfUnity.Cpow`. The section
  variables become explicit arguments (each result takes the section hypotheses its Rocq
  proof uses).

  mathlib identifications (beyond Rocq). The proofs here go through mathlib's maximum modulus
  principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`) and Cauchy estimate
  (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`), under `DiffContOnCl ℂ G (ball 0 Rr)`
  only: `disk_value_bound_sharp` gives `|G(w)| ≤ M` on the whole closed disc and
  `disk_deriv_bound_sharp` gives `|G'(w)| ≤ 2M/Rr` for `|w| ≤ Rr/2`.

  Findings. Both bounds are true as stated but not sharp: the constants `4` and `8` are the
  Re/Im factor `2` of Rocq's `pathint_ML` times the kernel factor `2`; the maximum principle
  gives `1` and `2`. The hypotheses `Fd` differentiable and `CcontC Fd` of `disk_deriv_bound`
  are unused here (derivatives of entire functions are entire).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCentreBound
import TDLean.Spectral.CZeroListFactor
import TDLean.Spectral.CCauchyDeriv
import TDLean.Spectral.RootsOfUnity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

namespace TDLean.Spectral.CCauchyEstimate

open Complex Metric Set
open TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)

/-- ORACLE: spectral-theory/CCauchyEstimate.v : Cpow_two. -/
theorem Cpow_two (x : ℂ) : RootsOfUnity.Cpow x 2 = x * x := by
  simp [RootsOfUnity.Cpow]

/-- ORACLE: spectral-theory/CCauchyEstimate.v : HGc. -/
theorem HGc (G : ℂ → ℂ) (Hptc : ptcont G) : CcontC G :=
  CcontC_of_continuous ((ptcont_iff G).1 Hptc)

/-- ORACLE: spectral-theory/CCauchyEstimate.v : HwR. -/
theorem HwR (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hw : ‖w‖ ≤ Rr / 2) : ‖w‖ < Rr := by linarith

/-- ORACLE: spectral-theory/CCauchyEstimate.v : Hgap. The circle stays `Rr/2` away from `w`. -/
theorem Hgap (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hw : ‖w‖ ≤ Rr / 2) (u : ℝ) :
    Rr / 2 ≤ ‖arc Rr u - w‖ := by
  have h := norm_sub_norm_le (arc Rr u) w
  rw [CWindingOffCenter.norm_arc HR] at h
  linarith

/-- ORACLE: spectral-theory/CCauchyEstimate.v : Harcne. -/
theorem Harcne (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hw : ‖w‖ ≤ Rr / 2) (u : ℝ) :
    arc Rr u - w ≠ 0 := by
  intro h
  have := Hgap Rr w HR Hw u
  rw [h, norm_zero] at this
  linarith

/-- Every point of the sphere `|z| = Rr` is `arc Rr (arg z)`. -/
theorem arc_arg {Rr : ℝ} {z : ℂ} (hz : ‖z‖ = Rr) : arc Rr (arg z) = z := by
  rw [arc_eq_circleMap, circleMap, zero_add, ← hz, norm_mul_exp_arg_mul_I]

/-- Beyond Rocq (maximum modulus): for `G` holomorphic on `|z| < Rr`, continuous on the
closed disc, with `|G| ≤ M` on the circle, `|G(w)| ≤ M` for every `|w| ≤ Rr`. -/
theorem disk_value_bound_sharp {G : ℂ → ℂ} {Rr M : ℝ} (HR : 0 < Rr)
    (hd : DiffContOnCl ℂ G (ball 0 Rr)) (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) {w : ℂ}
    (Hw : ‖w‖ ≤ Rr) : ‖G w‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz => ?_) ?_
  · rw [frontier_ball _ HR.ne', mem_sphere_zero_iff_norm] at hz
    rw [← arc_arg hz]; exact Hbd _
  · rw [closure_ball _ HR.ne', mem_closedBall_zero_iff]; exact Hw

/-- Beyond Rocq (Cauchy estimate on `ball w (Rr/2)`): `|G'(w)| ≤ 2M/Rr` for `|w| ≤ Rr/2`. -/
theorem disk_deriv_bound_sharp {G : ℂ → ℂ} {Rr M : ℝ} (HR : 0 < Rr)
    (hd : DiffContOnCl ℂ G (ball 0 Rr)) (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) {w : ℂ}
    (Hw : ‖w‖ ≤ Rr / 2) : ‖deriv G w‖ ≤ 2 * M / Rr := by
  have hsub : ball w (Rr / 2) ⊆ ball 0 Rr := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z w
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < Rr / 2)
    (hd.mono hsub) (C := M) fun z hz => by
      rw [mem_sphere, dist_eq_norm] at hz
      refine disk_value_bound_sharp HR hd Hbd ?_
      have := norm_le_norm_add_norm_sub' z w
      linarith
  rwa [div_div_eq_mul_div, mul_comm M 2] at h

private theorem diffContOnCl_of_hyps {G : ℂ → ℂ} {Rr : ℝ} (Hptc : ptcont G)
    (Hhol : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt G d z) : DiffContOnCl ℂ G (ball 0 Rr) := by
  refine ⟨fun z hz => ?_, ((ptcont_iff G).1 Hptc).continuousOn⟩
  rw [mem_ball_zero_iff] at hz
  exact (Hhol z (by linarith)).choose_spec.differentiableAt.differentiableWithinAt

/-- ORACLE: spectral-theory/CCauchyEstimate.v : disk_value_bound.
`|G(w)| ≤ 4M` for `|w| ≤ Rr/2` (not sharp: `disk_value_bound_sharp` gives `M`). -/
theorem disk_value_bound (G : ℂ → ℂ) (Rr M : ℝ) (w : ℂ) (HR : 0 < Rr) (Hptc : ptcont G)
    (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) (Hw : ‖w‖ ≤ Rr / 2)
    (Hhol : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt G d z) : ‖G w‖ ≤ 4 * M := by
  have h := disk_value_bound_sharp HR (diffContOnCl_of_hyps Hptc Hhol) Hbd
    (w := w) (by linarith)
  have : 0 ≤ M := (norm_nonneg _).trans (Hbd 0)
  linarith

/-- ORACLE: spectral-theory/CCauchyEstimate.v : disk_deriv_bound.
`|G'(w)| ≤ 8M/Rr` for `|w| ≤ Rr/2` (not sharp: `disk_deriv_bound_sharp` gives `2M/Rr`). -/
theorem disk_deriv_bound (G : ℂ → ℂ) (Rr M : ℝ) (w : ℂ) (HR : 0 < Rr) (_Hptc : ptcont G)
    (Hbd : ∀ u, ‖G (arc Rr u)‖ ≤ M) (Hw : ‖w‖ ≤ Rr / 2) (Fd : ℂ → ℂ)
    (HFd : ∀ z, HasDerivAt G (Fd z) z) (_HFdhol : ∀ z, ∃ d, HasDerivAt Fd d z)
    (_HFdcc : CcontC Fd) : ‖Fd w‖ ≤ 8 * M / Rr := by
  have hdiff : Differentiable ℂ G := fun z => (HFd z).differentiableAt
  have h := disk_deriv_bound_sharp HR hdiff.diffContOnCl Hbd Hw
  rw [(HFd w).deriv] at h
  have : 0 ≤ M := (norm_nonneg _).trans (Hbd 0)
  refine h.trans (div_le_div_of_nonneg_right ?_ HR.le)
  linarith

end TDLean.Spectral.CCauchyEstimate
