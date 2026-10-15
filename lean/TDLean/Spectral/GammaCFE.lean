/-
  TDLean.Spectral.GammaCFE

  ORACLE: spectral-theory/GammaCFE.v

  WHAT THE ROCQ FILE PROVES. For the repository's `GammaC` (near piece + tail piece):
  * `GammaC_FE_real`: `GammaC (s + 1) = s · GammaC s` for real `s > 0` (from `GammaC_agree`
    and the real recurrence `Gam_recur`);
  * `FE_diff z = GammaC (z + 1) − z · GammaC z` vanishes on `ℝ_{>0}` (`FE_diff_vanishes_real`)
    and has a complex derivative on `Re z > 0` (`FE_diff_holo`);
  * `GammaC_FE_from_identity`: if `FE_diff = 0` on `Re z > 0`, then `GammaC_FE` (the complex
    functional equation on `Re z > 0`) holds. The Rocq file leaves the hypothesis open
    ("REMAINING GAP: the identity theorem").

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `RtoC` the cast, `Cadd`/`Cmul`/`Cminus` are
  `+`/`*`/`-`, `is_Cderiv F z d` is `HasDerivAt F d z` (`Holomorphic.is_Cderiv_iff_hasDerivAt`).

  MATHLIB IDENTIFICATIONS / BEYOND ROCQ.
  * **`FE_diff_eq_zero`: `FE_diff z = 0` for every `Re z > 0`**, hence **`GammaC_FE_holds`**:
    the complex functional equation holds unconditionally on the right half-plane. It is
    mathlib's `Complex.Gamma_add_one` through `GammaC.GammaC_eq_Gamma` (no identity theorem
    needed); `FE_diff_eq_zero_identity` also derives it the Rocq way, by mathlib's identity
    theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) from the two Rocq facts.
  * `FE_diff_hasDerivAt`: the explicit derivative `GammaC'(z+1) − GammaC z − z·GammaC'(z)`.

  FINDINGS. All statements true and non-vacuous. The "remaining gap" is closed:
  `GammaC_FE_from_identity`'s hypothesis is a theorem (`FE_diff_eq_zero`).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaC
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

namespace TDLean.Spectral.GammaCFE

open Filter Topology
open TDLean.Spectral.GammaC (GammaC GammaC_agree GammaC_eq_Gamma hasDerivAt_GammaC)
open TDLean.Spectral.GammaNearCHolo (dgnearC)
open TDLean.Spectral.GammaTailC (dgtailC)

/-! ## A. The FE on the positive real axis -/

/-- ORACLE: spectral-theory/GammaCFE.v : GammaC_FE_real.
`GammaC (s + 1) = s · GammaC s` for real `s > 0`. -/
theorem GammaC_FE_real (s : ℝ) (Hs : 0 < s) :
    GammaC ((s : ℂ) + 1) = (s : ℂ) * GammaC (s : ℂ) := by
  have h1 : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, GammaC_agree (s + 1) (by linarith), GammaRecur.Gam_recur s Hs,
    GammaC_agree s Hs]
  push_cast; ring

/-! ## B. The difference `LHS − RHS` -/

/-- ORACLE (definition): spectral-theory/GammaCFE.v : FE_diff.
`GammaC (z + 1) − z · GammaC z`. -/
noncomputable def FE_diff (z : ℂ) : ℂ := GammaC (z + 1) - z * GammaC z

/-- ORACLE: spectral-theory/GammaCFE.v : FE_diff_vanishes_real. -/
theorem FE_diff_vanishes_real (s : ℝ) (Hs : 0 < s) : FE_diff (s : ℂ) = 0 := by
  rw [FE_diff, GammaC_FE_real s Hs, sub_self]

/-- `FE_diff` has derivative `GammaC'(z+1) − (GammaC z + z · GammaC'(z))` on `Re z > 0`. -/
theorem FE_diff_hasDerivAt (z : ℂ) (Hz : 0 < z.re) :
    HasDerivAt FE_diff ((dgnearC (z + 1) + dgtailC (z + 1)) -
      (1 * GammaC z + z * (dgnearC z + dgtailC z))) z := by
  have Hz1 : 0 < (z + 1).re := by simp; linarith
  have h1 : HasDerivAt (fun w => GammaC (w + 1)) (dgnearC (z + 1) + dgtailC (z + 1)) z := by
    simpa using (hasDerivAt_GammaC (z + 1) Hz1).comp z ((hasDerivAt_id z).add_const 1)
  exact h1.sub ((hasDerivAt_id z).mul (hasDerivAt_GammaC z Hz))

/-- ORACLE: spectral-theory/GammaCFE.v : FE_diff_holo.
`FE_diff` has a complex derivative at every `z` with `Re z > 0`. -/
theorem FE_diff_holo (z : ℂ) (Hz : 0 < z.re) : ∃ d, HasDerivAt FE_diff d z :=
  ⟨_, FE_diff_hasDerivAt z Hz⟩

/-! ## C. Reduction to the identity theorem -/

/-- ORACLE (definition): spectral-theory/GammaCFE.v : GammaC_FE.
The complex functional equation on `Re z > 0`. -/
def GammaC_FE : Prop := ∀ z : ℂ, 0 < z.re → GammaC (z + 1) = z * GammaC z

/-- ORACLE: spectral-theory/GammaCFE.v : GammaC_FE_from_identity.
If `FE_diff` vanishes on `Re z > 0`, the complex FE holds there. -/
theorem GammaC_FE_from_identity (Hid : ∀ z : ℂ, 0 < z.re → FE_diff z = 0) : GammaC_FE :=
  fun z Hz => sub_eq_zero.1 (Hid z Hz)

/-! ## Beyond Rocq: the gap is closed -/

/-- **`FE_diff z = 0` on `Re z > 0`** (mathlib's `Complex.Gamma_add_one`). -/
theorem FE_diff_eq_zero (z : ℂ) (Hz : 0 < z.re) : FE_diff z = 0 := by
  have Hz1 : 0 < (z + 1).re := by simp; linarith
  have hz0 : z ≠ 0 := by rintro rfl; simp at Hz
  rw [FE_diff, GammaC_eq_Gamma _ Hz1, GammaC_eq_Gamma _ Hz, Complex.Gamma_add_one z hz0,
    sub_self]

/-- **The complex functional equation of `GammaC` holds on `Re z > 0`** (unconditionally). -/
theorem GammaC_FE_holds : GammaC_FE := GammaC_FE_from_identity FE_diff_eq_zero

/-- The Rocq route, completed: the identity theorem (mathlib) applied to `FE_diff_holo` and
`FE_diff_vanishes_real` gives `FE_diff = 0` on `Re z > 0`. -/
theorem FE_diff_eq_zero_identity (z : ℂ) (Hz : 0 < z.re) : FE_diff z = 0 := by
  set U : Set ℂ := {w | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ FE_diff U := fun w hw =>
    (FE_diff_hasDerivAt w hw).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ FE_diff U := hd.analyticOnNhd hU
  have hpc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), FE_diff w = (0 : ℂ → ℂ) w := by
    have hT : Tendsto (fun r : ℝ => ((r : ℂ))) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans
          (by simp)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    have hev : ∀ᶠ r : ℝ in 𝓝[≠] 1, FE_diff (r : ℂ) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with r hr
      exact FE_diff_vanishes_real r hr
    exact (hT.frequently hev.frequently)
  have := han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hpc h1 hfreq
  exact this Hz

end TDLean.Spectral.GammaCFE
