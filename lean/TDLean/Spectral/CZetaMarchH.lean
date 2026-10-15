/-
  TDLean.Spectral.CZetaMarchH

  ORACLE: spectral-theory/CZetaMarchH.v

  WHAT THE ROCQ FILE PROVES. In a section with `F` pointwise continuous and holomorphic on
  `{Re > 0}` and `F = 0` on `{Re > 1}`:
  * `march_step_h`: a zero disc of radius `a/7` at `x₀ + iy` gives one at `x₁ + iy` when
    `a ≤ x₁`, `|x₁ − x₀| < a/14` (via `CScaledDisk.scaled_disk_zero`);
  * `march_to_h`: from a zero disc at `2 + iy`, every interpolation point
    `2 + (i/N)(a − 2) + iy`, `i ≤ N`, carries a zero disc of radius `a/7`;
  * `region_reach`: `F = 0` on all of `{Re > 0}`.
  All three are ported, with the section variables as explicit arguments.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv` is `HasDerivAt`, `Cmod` the norm,
  `mkC x y` is `⟨x, y⟩ : ℂ`, `INR` the cast `ℕ → ℝ`.

  MATHLIB IDENTIFICATION. Every result is an instance of the identity theorem on the convex
  half-plane (`CScaledDisk.halfplane_zero`, i.e. mathlib's
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`); no march is needed.

  FINDINGS. True, not vacuous. The `{Re > 1}` hypothesis of the section is unused by the two
  lemmas (they use only the given seed disc), and the continuity hypothesis is unused
  everywhere. `region_reach_open` is the honest form: vanishing on ANY nonempty open subset
  of `{Re > 0}` already forces `F = 0` on `{Re > 0}`. The name mentions ζ, but `F` is an
  abstract function; nothing about ζ is proved. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CScaledDisk
import TDLean.Spectral.CIdentityProp
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CZetaMarchH

open Complex Set

/-- If the centre has positive real part, a zero disc around it gives `F = 0` on the
half-plane, hence on every disc of radius `r ≤ c` around a point of real part `c`. -/
theorem disc_of_halfplane (F : ℂ → ℂ) (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (z0 : ℂ) (hz0 : 0 < z0.re) (r0 : ℝ) (hr0 : 0 < r0) (H0 : ∀ z, ‖z - z0‖ < r0 → F z = 0)
    (w : ℂ) (r : ℝ) (hr : r ≤ w.re) : ∀ z, ‖z - w‖ < r → F z = 0 := by
  intro z hz
  refine CScaledDisk.halfplane_zero F HFhol z0 hz0 r0 hr0 H0 z ?_
  have h1 : |(z - w).re| ≤ ‖z - w‖ := abs_re_le_norm _
  rw [sub_re] at h1
  linarith [neg_abs_le (z.re - w.re)]

/-- ORACLE: spectral-theory/CZetaMarchH.v : march_step_h.
A zero disc of radius `a/7` at `x₀ + iy` moves to `x₁ + iy` when `a ≤ x₁`, `|x₁ − x₀| < a/14`. -/
theorem march_step_h (F : ℂ → ℂ)
    (_HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (_Hvanish : ∀ z, 1 < z.re → F z = 0)
    (a : ℝ) (Ha : 0 < a) (x0 x1 y : ℝ) (Hx1 : a ≤ x1)
    (H0 : ∀ z, ‖z - ⟨x0, y⟩‖ < a / 7 → F z = 0) (Hstep : |x1 - x0| < a / 14) :
    ∀ z, ‖z - ⟨x1, y⟩‖ < a / 7 → F z = 0 := by
  have hx0 : 0 < x0 := by linarith [le_abs_self (x1 - x0)]
  exact disc_of_halfplane F HFhol ⟨x0, y⟩ hx0 (a / 7) (by linarith) H0 _ _
    (by change a / 7 ≤ x1; linarith)

/-- ORACLE: spectral-theory/CZetaMarchH.v : march_to_h.
From a zero disc at `2 + iy`, every point `2 + (i/N)(a − 2) + iy`, `i ≤ N`, carries a zero
disc of radius `a/7` (`0 < a ≤ 2`). -/
theorem march_to_h (F : ℂ → ℂ)
    (_HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (_Hvanish : ∀ z, 1 < z.re → F z = 0)
    (a : ℝ) (Ha : 0 < a) (Ha2 : a ≤ 2) (y : ℝ)
    (Hbase : ∀ z, ‖z - ⟨2, y⟩‖ < a / 7 → F z = 0) (N : ℕ) (HN : 0 < N)
    (_Hbnd : |a - 2| < (N : ℝ) * (a / 14)) (i : ℕ) (Hi : i ≤ N) :
    ∀ z, ‖z - ⟨2 + (i : ℝ) / N * (a - 2), y⟩‖ < a / 7 → F z = 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast HN
  have hfrac : (i : ℝ) / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast Hi)
  have hc : a ≤ 2 + (i : ℝ) / N * (a - 2) := by nlinarith
  exact disc_of_halfplane F HFhol ⟨2, y⟩ (by norm_num) (a / 7) (by linarith) Hbase _ _
    (by change a / 7 ≤ 2 + (i : ℝ) / N * (a - 2); linarith)

/-- **Honest form.** `F` holomorphic on `{Re > 0}` and vanishing on a nonempty open subset
`U ⊆ {Re > 0}` vanishes on all of `{Re > 0}`. -/
theorem region_reach_open (F : ℂ → ℂ) (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (U : Set ℂ) (hU : IsOpen U) (hne : U.Nonempty) (hUsub : U ⊆ {z | 0 < z.re})
    (Hvan : ∀ z ∈ U, F z = 0) : ∀ w, 0 < w.re → F w = 0 := by
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z0 hz0
  exact CScaledDisk.halfplane_zero F HFhol z0 (hUsub hz0) r hr fun z hz =>
    Hvan z (hball (by rwa [Metric.mem_ball, dist_eq_norm]))

/-- ORACLE: spectral-theory/CZetaMarchH.v : region_reach.
`F` holomorphic on `{Re > 0}` and `0` on `{Re > 1}` is `0` on `{Re > 0}`. -/
theorem region_reach (F : ℂ → ℂ)
    (_HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (Hvanish : ∀ z, 1 < z.re → F z = 0) : ∀ w, 0 < w.re → F w = 0 :=
  region_reach_open F HFhol {z | 1 < z.re} (isOpen_lt continuous_const continuous_re)
    ⟨2, by norm_num⟩ (fun z (hz : 1 < z.re) => show 0 < z.re by linarith) Hvanish

end TDLean.Spectral.CZetaMarchH
