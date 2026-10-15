/-
  TDLean.Spectral.CScaledDisk

  ORACLE: spectral-theory/CScaledDisk.v

  WHAT THE ROCQ FILE PROVES.
  * `tower_vanish_from_local`: for the origin-clamped Cauchy tower `fₖ = fseq g R k`
    (`CAnalyticTower`), if `f₀` vanishes on a disc `|w| < δ` then every level vanishes at `0`
    (each `fₖ` vanishes on `|w| < dₖ`, so its derivative `fₖ₊₁` does on `|w| < dₖ/2`).
  * `scaled_disk_zero`: if `F` is pointwise continuous and holomorphic on `{Re > 0}`, and `F`
    vanishes on a disc `|z − z₀| < r₀` with `6ε < Re z₀`, then `F` vanishes on `|z − z₀| < ε`
    (Rocq: clamp `G(w) = F(z₀ + εw)`, run its tower, `identity_at_zero_D`).
  Both Rocq results are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv F z d` is `HasDerivAt F d z`, `Cmod` the norm,
  `Re z` is `z.re`; `fseq g R HR Hg k` is `CAnalyticTower.fseq g R k` (proof arguments
  dropped). The ε–δ continuity is kept literally.

  MATHLIB IDENTIFICATIONS. `scaled_disk_zero` is an instance of the identity theorem
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` on the convex (hence
  preconnected) half-plane `{Re > 0}`, with analyticity from `DifferentiableOn.analyticOnNhd`.

  FINDINGS. Both true as stated, neither vacuous. `scaled_disk_zero` is much weaker than the
  truth: `halfplane_zero` shows `F` vanishes on the whole half-plane `{Re > 0}` as soon as it
  vanishes near one point `z₀` with `Re z₀ > 0` — the radius `ε`, the condition `6ε < Re z₀`
  and the pointwise-continuity hypothesis are artifacts of the clamped-tower proof.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CAnalyticTower
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.CScaledDisk

open Complex Set Filter Topology Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CAnalyticTower (fseq fseq_chain)

/-- ORACLE: spectral-theory/CScaledDisk.v : tower_vanish_from_local.
If the base level of the clamped tower vanishes near `0`, every level vanishes at `0`. -/
theorem tower_vanish_from_local (g : ℂ → ℂ) (Rr : ℝ) (HR : 0 < Rr) (Hg : CcontC g)
    (Hgb : ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (delta : ℝ) (Hd : 0 < delta)
    (Hbase : ∀ w, ‖w‖ < delta → fseq g Rr 0 w = 0) : ∀ k, fseq g Rr k 0 = 0 := by
  have Hind : ∀ k, ∃ dk, 0 < dk ∧ dk ≤ Rr / 2 ∧ ∀ w, ‖w‖ < dk → fseq g Rr k w = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨min delta (Rr / 2), lt_min Hd (by linarith), min_le_right _ _, fun w hw => ?_⟩
      exact Hbase w (hw.trans_le (min_le_left _ _))
    | succ k ih =>
      obtain ⟨dk, hdk, hdkR, hk⟩ := ih
      refine ⟨dk / 2, by linarith, by linarith, fun w hw => ?_⟩
      have hchain := fseq_chain HR Hg Hgb k w (by linarith)
      have hloc : fseq g Rr k =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
        filter_upwards [ball_mem_nhds w (by linarith : (0 : ℝ) < dk / 2)] with v hv
        refine hk v ?_
        rw [mem_ball, dist_eq_norm] at hv
        have := norm_le_insert' v w
        linarith
      exact hchain.unique ((hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq hloc)
  intro k
  obtain ⟨dk, hdk, _, hk⟩ := Hind k
  exact hk 0 (by simpa using hdk)

/-- **Honest form (identity theorem).** A function holomorphic on `{Re > 0}` that vanishes on
a neighbourhood of one point `z₀` with `Re z₀ > 0` vanishes on the whole half-plane. -/
theorem halfplane_zero (F : ℂ → ℂ) (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (z0 : ℂ) (hz0 : 0 < z0.re) (r0 : ℝ) (hr0 : 0 < r0)
    (Hzero : ∀ z, ‖z - z0‖ < r0 → F z = 0) : ∀ z, 0 < z.re → F z = 0 := by
  set U : Set ℂ := {z | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ F U := fun z hz =>
    (HFhol z hz).choose_spec.differentiableAt.differentiableWithinAt
  have hev : F =ᶠ[𝓝 z0] 0 := by
    filter_upwards [ball_mem_nhds z0 hr0] with v hv
    exact Hzero v (by rwa [mem_ball, dist_eq_norm] at hv)
  intro z hz
  exact (hd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt 0).isPreconnected hz0 hev hz

/-- ORACLE: spectral-theory/CScaledDisk.v : scaled_disk_zero.
Local vanishing near `z₀` propagates to `|z − z₀| < ε` when `6ε < Re z₀` (the truth is the
whole half-plane: `halfplane_zero`). -/
theorem scaled_disk_zero (F : ℂ → ℂ)
    (_HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z) (z0 : ℂ) (eps r0 : ℝ) (Heps : 0 < eps)
    (H6 : 6 * eps < z0.re) (Hr0 : 0 < r0) (Hzero : ∀ z, ‖z - z0‖ < r0 → F z = 0) :
    ∀ z, ‖z - z0‖ < eps → F z = 0 := by
  intro z hz
  refine halfplane_zero F HFhol z0 (by linarith) r0 Hr0 Hzero z ?_
  have h1 : |(z - z0).re| ≤ ‖z - z0‖ := abs_re_le_norm _
  rw [sub_re] at h1
  linarith [neg_abs_le (z.re - z0.re)]

end TDLean.Spectral.CScaledDisk
