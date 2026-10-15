/-
  TDLean.Spectral.CMoreraDisk

  ORACLE: spectral-theory/CMoreraDisk.v

  WHAT THE ROCQ FILE PROVES. `unif_limit_holo_disk`: `CMorera.unif_limit_holo` (Weierstrass)
  with the approximants required holomorphic only on the disc `|z| < R` instead of entire:
  if `1 < R`, each `fₙ` is continuous along paths (`CcontC`) and holomorphic on `|z| < R`, `g`
  is continuous, and `fₙ → g` uniformly on `|w| < R`, then `g` is holomorphic on
  `|z| < (R − 1)/2`. The single Rocq theorem is ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv F z d` is `HasDerivAt F d z`, `Cmod` the norm,
  `CcontC` is `CSegInt.CcontC`; the ε–δ continuity of `g` is kept literally.

  MATHLIB IDENTIFICATIONS. The uniform hypothesis is `TendstoUniformlyOn fn g atTop (ball 0 R)`
  (`CMorera.tendstoUniformlyOn_of_unif`) and the theorem is mathlib's
  `TendstoLocallyUniformlyOn.differentiableOn` (`CMorera.unif_limit_holo_ball`).

  FINDINGS. True as stated, not vacuous (`unif_limit_holo_disk_nonvacuous`). As for
  `unif_limit_holo`, the shrink `R ↦ (R − 1)/2`, `1 < R` and all three continuity hypotheses
  are redundant: `unif_limit_holo_disk_ball` concludes holomorphy on the whole disc
  `|z| < R` from disc-holomorphy of the `fₙ` and uniform convergence alone. The Rocq
  observation that the proof of `unif_limit_holo` only uses holomorphy inside the disc is
  correct; `unif_limit_holo` is the special case of entire approximants
  (`unif_limit_holo_of_disk`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CMorera

namespace TDLean.Spectral.CMoreraDisk

open Complex Set Filter Topology Metric TDLean.Spectral.CSegInt TDLean.Spectral.CMorera

/-- **Honest form.** A uniform limit on `|w| < R` of functions holomorphic on `|w| < R` is
holomorphic at every `|z| < R` (no shrink, no continuity hypothesis, any `R`). -/
theorem unif_limit_holo_disk_ball (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (Rr : ℝ)
    (Hfnh : ∀ n z, ‖z‖ < Rr → ∃ d, HasDerivAt (fn n) d z)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, ‖w‖ < Rr → ‖fn n w - g w‖ ≤ eps) :
    ∀ z, ‖z‖ < Rr → ∃ d, HasDerivAt g d z := by
  intro z hz
  have hd := unif_limit_holo_ball fn g Rr
    (fun n w hw => (Hfnh n w (by simpa using hw)).choose_spec.differentiableAt
      |>.differentiableWithinAt)
    (tendstoUniformlyOn_of_unif fn g Rr Hunif)
  have hzb : z ∈ ball (0 : ℂ) Rr := by rw [mem_ball, dist_zero_right]; exact hz
  exact ⟨_, ((hd z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt⟩

/-- ORACLE: spectral-theory/CMoreraDisk.v : unif_limit_holo_disk.
Weierstrass with disc-local holomorphy of the approximants: `g` is holomorphic on
`|z| < (R − 1)/2`. (Redundant hypotheses: see `unif_limit_holo_disk_ball`.) -/
theorem unif_limit_holo_disk (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (Rr : ℝ) (HR : 1 < Rr)
    (_Hfnc : ∀ n, CcontC (fn n)) (Hfnh : ∀ n z, ‖z‖ < Rr → ∃ d, HasDerivAt (fn n) d z)
    (_Hgc : CcontC g)
    (_Hgptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖g z' - g z‖ < eps)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, ‖w‖ < Rr → ‖fn n w - g w‖ ≤ eps) :
    ∀ z, ‖z‖ < (Rr - 1) / 2 → ∃ d, HasDerivAt g d z := fun z hz =>
  unif_limit_holo_disk_ball fn g Rr Hfnh Hunif z (by linarith [norm_nonneg z])

/-- `CMorera.unif_limit_holo` (entire approximants) is the special case. -/
theorem unif_limit_holo_of_disk (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (Rr : ℝ) (HR : 1 < Rr)
    (Hfnc : ∀ n, CcontC (fn n)) (Hfnh : ∀ n z, ∃ d, HasDerivAt (fn n) d z) (Hgc : CcontC g)
    (Hgptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖g z' - g z‖ < eps)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, ‖w‖ < Rr → ‖fn n w - g w‖ ≤ eps) :
    ∀ z, ‖z‖ < (Rr - 1) / 2 → ∃ d, HasDerivAt g d z :=
  unif_limit_holo_disk fn g Rr HR Hfnc (fun n z _ => Hfnh n z) Hgc Hgptc Hunif

/-- Non-vacuity: the constant sequence `fₙ = id` satisfies every hypothesis with limit `id`. -/
theorem unif_limit_holo_disk_nonvacuous :
    ∀ z : ℂ, ‖z‖ < (2 - 1) / 2 → ∃ d, HasDerivAt (fun w : ℂ => w) d z :=
  unif_limit_holo_disk (fun _ w => w) (fun w => w) 2 one_lt_two
    (fun _ => CcontC_of_continuous continuous_id) (fun _ z _ => ⟨1, hasDerivAt_id z⟩)
    (CcontC_of_continuous continuous_id)
    (fun _ eps h => ⟨eps, h, fun _ hz => hz⟩)
    (fun eps h => ⟨0, fun _ _ _ _ => by simp [h.le]⟩)

end TDLean.Spectral.CMoreraDisk
