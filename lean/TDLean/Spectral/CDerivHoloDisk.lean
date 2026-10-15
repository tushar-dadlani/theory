/-
  TDLean.Spectral.CDerivHoloDisk

  ORACLE: spectral-theory/CDerivHoloDisk.v

  What the Rocq file proves. The derivative of a disc-holomorphic function is holomorphic.
  For `0 < R`, `F` ε-δ continuous everywhere with `F' = Fp` on `|z| < R + 1`, the Cauchy-power
  tower `fs k = CAnalyticTower.fseq F R k` on the circle `|z| = R` satisfies
  `F' = fs 1` (`F_deriv_fs1`), hence `Fp = fs 1` (`Fp_eq_fs1`) and `Fp' = fs 2`
  (`Fp_deriv_fs2`) on `|z| < R/2`; so `Fp` is differentiable there (`deriv_holo_disk`), and on
  `|z| < R₂` when `F' = Fp` on `|z| < 2R₂ + 1` (`deriv_holo_radius`). Without a given `Fp`,
  `fs 1` is a derivative function of `F` that is itself differentiable on `|z| < R/2`
  (`holo_deriv_fun`, `holo_deriv_fun_radius`). Helpers: `HFc`, `HFgb`, `HFhol`,
  `inner_margin`, `inner_near`.

  Transcription. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`; Rocq's section hypotheses are
  explicit arguments, and the Prop-valued `Definition`s `HFc`, `HFgb` are theorems. Lean's
  `fseq` takes no proof arguments.

  mathlib identifications (beyond Rocq). `fs k = iteratedDeriv k F` on `|z| < R/2`
  (`fs_eq_iteratedDeriv`). The honest form (`deriv_holo_open`): if `F' = Fp` on any open set
  `U`, then `Fp` is differentiable on `U` (mathlib's `DifferentiableOn.deriv`), with no
  continuity of `F` outside `U` and no shrink; and `holo_deriv_fun_open` names the derivative
  function `deriv F`, differentiable on `U`.

  Findings. All true as stated, none vacuous. The shrinks `R + 1 → R/2` and `2R₂ + 1 → R₂`
  and the global continuity hypothesis are artefacts of the tower's clamp: `Fp` is
  holomorphic on the full disc `|z| < R + 1` (`deriv_holo_disk_full`). The choice-free
  "canonical derivative" of `holo_deriv_fun` is `fs 1`; mathlib's `deriv F` serves equally
  (it is defined by `Classical.choice`, which the repository allows).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CAnalyticTowerF
import TDLean.Spectral.CCircleBound
import TDLean.Spectral.CDerivUnique

namespace TDLean.Spectral.CDerivHoloDisk

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CAnalyticTower

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : HFc. Pointwise continuity gives `CcontC`. -/
theorem HFc (F : ℂ → ℂ)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) :
    CcontC F :=
  PerronRemovable.ptcont_CcontC F HFptc

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : HFgb. `F` is bounded on the circle. -/
theorem HFgb (F : ℂ → ℂ) (Rr : ℝ)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) :
    ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖F (arc Rr u)‖ ≤ Mg := by
  simpa only [arc_eq_circleMap] using CCircleBound.Ccont_circle_bounded F Rr (HFc F HFptc)

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : HFhol. -/
theorem HFhol (F Fp : ℂ → ℂ) (Rr : ℝ) (HFp : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt F (Fp z) z) :
    ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt F d z :=
  fun z hz => ⟨Fp z, HFp z hz⟩

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : fs. The Cauchy-power tower on `|z| = R`. -/
noncomputable def fs (F : ℂ → ℂ) (Rr : ℝ) (k : ℕ) : ℂ → ℂ := fseq F Rr k

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : inner_margin. -/
theorem inner_margin (Rr : ℝ) (z : ℂ) (Hz : ‖z‖ < Rr / 2) : 0 < Rr / 2 - ‖z‖ := by linarith

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : inner_near. -/
theorem inner_near (Rr : ℝ) (z w : ℂ) (_Hz : ‖z‖ < Rr / 2) (Hw : ‖w - z‖ < Rr / 2 - ‖z‖) :
    ‖w‖ < Rr / 2 := by
  have := norm_le_insert' w z; linarith

section DerivHoloDisk

variable {F Fp : ℂ → ℂ} {Rr : ℝ}

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : F_deriv_fs1.
Level 1 of the tower differentiates `F` on `|z| < R/2`. -/
theorem F_deriv_fs1 (HR : 0 < Rr)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFp : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt F (Fp z) z) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt F (fs F Rr 1 z) z :=
  PerronRemovable.is_Cderiv_congr F (fs F Rr 0) z _ _ (inner_margin Rr z Hz)
    (fun w hw => (CAnalyticTowerF.fseq0_eq F Rr HR (HFc F HFptc) HFptc (HFhol F Fp Rr HFp) w
      (inner_near Rr z w Hz hw)).symm)
    (fseq_chain HR (HFc F HFptc) (HFgb F Rr HFptc) 0 z Hz)

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : Fp_eq_fs1. -/
theorem Fp_eq_fs1 (HR : 0 < Rr)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFp : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt F (Fp z) z) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    Fp z = fs F Rr 1 z :=
  CDerivUnique.is_Cderiv_unique (HFp z (by linarith [norm_nonneg z]))
    (F_deriv_fs1 HR HFptc HFp z Hz)

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : Fp_deriv_fs2. -/
theorem Fp_deriv_fs2 (HR : 0 < Rr)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFp : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt F (Fp z) z) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt Fp (fs F Rr 2 z) z :=
  PerronRemovable.is_Cderiv_congr Fp (fs F Rr 1) z _ _ (inner_margin Rr z Hz)
    (fun w hw => Fp_eq_fs1 HR HFptc HFp w (inner_near Rr z w Hz hw))
    (fseq_chain HR (HFc F HFptc) (HFgb F Rr HFptc) 1 z Hz)

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : deriv_holo_disk.
`Fp` is differentiable on `|z| < R/2`. -/
theorem deriv_holo_disk (HR : 0 < Rr)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFp : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt F (Fp z) z) :
    ∀ z, ‖z‖ < Rr / 2 → ∃ d, HasDerivAt Fp d z :=
  fun z Hz => ⟨_, Fp_deriv_fs2 HR HFptc HFp z Hz⟩

end DerivHoloDisk

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : deriv_holo_radius.
`Fp` is differentiable on `|z| < R₂` when `F' = Fp` on `|z| < 2R₂ + 1`. -/
theorem deriv_holo_radius (F Fp : ℂ → ℂ) (R2 : ℝ) (HR2 : 0 < R2)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFp : ∀ z, ‖z‖ < 2 * R2 + 1 → HasDerivAt F (Fp z) z) :
    ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt Fp d z :=
  fun z Hz => deriv_holo_disk (Rr := 2 * R2) (by linarith) HFptc HFp z (by linarith)

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : holo_deriv_fun.
A derivative function of `F`, itself differentiable, on `|z| < R/2` (namely `fs F R 1`). -/
theorem holo_deriv_fun (F : ℂ → ℂ) (Rr : ℝ) (HR : 0 < Rr)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt F d z) :
    ∃ Fp : ℂ → ℂ, (∀ z, ‖z‖ < Rr / 2 → HasDerivAt F (Fp z) z) ∧
      (∀ z, ‖z‖ < Rr / 2 → ∃ d, HasDerivAt Fp d z) := by
  refine ⟨fs F Rr 1, fun z Hz => ?_, fun z Hz => ⟨fs F Rr 2 z, ?_⟩⟩
  · exact PerronRemovable.is_Cderiv_congr F (fs F Rr 0) z _ _ (inner_margin Rr z Hz)
      (fun w hw => (CAnalyticTowerF.fseq0_eq F Rr HR (HFc F HFptc) HFptc HFhol w
        (inner_near Rr z w Hz hw)).symm)
      (fseq_chain HR (HFc F HFptc) (HFgb F Rr HFptc) 0 z Hz)
  · exact fseq_chain HR (HFc F HFptc) (HFgb F Rr HFptc) 1 z Hz

/-- ORACLE: spectral-theory/CDerivHoloDisk.v : holo_deriv_fun_radius. -/
theorem holo_deriv_fun_radius (F : ℂ → ℂ) (R2 : ℝ) (HR2 : 0 < R2)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ‖z‖ < 2 * R2 + 1 → ∃ d, HasDerivAt F d z) :
    ∃ Fp : ℂ → ℂ, (∀ z, ‖z‖ < R2 → HasDerivAt F (Fp z) z) ∧
      (∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt Fp d z) := by
  obtain ⟨Fp, H1, H2⟩ := holo_deriv_fun F (2 * R2) (by linarith) HFptc HFhol
  exact ⟨Fp, fun z Hz => H1 z (by linarith), fun z Hz => H2 z (by linarith)⟩

/-! ## Beyond Rocq: mathlib's derivative, no shrink -/

/-- The tower is the tower of derivatives: `fs F R k = F⁽ᵏ⁾` on `|z| < R/2`, for `F`
continuous and holomorphic on `|z| < R`. -/
theorem fs_eq_iteratedDeriv {F : ℂ → ℂ} {Rr : ℝ} (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (ball 0 Rr)) (k : ℕ) {z : ℂ} (Hz : ‖z‖ < Rr / 2) :
    fs F Rr k z = iteratedDeriv k F z :=
  fseq_eq_iteratedDeriv hc hd k Hz

/-- Honest form: if `F' = Fp` on an open set `U`, then `Fp` is differentiable on `U`. -/
theorem deriv_holo_open {F Fp : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (HFp : ∀ z ∈ U, HasDerivAt F (Fp z) z) : ∀ z ∈ U, ∃ d, HasDerivAt Fp d z := by
  have hd : DifferentiableOn ℂ F U := fun z hz => (HFp z hz).differentiableAt.differentiableWithinAt
  have hdd := hd.deriv hU
  intro z hz
  have hev : Fp =ᶠ[nhds z] deriv F :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (HFp w hw).deriv.symm
  exact ⟨_, ((hdd z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.congr_of_eventuallyEq hev⟩

/-- `deriv_holo_disk` on the full disc `|z| < R + 1`, with no continuity hypothesis. -/
theorem deriv_holo_disk_full {F Fp : ℂ → ℂ} {Rr : ℝ}
    (HFp : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt F (Fp z) z) :
    ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt Fp d z := fun z hz =>
  deriv_holo_open (U := ball 0 (Rr + 1)) isOpen_ball
    (fun w hw => HFp w (by simpa using hw)) z (by simpa using hz)

/-- Honest `holo_deriv_fun`: on an open `U` where `F` is holomorphic, `deriv F` is a
derivative function of `F` and is itself holomorphic on `U`. -/
theorem holo_deriv_fun_open {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (HFhol : ∀ z ∈ U, ∃ d, HasDerivAt F d z) :
    (∀ z ∈ U, HasDerivAt F (deriv F z) z) ∧ DifferentiableOn ℂ (deriv F) U := by
  have hd : DifferentiableOn ℂ F U := fun z hz =>
    (HFhol z hz).choose_spec.differentiableAt.differentiableWithinAt
  exact ⟨fun z hz => ((hd z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt, hd.deriv hU⟩

end TDLean.Spectral.CDerivHoloDisk
