/-
  TDLean.Spectral.CPtcontPath

  ORACLE: spectral-theory/CPtcontPath.v

  WHAT IS PROVED. All six Rocq results: `|Re c| ≤ |c|`, `|Im c| ≤ |c|`; Rocq's
  `continuity_pt` is the ε-δ condition (`contpt_epsdel`, `epsdel_contpt`); a continuous path
  `h : ℝ → ℂ` is ε-δ continuous in modulus (`Ccont_Cmod_cont`); and the headline
  `ptcont_path`: if `F : ℂ → ℂ` is (ε-δ) continuous at every point `γ u` of a continuous path
  `γ`, then `u ↦ F (γ u)` is continuous.

  MATHLIB IDENTIFICATIONS. `continuity_pt f x ↔ ContinuousAt f x` (`CoqReals.continuity_pt_iff`);
  the ε-δ forms are `Metric.continuousAt_iff`; `Ccont ↔ Continuous` (`CIntegral2.Ccont_iff`).
  The ε-δ hypothesis of `ptcont_path` is exactly `∀ u, ContinuousAt F (γ u)`
  (`ptcont_hyp_iff`), and the theorem is `ContinuousAt.comp` (`ptcont_path_mathlib`).
  `Rabs_Re_le_Cmod` is `Complex.abs_re_le_norm`.

  FINDINGS. All true as stated, none vacuous. Axioms: the standard three.
-/
import TDLean.Spectral.CContBounded
import TDLean.Spectral.CIntegral2

namespace TDLean.Spectral.CPtcontPath

open Complex TDLean.Spectral.CoqReals TDLean.Spectral.CIntegral2

/-- ORACLE: spectral-theory/CPtcontPath.v : Rabs_Re_le_Cmod. -/
theorem Rabs_Re_le_Cmod (c : ℂ) : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c

/-- ORACLE: spectral-theory/CPtcontPath.v : Rabs_Im_le_Cmod. -/
theorem Rabs_Im_le_Cmod (c : ℂ) : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c

/-- ORACLE: spectral-theory/CPtcontPath.v : contpt_epsdel. -/
theorem contpt_epsdel (f : ℝ → ℝ) (x : ℝ) (H : continuity_pt f x) :
    ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ y, |y - x| < del → |f y - f x| < eps := by
  rw [continuity_pt_iff, Metric.continuousAt_iff] at H
  intro eps heps
  obtain ⟨d, hd, h⟩ := H eps heps
  exact ⟨d, hd, fun y hy => by simpa [Real.dist_eq] using h (by simpa [Real.dist_eq] using hy)⟩

/-- ORACLE: spectral-theory/CPtcontPath.v : epsdel_contpt. -/
theorem epsdel_contpt (f : ℝ → ℝ) (x : ℝ)
    (H : ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ y, |y - x| < del → |f y - f x| < eps) :
    continuity_pt f x := by
  rw [continuity_pt_iff, Metric.continuousAt_iff]
  intro eps heps
  obtain ⟨d, hd, h⟩ := H eps heps
  exact ⟨d, hd, fun {y} hy => by
    simpa [Real.dist_eq] using h y (by simpa [Real.dist_eq] using hy)⟩

/-- ORACLE: spectral-theory/CPtcontPath.v : Ccont_Cmod_cont. -/
theorem Ccont_Cmod_cont (h : ℝ → ℂ) (x : ℝ) (hh : Continuous h) :
    ∀ del, 0 < del → ∃ alp, 0 < alp ∧ ∀ y, |y - x| < alp → ‖h y - h x‖ < del := by
  intro del hdel
  obtain ⟨a, ha, hb⟩ := Metric.continuousAt_iff.1 hh.continuousAt del hdel
  exact ⟨a, ha, fun y hy => by
    simpa [dist_eq_norm, Real.dist_eq] using hb (by simpa [Real.dist_eq] using hy)⟩

/-- The Rocq ε-δ hypothesis on `F` is `ContinuousAt F z`. -/
theorem ptcont_hyp_iff (F : ℂ → ℂ) (z : ℂ) :
    (∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) ↔
      ContinuousAt F z := by
  rw [Metric.continuousAt_iff]
  simp only [dist_eq_norm]

/-- mathlib form of `ptcont_path`: `ContinuousAt.comp`. -/
theorem ptcont_path_mathlib (F : ℂ → ℂ) (gam : ℝ → ℂ) (hgam : Continuous gam)
    (hF : ∀ u, ContinuousAt F (gam u)) : Continuous fun u => F (gam u) :=
  continuous_iff_continuousAt.2 fun u => (hF u).comp hgam.continuousAt

/-- ORACLE: spectral-theory/CPtcontPath.v : ptcont_path.
    `F` ε-δ continuous at every `γ u`, `γ` continuous ⟹ `u ↦ F (γ u)` continuous. -/
theorem ptcont_path (F : ℂ → ℂ) (gam : ℝ → ℂ) (hgam : Continuous gam)
    (hF : ∀ u eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - gam u‖ < del → ‖F z' - F (gam u)‖ < eps) :
    Continuous fun u => F (gam u) :=
  ptcont_path_mathlib F gam hgam fun u => (ptcont_hyp_iff F (gam u)).1 (hF u)

/-- `ptcont_path` with the Rocq `Ccont` hypothesis and conclusion. -/
theorem ptcont_path_Ccont (F : ℂ → ℂ) (gam : ℝ → ℂ) (hgam : Ccont gam)
    (hF : ∀ u eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - gam u‖ < del → ‖F z' - F (gam u)‖ < eps) :
    Ccont fun u => F (gam u) :=
  (Ccont_iff _).2 (ptcont_path F gam ((Ccont_iff _).1 hgam) hF)

end TDLean.Spectral.CPtcontPath
