/-
  TDLean.Spectral.CZetaDeriv

  ORACLE: spectral-theory/CZetaDeriv.v

  WHAT IS PROVED. Both Rocq results: each Euler–Maclaurin term `w ↦ gtermC w n` is
  complex-differentiable at every `s ≠ 1` (`gtermC_holo`), and the pole term
  `w ↦ 1/(w - 1)` is complex-differentiable at every `s ≠ 1` (`zetaC_head_holo`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `is_Cderiv ↔ HasDerivAt` (`Holomorphic`), the
  rules are mathlib's `HasDerivAt` calculus; `Cpw c v = exp (v · ln c)` (`CPower.Cpw_eq_exp`)
  is differentiable in `v` for every real `c`. Through `CZetaTerm.gtermC_eq_zetaDiff`
  (`gtermC s n = TDLean.Zeta.zetaDiff s n` for `s ≠ 1`), `gtermC_holo` extends the
  repository's `TDLean.Zeta.differentiableAt_zetaDiff` (stated for `Re s > 0`) to every
  `s ≠ 1`: `differentiableAt_zetaDiff_of_ne_one`. The head term is the `1/(s-1)` of
  `TDLean.Zeta.zetaCont s = 1/(s-1) + zetaDiffSum s` (`zetaCont_sub_head`), whose
  holomorphy the repository proves (`TDLean.Zeta.differentiableAt_zetaCont`).

  FINDINGS. Both true as stated; the hypotheses `1 - s ≠ 0`, `s - 1 ≠ 0` are needed only for
  the `(1 - w)⁻¹` factor and the pole. `gtermC_holo` is genuinely stronger than the
  repository's term lemma (no `Re s > 0`). Axioms: the standard three.
-/
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CPower
import TDLean.Spectral.CDeriv

namespace TDLean.Spectral.CZetaDeriv

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CZetaTerm

/-- `w ↦ Cpw c (f w)` is differentiable wherever `f` is, for every real base `c`. -/
theorem differentiableAt_Cpw_comp (c : ℝ) {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s) :
    DifferentiableAt ℂ (fun w => Cpw c (f w)) s := by
  simp only [CPower.Cpw_eq_exp]; fun_prop

/-- `gtermC · n` is complex-differentiable at every `s ≠ 1`. -/
theorem differentiableAt_gtermC (n : ℕ) {s : ℂ} (hs : 1 - s ≠ 0) :
    DifferentiableAt ℂ (fun w => gtermC w n) s := by
  unfold gtermC gC GC
  have hinv : DifferentiableAt ℂ (fun w : ℂ => (1 - w)⁻¹) s :=
    ((differentiableAt_const _).sub differentiableAt_id).inv hs
  refine (differentiableAt_Cpw_comp _ differentiableAt_id.neg).sub
    (((differentiableAt_Cpw_comp _ ((differentiableAt_const _).sub differentiableAt_id)).mul
      hinv).sub ((differentiableAt_Cpw_comp _
        ((differentiableAt_const _).sub differentiableAt_id)).mul hinv))

/-- ORACLE: spectral-theory/CZetaDeriv.v : gtermC_holo. -/
theorem gtermC_holo (n : ℕ) (s : ℂ) (hs : 1 - s ≠ 0) :
    ∃ d, HasDerivAt (fun w => gtermC w n) d s :=
  ⟨_, (differentiableAt_gtermC n hs).hasDerivAt⟩

/-- ORACLE: spectral-theory/CZetaDeriv.v : zetaC_head_holo. -/
theorem zetaC_head_holo (s : ℂ) (hs : s - 1 ≠ 0) :
    ∃ d, HasDerivAt (fun w => (w - 1)⁻¹) d s :=
  ⟨_, ((differentiableAt_id.sub (differentiableAt_const _)).inv hs).hasDerivAt⟩

/-- The repository's `zetaDiff · n` is differentiable at every `s ≠ 1` (the repository's
    `TDLean.Zeta.differentiableAt_zetaDiff` assumes `Re s > 0`). -/
theorem differentiableAt_zetaDiff_of_ne_one (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => TDLean.Zeta.zetaDiff w n) s := by
  have hev : (fun w => gtermC w n) =ᶠ[𝓝 s] fun w => TDLean.Zeta.zetaDiff w n := by
    filter_upwards [isOpen_ne.mem_nhds hs] with w hw using gtermC_eq_zetaDiff w hw n
  exact (differentiableAt_gtermC n (sub_ne_zero.2 (Ne.symm hs))).congr_of_eventuallyEq hev.symm

/-- The head term is the pole part of the repository's ζ:
    `zetaCont s - (s - 1)⁻¹ = zetaDiffSum s`. -/
theorem zetaCont_sub_head (s : ℂ) :
    TDLean.Zeta.zetaCont s - (s - 1)⁻¹ = TDLean.Zeta.zetaDiffSum s := by
  rw [TDLean.Zeta.zetaCont, one_div]; ring

end TDLean.Spectral.CZetaDeriv
