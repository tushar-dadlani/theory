/-
  TDLean.Spectral.CPrimitive

  ORACLE: spectral-theory/CPrimitive.v

  WHAT IS PROVED. For `F` entire (a complex derivative at every point, and `CcontC F`), the
  segment integral from a base point, `Prim z = ∫_{[z0, z]} F`, is a primitive: `Prim' = F`
  (`Prim_deriv`); hence the integral of `F` over every closed `C¹` path vanishes
  (`pathint_loop_holo`). Steps: Goursat gives `Prim (z+k) − Prim z = ∫_{[z, z+k]} F`
  (`Prim_diff`), continuity of `F` at `z` (`Fcont_pt`) and the ML bound make the remainder
  `o(k)`. Helpers: constant, negated and subtracted segment integrals (`CcontC_const`,
  `Cintf_const01`, `seg_int_const`, `seg_int_opp`, `seg_int_sub`). All 9 Rocq results and the
  definition `Prim` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`; `is_Cderiv F z d` is `HasDerivAt F d z`;
  `derivable_pt_lim g s l` is `HasDerivAt g l s`; `seg_int`, `pathint`, `Cintf` are the
  repository's transcriptions (`CSegInt`, `CPathIntegral`, `CIntegral2`), equal to mathlib
  interval integrals for continuous integrands; the continuity witnesses of Rocq (`Hk`, `Hc`,
  `Hog`, `Hfg`) are not arguments of those functions in Lean; the Section variables `F HF Hhol
  z0` become explicit arguments.

  PROOF. `Prim_deriv` and `Prim_diff` are proved through the repository's primitive of an
  entire function, `TDLean.Newman.radialPrimitive` (`hasDerivAt_radialPrimitive` on `univ`),
  and the segment FTC `CGoursatFTC.seg_FTC_coq`: `Prim z = R z − R z0` (`Prim_eq_radial`),
  instead of re-running the `ε`-`δ` estimate. `pathint_loop_holo` is
  `CPathFTC.pathint_primitive_loop` with `H = Prim`, as in Rocq.

  MATHLIB IDENTIFICATIONS. `Prim` witnesses mathlib's `Complex.IsExactOn F univ`
  (`isExactOn_univ_Prim`; mathlib proves the same by Morera/wedge integrals,
  `Differentiable.isExactOn_univ`). `Prim z0 z` is `TDLean.Newman.chordIntegral F z0 z`
  (`Prim_eq_chordIntegral`). For the circle, the loop theorem is mathlib's
  `circleIntegral_eq_zero_of_differentiable_on_off_countable` (`circleIntegral_holo_eq_zero`,
  also derived here from `pathint_loop_holo` through `CPathIntegral.pathint_arc_eq_circleIntegral`:
  `circleIntegral_holo_eq_zero'`).

  FINDINGS. All true as stated, not vacuous. `CcontC F` is redundant (an entire function is
  continuous; `Prim_deriv'`). `seg_int_opp`/`seg_int_sub` need only continuity along the
  segment. Rocq: classical Reals axioms; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursat
import TDLean.Spectral.CPathFTC
import Mathlib.Analysis.Complex.HasPrimitives

namespace TDLean.Spectral.CPrimitive

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CGoursatML TDLean.Spectral.CGoursatFTC

/-! ## Constant, negated and subtracted segment integrals -/

/-- ORACLE: spectral-theory/CPrimitive.v : CcontC_const. -/
theorem CcontC_const (c : ℂ) : CcontC fun _ => c := CcontC_of_continuous continuous_const

/-- ORACLE: spectral-theory/CPrimitive.v : Cintf_const01. -/
theorem Cintf_const01 (k : ℂ) : Cintf (fun _ => k) 0 1 = k := by
  rw [Cintf_eq ((Ccont_iff _).2 continuous_const)]; simp

/-- ORACLE: spectral-theory/CPrimitive.v : seg_int_const. -/
theorem seg_int_const (c a b : ℂ) : seg_int (fun _ => c) a b = c * (b - a) := by
  rw [seg_int_eq continuous_const]; simp

/-- ORACLE: spectral-theory/CPrimitive.v : seg_int_opp. -/
theorem seg_int_opp (g : ℂ → ℂ) (Hg : CcontC g) (a b : ℂ) :
    seg_int (fun w => -g w) a b = -seg_int g a b := by
  have hg := continuous_seg_of_CcontC Hg a b
  rw [seg_int_eq hg.neg, seg_int_eq hg, ← intervalIntegral.integral_neg]
  simp only [neg_mul]

/-- ORACLE: spectral-theory/CPrimitive.v : seg_int_sub. -/
theorem seg_int_sub (f g : ℂ → ℂ) (Hf : CcontC f) (Hg : CcontC g) (a b : ℂ) :
    seg_int (fun w => f w - g w) a b = seg_int f a b - seg_int g a b := by
  have hf := continuous_seg_of_CcontC Hf a b
  have hg := continuous_seg_of_CcontC Hg a b
  rw [seg_int_eq (hf.sub hg), seg_int_eq hf, seg_int_eq hg]
  simp only [sub_mul]
  exact intervalIntegral.integral_sub ((hf.mul continuous_const).intervalIntegrable _ _)
    ((hg.mul continuous_const).intervalIntegrable _ _)

/-! ## The primitive -/

/-- ORACLE: spectral-theory/CPrimitive.v : Prim. `Prim z = ∫_{[z0, z]} F`. -/
noncomputable def Prim (F : ℂ → ℂ) (z0 z : ℂ) : ℂ := seg_int F z0 z

/-- The repository's radial primitive of an entire function. -/
theorem hasDerivAt_radial {F : ℂ → ℂ} (Hhol : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) :
    HasDerivAt (TDLean.Newman.radialPrimitive F) (F z) z :=
  TDLean.Newman.hasDerivAt_radialPrimitive isOpen_univ (fun _ _ _ _ => mem_univ _)
    ((CGoursat.hhol_iff_differentiable F).1 Hhol).differentiableOn (mem_univ z)

/-- `Prim` is the radial primitive, normalised to vanish at `z0`. -/
theorem Prim_eq_radial (F : ℂ → ℂ) (HF : CcontC F) (Hhol : ∀ z, ∃ d, HasDerivAt F d z)
    (z0 z : ℂ) :
    Prim F z0 z = TDLean.Newman.radialPrimitive F z - TDLean.Newman.radialPrimitive F z0 :=
  seg_FTC_coq _ F HF z0 z (hasDerivAt_radial Hhol)

/-- `Prim F z0 z` is `TDLean.Newman.chordIntegral F z0 z`. -/
theorem Prim_eq_chordIntegral (F : ℂ → ℂ) (HF : CcontC F) (z0 z : ℂ) :
    Prim F z0 z = TDLean.Newman.chordIntegral F z0 z :=
  seg_int_eq_chordIntegral (continuous_seg_of_CcontC HF z0 z)

/-- ORACLE: spectral-theory/CPrimitive.v : Fcont_pt. -/
theorem Fcont_pt (F : ℂ → ℂ) (Hhol : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) (eps : ℝ)
    (heps : 0 < eps) : ∃ del, 0 < del ∧ ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps := by
  obtain ⟨d, hd⟩ := Hhol z
  obtain ⟨del, hdel, h⟩ := Metric.continuousAt_iff.1 hd.continuousAt eps heps
  exact ⟨del, hdel, fun w hw => by
    simpa [dist_eq_norm] using h (by simpa [dist_eq_norm] using hw)⟩

/-- ORACLE: spectral-theory/CPrimitive.v : Prim_diff. -/
theorem Prim_diff (F : ℂ → ℂ) (HF : CcontC F) (Hhol : ∀ z, ∃ d, HasDerivAt F d z)
    (z0 z k : ℂ) : seg_int F z (z + k) = Prim F z0 (z + k) - Prim F z0 z := by
  rw [Prim_eq_radial F HF Hhol, Prim_eq_radial F HF Hhol,
    seg_FTC_coq _ F HF z (z + k) (hasDerivAt_radial Hhol)]
  ring

/-- ORACLE: spectral-theory/CPrimitive.v : Prim_deriv. `Prim` is a primitive of `F`. -/
theorem Prim_deriv (F : ℂ → ℂ) (HF : CcontC F) (Hhol : ∀ z, ∃ d, HasDerivAt F d z)
    (z0 z : ℂ) : HasDerivAt (Prim F z0) (F z) z := by
  have e : Prim F z0 = fun w =>
      TDLean.Newman.radialPrimitive F w - TDLean.Newman.radialPrimitive F z0 :=
    funext (Prim_eq_radial F HF Hhol z0)
  rw [e]
  exact (hasDerivAt_radial Hhol z).sub_const _

/-- `Prim_deriv` without the redundant `CcontC F`. -/
theorem Prim_deriv' {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z0 z : ℂ) :
    HasDerivAt (Prim F z0) (F z) z :=
  Prim_deriv F (CcontC_of_continuous hF.continuous)
    ((CGoursat.hhol_iff_differentiable F).2 hF) z0 z

/-- `Prim` witnesses mathlib's `Complex.IsExactOn F univ`. -/
theorem isExactOn_univ_Prim (F : ℂ → ℂ) (HF : CcontC F) (Hhol : ∀ z, ∃ d, HasDerivAt F d z)
    (z0 : ℂ) : Complex.IsExactOn F univ :=
  ⟨Prim F z0, fun z _ => Prim_deriv F HF Hhol z0 z⟩

/-- ORACLE: spectral-theory/CPrimitive.v : pathint_loop_holo.
The integral of an entire `F` over every closed `C¹` path vanishes. -/
theorem pathint_loop_holo (F : ℂ → ℂ) (HF : CcontC F) (Hhol : ∀ z, ∃ d, HasDerivAt F d z)
    (gam gam' : ℝ → ℂ) (Hf : Ccont fun u => F (gam u) * gam' u) (a b : ℝ) (hab : a ≤ b)
    (hloop : gam a = gam b)
    (HgR : ∀ s, a ≤ s ∧ s ≤ b → HasDerivAt (fun r => (gam r).re) (gam' s).re s)
    (HgI : ∀ s, a ≤ s ∧ s ≤ b → HasDerivAt (fun r => (gam r).im) (gam' s).im s) :
    pathint gam gam' F a b = 0 := by
  rw [pathint_eq Hf]
  exact CPathFTC.pathint_primitive_loop (Prim F 0) F gam gam' ((Ccont_iff _).1 Hf) a b hab
    hloop (fun s _ _ => Prim_deriv F HF Hhol 0 _) (fun s h1 h2 => HgR s ⟨h1, h2⟩)
    fun s h1 h2 => HgI s ⟨h1, h2⟩

/-- The circle case, from `pathint_loop_holo` (through `pathint_arc_eq_circleIntegral`). -/
theorem circleIntegral_holo_eq_zero' {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r : ℝ) :
    (∮ z in C(0, r), F z) = 0 := by
  have hcont : Continuous fun u => F (arc r u) * arc' r u := by
    rw [arc_eq_circleMap, arc'_eq_deriv_circleMap]
    exact (hF.continuous.comp (continuous_circleMap 0 r)).mul (Ccont_arc' r)
  rw [← pathint_arc_eq_circleIntegral r F hcont]
  refine pathint_loop_holo F (CcontC_of_continuous hF.continuous)
    ((CGoursat.hhol_iff_differentiable F).2 hF) _ _ ((Ccont_iff _).2 hcont) 0 (2 * Real.pi)
    (by positivity) ?_ (fun s _ => ((CPathFTC.hasDerivAt_iff_re_im _ _ _).1
      (hasDerivAt_arc r s)).1) fun s _ => ((CPathFTC.hasDerivAt_iff_re_im _ _ _).1
      (hasDerivAt_arc r s)).2
  rw [arc_eq_circleMap]
  exact (periodic_circleMap 0 r).eq.symm

/-- mathlib's Cauchy theorem for a circle, for an entire `F`. -/
theorem circleIntegral_holo_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) : (∮ z in C(c, R), F z) = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
    hF.continuous.continuousOn fun z _ => hF z

end TDLean.Spectral.CPrimitive
