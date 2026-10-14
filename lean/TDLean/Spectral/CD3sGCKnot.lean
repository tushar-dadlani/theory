/-
  TDLean.Spectral.CD3sGCKnot

  ORACLE: spectral-theory/CD3sGCKnot.v

  What the Rocq file proves. One order up from `CBaseDeriv2`: with `L = ln t`,
  `A = t^{1-s}`, `B = (1-s)⁻¹` and `d3sGC s t = −L³AB + 3L²AB² − 6LAB³ + 6AB⁴`
  (`CZetaDeriv5.d3sGC`), the base derivative is
    `d/dt d3sGC s t = d3k s t = −(ln t)³ t^{-s}`   for `t > 0`, `s ≠ 1`
  componentwise (`base_deriv_d3sGC_Re`, `base_deriv_d3sGC_Im`). Ingredients: the raw
  product-rule derivative `dd3sGC` (a definition) and its collapse `dd_eq3 : dd3sGC s t =
  d3k s t` through the field identity `d3sGC_cancel` (eight terms telescope to `−a³ Q`).

  Transcription. `C` ↦ `ℂ` (`ComplexField.toComplex`), `RtoC` ↦ the cast, `Cpw`, `ln` are
  `CexpFull.Cpw`, `CoqReals.ln`; `derivable_pt_lim f t l` is `HasDerivAt f l t`
  (`CoqReals.derivable_pt_lim_iff`); `Cminus C1 s ≠ C0` is `1 - s ≠ 0`.

  mathlib identifications. The two componentwise results are the real and imaginary parts
  of one complex derivative `d3sGC_hasDerivAt : HasDerivAt (d3sGC s) (d3k s t) t`. Over
  mathlib's `log`, `cpow` it reads `d/dt d3sGC s t = −(log t)³ · t^{−s}`
  (`d3sGC_hasDerivAt_cpow`), and `d3k s = CBaseDeriv3.d3kb (−s)` (`d3k_eq_d3kb`), so this
  knot is the antiderivative of the wave-4 kernel. Together with
  `CZetaDeriv5.d2sGC_sderiv` (`∂ₛ d2sGC = d3sGC`) the name "third `s`-derivative of `GC`"
  is a theorem.

  Findings. All true as stated, not vacuous. `d3sGC_cancel` is a field identity needing only
  `1 − s ≠ 0`. Axioms: Rocq uses the classical reals; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaDeriv5
import TDLean.Spectral.CBaseDeriv3

namespace TDLean.Spectral.CD3sGCKnot

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CPowBase TDLean.Spectral.CBaseDeriv TDLean.Spectral.CBaseDeriv2
  TDLean.Spectral.CBaseDeriv3 TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.CZetaDeriv5

/-- Transcription of `dd3sGC`, the raw base derivative of `d3sGC` (right-associated). -/
noncomputable def dd3sGC (s : ℂ) (t : ℝ) : ℂ :=
  (((-(3 * (ln t * ln t))) * t⁻¹ : ℝ) : ℂ) * (Cpw t (1 - s) * (1 - s)⁻¹)
  + (((-(ln t * ln t * ln t) : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * (1 - s)⁻¹)
  + ((((6 * ln t) * t⁻¹ : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹))
  + (((3 * (ln t * ln t) : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * ((1 - s)⁻¹ * (1 - s)⁻¹))
  + ((((-6) * t⁻¹ : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)))
  + (((-6 * ln t : ℝ) : ℂ) *
      ((1 - s) * Cpw t (1 - s - 1) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)))
  + (((0 : ℝ) : ℂ) *
      (Cpw t (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹))))
  + ((6 : ℝ) : ℂ) *
      ((1 - s) * Cpw t (1 - s - 1) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹))))))))))

/-- ORACLE: spectral-theory/CD3sGCKnot.v : d3sGC_cancel.
The algebraic telescoping: eight terms collapse to `−a³ Q`. -/
theorem d3sGC_cancel (Q onems : ℂ) (a : ℝ) (h : onems ≠ 0) :
    ((-(3 * (a * a)) : ℝ) : ℂ) * (Q * onems⁻¹)
    + (((-(a * a * a)) : ℝ) : ℂ) * (onems * Q * onems⁻¹)
    + (((6 * a : ℝ) : ℂ) * (Q * (onems⁻¹ * onems⁻¹))
    + (((3 * (a * a) : ℝ) : ℂ) * (onems * Q * (onems⁻¹ * onems⁻¹))
    + (((-6 : ℝ) : ℂ) * (Q * (onems⁻¹ * (onems⁻¹ * onems⁻¹)))
    + (((-6 * a : ℝ) : ℂ) * (onems * Q * (onems⁻¹ * (onems⁻¹ * onems⁻¹)))
    + (((0 : ℝ) : ℂ) * (Q * (onems⁻¹ * (onems⁻¹ * (onems⁻¹ * onems⁻¹))))
    + ((6 : ℝ) : ℂ) * (onems * Q * (onems⁻¹ * (onems⁻¹ * (onems⁻¹ * onems⁻¹)))))))))
      = ((-(a * a * a) : ℝ) : ℂ) * Q := by
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/CD3sGCKnot.v : dd_eq3. -/
theorem dd_eq3 (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) : dd3sGC s t = d3k s t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hP1 : Cpw t (1 - s - 1) = Cpw t (-s) := by congr 1; ring
  rw [dd3sGC, d3k, dsk, hP1, Cpw_onems s t ht]
  push_cast
  field_simp
  ring

/-- The complex derivative behind the two Rocq knot lemmas, before collapsing. -/
theorem d3sGC_hasDerivAt_raw (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (d3sGC s) (dd3sGC s t) t := by
  have hl : HasDerivAt (fun u => ln u) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (ln_eventually ht)
  have h1 := base_deriv_term (fun u => -(ln u * ln u * ln u)) (-(3 * (ln t * ln t) * t⁻¹))
    ((1 - s)⁻¹) s t ht (dln_cube t ht).neg
  have h2 := base_deriv_term (fun u => 3 * (ln u * ln u)) (3 * (2 * ln t * t⁻¹))
    ((1 - s)⁻¹ * (1 - s)⁻¹) s t ht ((dln_sq t ht).const_mul 3)
  have h3 := base_deriv_term (fun u => -6 * ln u) (-6 * t⁻¹)
    ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)) s t ht (hl.const_mul (-6))
  have h4 := base_deriv_term (fun _ => 6) 0
    ((1 - s)⁻¹ * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹))) s t ht (hasDerivAt_const t 6)
  have h := ((h1.add h2).add h3).add h4
  have hfun : d3sGC s = ((fun u => ((-(ln u * ln u * ln u) : ℝ) : ℂ) *
      (Cpw u (1 - s) * (1 - s)⁻¹)) + fun u => ((3 * (ln u * ln u) : ℝ) : ℂ) *
      (Cpw u (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹))) + (fun u => ((-6 * ln u : ℝ) : ℂ) *
      (Cpw u (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)))) + fun u => ((6 : ℝ) : ℂ) *
      (Cpw u (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)))) := by
    funext u; simp [d3sGC]
  rw [hfun]
  convert h using 1
  simp only [dd3sGC]; push_cast; ring

/-- The knot as one complex derivative: `d/dt d3sGC s t = d3k s t`. -/
theorem d3sGC_hasDerivAt (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (d3sGC s) (d3k s t) t := by
  rw [← dd_eq3 s t ht hs]; exact d3sGC_hasDerivAt_raw s t ht

/-- ORACLE: spectral-theory/CD3sGCKnot.v : base_deriv_d3sGC_Re. -/
theorem base_deriv_d3sGC_Re (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun u => (d3sGC s u).re) (d3k s t).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (d3sGC_hasDerivAt s t ht hs)
  simpa using this

/-- ORACLE: spectral-theory/CD3sGCKnot.v : base_deriv_d3sGC_Im. -/
theorem base_deriv_d3sGC_Im (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun u => (d3sGC s u).im) (d3k s t).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (d3sGC_hasDerivAt s t ht hs)
  simpa using this

/-! ## mathlib form -/

/-- `d3k s` is the wave-4 kernel `d3kb (−s) = −(ln t)³ · t^{−s}`. -/
theorem d3k_eq_d3kb (s : ℂ) (t : ℝ) : d3k s t = d3kb (-s) t := by
  simp only [d3k, dsk, d3kb]; push_cast; ring

/-- The knot over mathlib's `log`, `cpow`: `d/dt d3sGC s t = −(log t)³ · t^{−s}`
(`t > 0`, `s ≠ 1`). -/
theorem d3sGC_hasDerivAt_cpow (s : ℂ) {t : ℝ} (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (d3sGC s) (-(Real.log t : ℂ) ^ 3 * (t : ℂ) ^ (-s)) t := by
  rw [← d3kb_eq_cpow (-s) ht, ← d3k_eq_d3kb]; exact d3sGC_hasDerivAt s t ht hs

end TDLean.Spectral.CD3sGCKnot
