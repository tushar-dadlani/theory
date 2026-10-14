/-
  TDLean.Spectral.CTruncWind

  ORACLE: spectral-theory/CTruncWind.v

  WHAT IS PROVED. All sixteen Rocq results. The truncated contour `C` = the arc of `|z| = R`
  over `[-α, α]` then the chord from `R e^{iα}` back to `R e^{-iα}`, for `α ∈ (π/2, π)`:
  * arc part: the integrand `(arc R u)⁻¹ arc' R u` is `i`, so it contributes `2αi`
    (`arc_winding`);
  * chord part from `(a, y)` to `(a, -y)`, `a ≠ 0`: with `N(s) = a² + y²(1-2s)²`
    (`Nfun`, `Nfun_pos`, `Nfun_deriv`), the real part of the integrand has antiderivative
    `½ ln N` (`GRe_deriv`) and the imaginary part `-arctan(y(1-2s)/(-a))` (`Ginn_deriv`,
    `one_plus_inner`, `GIm_deriv`); with `seg_chord`, `seg'_chord`, `Cnorm2_chord`,
    `chord_Re`, `chord_Im` this gives `∫ = -2i arctan(y/a)` (`chord_winding`);
  * `cos α < 0` and `arctan(tan α) = α - π` on `(π/2, π)` (`cos_neg_on_quad2`,
    `atan_ratio`), so the total is `2αi - 2i(α - π) = 2πi` (`trunc_winding`).

  MATHLIB IDENTIFICATIONS. `atan = Real.arctan`, `derivable_pt_lim ↔ HasDerivAt`,
  `Cnorm2 = Complex.normSq`; `pathint (arc R) (arc' R) f (-α) α = Newman.arcIntegral f R α`
  and the chord integral is `Newman.chordIntegral` (`CPathIntegral`, `CSegInt` bridges), so
  the Rocq left-hand side of `trunc_winding` is `Newman.truncContour (·⁻¹) R α`
  (`trunc_winding_eq_truncContour`). This file is the ORACLE of the existing brick
  `TDLean.Newman.Winding.trunc_winding` (proved there with the primitive `log (-z)` on
  `Re z < 0` instead of `arctan`); `trunc_winding_newman` re-derives the Rocq statement from
  it, an independent cross-check. The chord value is also `log(-bot) - log(-top)`.
  `Coq ln` in `GRe` agrees with `Real.log` everywhere it is used (`N ≥ 0`, and `ln 0 = 0 =
  Real.log 0`), so `GRe` is stated with `Real.log`.

  FINDINGS. All true as stated. The `Ccont` witnesses in `arc_winding`, `chord_winding`,
  `trunc_winding` are not needed (the integrands are continuous; for the arc it is the
  constant `i`) and are dropped. `Ginn_deriv` holds without `a ≠ 0` over mathlib (`x / 0 =
  0`). `trunc_winding` holds for `α ∈ (π/2, π]` (Newman's form allows `α = π`).
  Axioms: the standard three.
-/
import TDLean.Spectral.CWinding
import TDLean.Spectral.CSegInt
import TDLean.Newman.Winding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace TDLean.Spectral.CTruncWind

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CWinding

/-! ## The arc -/

/-- ORACLE: spectral-theory/CTruncWind.v : arc_winding.
    `∫_{-α}^{α} (arc R u)⁻¹ arc' R u du = 2αi` for `0 < R`. -/
theorem arc_winding (R alpha : ℝ) (HR : 0 < R) :
    pathint (arc R) (arc' R) (fun z => z⁻¹) (-alpha) alpha = ⟨0, 2 * alpha⟩ := by
  have hc : (fun u => (arc R u)⁻¹ * arc' R u) = fun _ => I :=
    funext fun u => arc_over_id R u HR
  rw [pathint, hc, Cintf_const_ab_Cintf]
  apply Complex.ext <;> simp; ring

/-! ## The chord -/

/-- ORACLE: spectral-theory/CTruncWind.v : Nfun. `N(s) = a² + y²(1-2s)²`. -/
def Nfun (a y s : ℝ) : ℝ := a * a + y * y * (1 - 2 * s) * (1 - 2 * s)

/-- ORACLE: spectral-theory/CTruncWind.v : Nfun_pos. -/
theorem Nfun_pos (a y s : ℝ) (Ha : a ≠ 0) : 0 < Nfun a y s := by
  unfold Nfun
  have := mul_self_pos.2 Ha
  nlinarith [mul_self_nonneg y, mul_self_nonneg (1 - 2 * s),
    mul_nonneg (mul_self_nonneg y) (mul_self_nonneg (1 - 2 * s))]

/-- ORACLE: spectral-theory/CTruncWind.v : Nfun_deriv. -/
theorem Nfun_deriv (a y s : ℝ) : HasDerivAt (Nfun a y) (-4 * (y * y) * (1 - 2 * s)) s := by
  have h : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_sub 1
  have := ((h.const_mul (y * y)).mul h).const_add (a * a)
  unfold Nfun
  convert this using 1
  ring

/-- ORACLE: spectral-theory/CTruncWind.v : GRe. `½ ln N` (Coq `ln` = `Real.log` here). -/
noncomputable def GRe (a y s : ℝ) : ℝ := 2⁻¹ * Real.log (Nfun a y s)

/-- ORACLE: spectral-theory/CTruncWind.v : GRe_deriv. -/
theorem GRe_deriv (a y s : ℝ) (Ha : a ≠ 0) :
    HasDerivAt (GRe a y) (-2 * (y * y) * (1 - 2 * s) / Nfun a y s) s := by
  have hN := (Nfun_pos a y s Ha).ne'
  have := ((Nfun_deriv a y s).log hN).const_mul 2⁻¹
  convert this using 1
  field_simp
  ring

/-- ORACLE: spectral-theory/CTruncWind.v : Ginn. -/
noncomputable def Ginn (a y s : ℝ) : ℝ := y * (1 - 2 * s) / (-a)

/-- ORACLE: spectral-theory/CTruncWind.v : Ginn_deriv. (The hypothesis `a ≠ 0` is not
    needed over mathlib.) -/
theorem Ginn_deriv (a y s : ℝ) (_Ha : a ≠ 0) :
    HasDerivAt (Ginn a y) (y * (-2) / (-a)) s := by
  have h : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_sub 1
  have := (h.const_mul y).div_const (-a)
  exact this

/-- ORACLE: spectral-theory/CTruncWind.v : one_plus_inner. -/
theorem one_plus_inner (a y s : ℝ) (Ha : a ≠ 0) :
    1 + Ginn a y s ^ 2 = Nfun a y s / (a * a) := by
  unfold Ginn Nfun
  field_simp

/-- ORACLE: spectral-theory/CTruncWind.v : GIm. `-arctan (Ginn a y s)`. -/
noncomputable def GIm (a y s : ℝ) : ℝ := -Real.arctan (Ginn a y s)

/-- ORACLE: spectral-theory/CTruncWind.v : GIm_deriv. -/
theorem GIm_deriv (a y s : ℝ) (Ha : a ≠ 0) :
    HasDerivAt (GIm a y) (-2 * a * y / Nfun a y s) s := by
  have h := ((Ginn_deriv a y s Ha).arctan).neg
  convert h using 1
  have hN := (Nfun_pos a y s Ha).ne'
  have e : 1 + Ginn a y s ^ 2 = Nfun a y s / (a * a) := one_plus_inner a y s Ha
  rw [e]
  field_simp

/-- ORACLE: spectral-theory/CTruncWind.v : seg_chord. -/
theorem seg_chord (a y s : ℝ) : seg ⟨a, y⟩ ⟨a, -y⟩ s = ⟨a, y * (1 - 2 * s)⟩ := by
  apply Complex.ext <;> simp [seg]; ring

/-- ORACLE: spectral-theory/CTruncWind.v : seg'_chord. -/
theorem seg'_chord (a y s : ℝ) : seg' ⟨a, y⟩ ⟨a, -y⟩ s = ⟨0, -2 * y⟩ := by
  apply Complex.ext <;> simp [seg']; ring

/-- ORACLE: spectral-theory/CTruncWind.v : Cnorm2_chord. -/
theorem Cnorm2_chord (a y s : ℝ) : normSq ⟨a, y * (1 - 2 * s)⟩ = Nfun a y s := by
  simp [normSq_mk, Nfun]; ring

theorem chord_integrand (a y s : ℝ) (Ha : a ≠ 0) :
    (seg ⟨a, y⟩ ⟨a, -y⟩ s)⁻¹ * seg' ⟨a, y⟩ ⟨a, -y⟩ s
      = ⟨-2 * (y * y) * (1 - 2 * s) / Nfun a y s, -2 * a * y / Nfun a y s⟩ := by
  rw [seg_chord, seg'_chord]
  have hN := (Nfun_pos a y s Ha).ne'
  have hz : (⟨a, y * (1 - 2 * s)⟩ : ℂ) ≠ 0 := fun h => Ha (by simpa using congrArg re h)
  rw [inv_def, Cnorm2_chord]
  apply Complex.ext <;> simp <;> field_simp

/-- ORACLE: spectral-theory/CTruncWind.v : chord_Re. -/
theorem chord_Re (a y s : ℝ) (Ha : a ≠ 0) :
    ((seg ⟨a, y⟩ ⟨a, -y⟩ s)⁻¹ * seg' ⟨a, y⟩ ⟨a, -y⟩ s).re
      = -2 * (y * y) * (1 - 2 * s) / Nfun a y s := by
  rw [chord_integrand a y s Ha]

/-- ORACLE: spectral-theory/CTruncWind.v : chord_Im. -/
theorem chord_Im (a y s : ℝ) (Ha : a ≠ 0) :
    ((seg ⟨a, y⟩ ⟨a, -y⟩ s)⁻¹ * seg' ⟨a, y⟩ ⟨a, -y⟩ s).im = -2 * a * y / Nfun a y s := by
  rw [chord_integrand a y s Ha]

/-- The chord integrand is continuous (`seg` stays on `Re z = a ≠ 0`). -/
theorem chord_cont (a y : ℝ) (Ha : a ≠ 0) :
    Continuous fun u => (seg ⟨a, y⟩ ⟨a, -y⟩ u)⁻¹ * seg' ⟨a, y⟩ ⟨a, -y⟩ u := by
  refine ((Ccont_seg _ _).inv₀ fun u h => Ha ?_).mul (Ccont_seg' _ _)
  have := congrArg re h
  rw [seg_chord] at this
  simpa using this

/-- ORACLE: spectral-theory/CTruncWind.v : chord_winding.
    `∫₀¹ dz/z` along the chord `(a, y) → (a, -y)` is `-2i arctan(y/a)`, for `a ≠ 0`. -/
theorem chord_winding (a y : ℝ) (Ha : a ≠ 0) :
    pathint (seg ⟨a, y⟩ ⟨a, -y⟩) (seg' ⟨a, y⟩ ⟨a, -y⟩) (fun z => z⁻¹) 0 1
      = ⟨0, -2 * Real.arctan (y / a)⟩ := by
  rw [pathint_eq ((Ccont_iff _).2 (chord_cont a y Ha))]
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (GRe a y s : ℂ) + (GIm a y s : ℂ) * I)
      ((seg ⟨a, y⟩ ⟨a, -y⟩ s)⁻¹ * seg' ⟨a, y⟩ ⟨a, -y⟩ s) s := by
    intro s _
    rw [chord_integrand a y s Ha]
    have := (GRe_deriv a y s Ha).ofReal_comp.add ((GIm_deriv a y s Ha).ofReal_comp.mul_const I)
    convert this using 1
    apply Complex.ext <;> simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((chord_cont a y Ha).intervalIntegrable 0 1)]
  have hN : Nfun a y 1 = Nfun a y 0 := by unfold Nfun; ring
  have h1 : Ginn a y 1 = y / a := by unfold Ginn; field_simp; ring
  have h0 : Ginn a y 0 = -(y / a) := by unfold Ginn; field_simp; ring
  apply Complex.ext
  · simp [GRe, hN]
  · simp [GIm, h1, h0, Real.arctan_neg]; ring

/-! ## The angle -/

/-- ORACLE: spectral-theory/CTruncWind.v : cos_neg_on_quad2. -/
theorem cos_neg_on_quad2 (alpha : ℝ) (h : Real.pi / 2 < alpha ∧ alpha < Real.pi) :
    Real.cos alpha < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt h.1 (by linarith [h.2, Real.pi_pos])

/-- ORACLE: spectral-theory/CTruncWind.v : atan_ratio.
    `arctan (R sin α / (R cos α)) = α - π` for `R > 0`, `α ∈ (π/2, π)`. -/
theorem atan_ratio (R alpha : ℝ) (HR : 0 < R) (Ha : Real.pi / 2 < alpha ∧ alpha < Real.pi) :
    Real.arctan (R * Real.sin alpha / (R * Real.cos alpha)) = alpha - Real.pi := by
  have hc := cos_neg_on_quad2 alpha Ha
  have e : R * Real.sin alpha / (R * Real.cos alpha) = Real.tan (alpha - Real.pi) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi, Real.cos_sub_pi]
    field_simp
  rw [e, Real.arctan_tan] <;> linarith [Ha.1, Ha.2]

/-! ## The truncated winding number -/

/-- ORACLE: spectral-theory/CTruncWind.v : trunc_winding.
    `∮_C dz/z = 2πi` over arc `[-α, α]` of `|z| = R` plus the chord back, `α ∈ (π/2, π)`. -/
theorem trunc_winding (R alpha : ℝ) (HR : 0 < R)
    (Ha : Real.pi / 2 < alpha ∧ alpha < Real.pi) :
    pathint (arc R) (arc' R) (fun z => z⁻¹) (-alpha) alpha
      + pathint (seg ⟨R * Real.cos alpha, R * Real.sin alpha⟩
                    ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩)
          (seg' ⟨R * Real.cos alpha, R * Real.sin alpha⟩
                ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩) (fun z => z⁻¹) 0 1
      = ⟨0, 2 * Real.pi⟩ := by
  have hc := cos_neg_on_quad2 alpha Ha
  have hane : R * Real.cos alpha ≠ 0 := mul_ne_zero HR.ne' hc.ne
  rw [arc_winding R alpha HR, chord_winding _ _ hane, atan_ratio R alpha HR Ha]
  apply Complex.ext <;> simp; ring

/-! ## The bridge to `TDLean.Newman.Winding` -/

theorem arcTop_eq (R α : ℝ) :
    TDLean.Newman.arcTop R α = ⟨R * Real.cos α, R * Real.sin α⟩ := by
  rw [TDLean.Newman.arcTop, ← arc_eq_circleMap]; rfl

theorem arcBot_eq (R α : ℝ) :
    TDLean.Newman.arcBot R α = ⟨R * Real.cos α, -(R * Real.sin α)⟩ := by
  rw [TDLean.Newman.arcBot, ← arc_eq_circleMap]
  apply Complex.ext <;> simp [arc]

/-- The Rocq contour integral is `TDLean.Newman.truncContour (·⁻¹) R α`. -/
theorem trunc_winding_eq_truncContour (R alpha : ℝ) (HR : 0 < R)
    (Ha : Real.pi / 2 < alpha ∧ alpha < Real.pi) :
    pathint (arc R) (arc' R) (fun z => z⁻¹) (-alpha) alpha
      + pathint (seg ⟨R * Real.cos alpha, R * Real.sin alpha⟩
                    ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩)
          (seg' ⟨R * Real.cos alpha, R * Real.sin alpha⟩
                ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩) (fun z => z⁻¹) 0 1
      = TDLean.Newman.truncContour (fun z => z⁻¹) R alpha := by
  have hc := cos_neg_on_quad2 alpha Ha
  have hane : R * Real.cos alpha ≠ 0 := mul_ne_zero HR.ne' hc.ne
  have harc : Continuous fun u => (arc R u)⁻¹ * arc' R u := arc_int_cont R HR
  have hseg : Continuous fun u => (seg ⟨R * Real.cos alpha, R * Real.sin alpha⟩
      ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩ u)⁻¹ := by
    have h := chord_cont (R * Real.cos alpha) (R * Real.sin alpha) hane
    have e : (fun u => (seg ⟨R * Real.cos alpha, R * Real.sin alpha⟩
        ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩ u)⁻¹)
        = fun u => ((seg ⟨R * Real.cos alpha, R * Real.sin alpha⟩
        ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩ u)⁻¹
          * seg' ⟨R * Real.cos alpha, R * Real.sin alpha⟩
              ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩ u)
          * (seg' ⟨R * Real.cos alpha, R * Real.sin alpha⟩
              ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩ u)⁻¹ := by
      funext u
      have hne : seg' ⟨R * Real.cos alpha, R * Real.sin alpha⟩
          ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩ u ≠ 0 := by
        rw [seg'_chord]
        intro h0
        have him : -2 * (R * Real.sin alpha) = 0 := congrArg im h0
        have hs : 0 < Real.sin alpha := Real.sin_pos_of_pos_of_lt_pi
          (by linarith [Ha.1, Real.pi_pos]) Ha.2
        nlinarith [mul_pos HR hs]
      field_simp
    rw [e]; exact h.mul (by unfold seg'; exact continuous_const)
  rw [pathint_arc_eq_arcIntegral R alpha _ harc, TDLean.Newman.truncContour, arcTop_eq,
    arcBot_eq, ← CSegInt.seg_int_eq_chordIntegral hseg]
  rfl

/-- Cross-check: the Rocq statement re-derived from the existing brick
    `TDLean.Newman.trunc_winding` (primitive `log (-z)`, no `arctan`). -/
theorem trunc_winding_newman (R alpha : ℝ) (HR : 0 < R)
    (Ha : Real.pi / 2 < alpha ∧ alpha < Real.pi) :
    pathint (arc R) (arc' R) (fun z => z⁻¹) (-alpha) alpha
      + pathint (seg ⟨R * Real.cos alpha, R * Real.sin alpha⟩
                    ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩)
          (seg' ⟨R * Real.cos alpha, R * Real.sin alpha⟩
                ⟨R * Real.cos alpha, -(R * Real.sin alpha)⟩) (fun z => z⁻¹) 0 1
      = ⟨0, 2 * Real.pi⟩ := by
  rw [trunc_winding_eq_truncContour R alpha HR Ha,
    TDLean.Newman.trunc_winding HR Ha.1 Ha.2.le]
  apply Complex.ext <;> simp

end TDLean.Spectral.CTruncWind
