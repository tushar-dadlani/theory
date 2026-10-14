/-
  TDLean.Spectral.CTruncCauchy

  ORACLE: spectral-theory/CTruncCauchy.v

  What the Rocq file proves. Cauchy's integral formula on Zagier's truncated contour (the arc
  `|z| = R`, `arg z ∈ [−α, α]`, then the chord back, `π/2 < α < π`):
    `∫_arc F(z)/z dz + ∫_chord F(z)/z dz = F(0) · 2πi`        (`trunc_cauchy`),
  CONDITIONALLY on the removable quotient `φ` (equal to `(F z − F 0)/z` on the contour) being
  `CcontC`, holomorphic off `0` on an open convex `U` containing the contour, bounded near `0`
  and continuous on `U`. The `φ` part telescopes to `0` through the exceptional-point
  primitive `CGoursatExcept.PrimE` and `CPathFTC.pathint_FTC`; the `F(0)/z` part is
  `CTruncWind.trunc_winding`. Supporting lemmas: the arc and chord are `C¹` componentwise
  (`arc_Re_deriv`, `arc_Im_deriv`, `chord_Re_deriv`, `chord_Im_deriv`), the endpoints
  (`arc_neg`, `seg_at0`, `seg_at1`), and continuity of the chord (`Ccont_seg_id`,
  `Ccont_seg'_id`).

  mathlib / repository identifications. The repository already has the theorem
  UNCONDITIONALLY as `TDLean.Newman.trunc_cauchy` (it cites this file as ORACLE): for `F`
  holomorphic on an open star-shaped `U ∋ 0` containing the contour,
  `truncContour (F z / z) R α = 2πi F(0)`, with `φ` realised as mathlib's `dslope F 0`
  (`differentiableOn_dslope`). Here it is re-exported as `trunc_cauchy_unconditional`. The
  contour pieces are `TDLean.Newman.arcIntegral` / `chordIntegral`
  (`CPathIntegral.pathint_arc_eq_arcIntegral`, `CSegInt.seg_int_eq_chordIntegral`); the
  derivative facts are `HasDerivAt` of `circleMap` and of the affine chord.

  Findings. All true as stated. The Rocq continuity witnesses `HfaF`, `HfcF` and the section
  hypothesis `HcC` (continuity of the `1/z` chord integrand) are not needed: Lean's `pathint`
  carries no witness, `HcC` is a theorem (`CTruncWind.chord_cont`), and the `F`-integrands are
  continuous because of `Hpath_arc`, `Hpath_chord`. `Hphi_cont` (ε–δ continuity at points of
  `U`) is stated as `ContinuousAt`. The global-continuity interface on `φ` is an artifact of
  the Rocq integral (see `TDLean.Newman.TruncCauchy`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursatExcept
import TDLean.Spectral.CTruncWind
import TDLean.Spectral.CWindingOffCenter
import TDLean.Newman.TruncCauchy

namespace TDLean.Spectral.CTruncCauchy

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CPrimConv TDLean.Spectral.CGoursatExcept
  TDLean.Spectral.CWinding TDLean.Spectral.CTruncWind TDLean.Spectral.CPathFTC

/-! ## Path-derivative facts for the arc and the chord -/

/-- ORACLE: spectral-theory/CTruncCauchy.v : arc_Re_deriv. -/
theorem arc_Re_deriv (Rr s : ℝ) : HasDerivAt (fun r => (arc Rr r).re) (arc' Rr s).re s :=
  CWindingOffCenter.arc_Re_deriv Rr s

/-- ORACLE: spectral-theory/CTruncCauchy.v : arc_Im_deriv. -/
theorem arc_Im_deriv (Rr s : ℝ) : HasDerivAt (fun r => (arc Rr r).im) (arc' Rr s).im s :=
  CWindingOffCenter.arc_Im_deriv Rr s

/-- ORACLE: spectral-theory/CTruncCauchy.v : chord_Re_deriv. -/
theorem chord_Re_deriv (P Q : ℂ) (s : ℝ) :
    HasDerivAt (fun r => (seg P Q r).re) (seg' P Q s).re s :=
  ((hasDerivAt_iff_re_im _ _ _).1 (hasDerivAt_seg P Q s)).1

/-- ORACLE: spectral-theory/CTruncCauchy.v : chord_Im_deriv. -/
theorem chord_Im_deriv (P Q : ℂ) (s : ℝ) :
    HasDerivAt (fun r => (seg P Q r).im) (seg' P Q s).im s :=
  ((hasDerivAt_iff_re_im _ _ _).1 (hasDerivAt_seg P Q s)).2

/-! ## Contour endpoints -/

/-- ORACLE: spectral-theory/CTruncCauchy.v : arc_neg. -/
theorem arc_neg (Rr alpha : ℝ) :
    arc Rr (-alpha) = ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ := by
  simp [arc]

/-- ORACLE: spectral-theory/CTruncCauchy.v : seg_at0. -/
theorem seg_at0 (P Q : ℂ) : seg P Q 0 = P := seg_0 P Q

/-- ORACLE: spectral-theory/CTruncCauchy.v : seg_at1. -/
theorem seg_at1 (P Q : ℂ) : seg P Q 1 = Q := seg_1 P Q

/-- ORACLE: spectral-theory/CTruncCauchy.v : Ccont_seg_id. -/
theorem Ccont_seg_id (P Q : ℂ) : Ccont (seg P Q) := (Ccont_iff _).2 (Ccont_seg P Q)

/-- ORACLE: spectral-theory/CTruncCauchy.v : Ccont_seg'_id. -/
theorem Ccont_seg'_id (P Q : ℂ) : Ccont (seg' P Q) := (Ccont_iff _).2 (Ccont_seg' P Q)

/-! ## Splitting `F/z = φ + F(0)/z` under the path integral -/

/-- If `f(γ u) γ'(u) = φ(γ u) γ'(u) + c (γ u)⁻¹ γ'(u)` pointwise (both pieces continuous),
the path integral splits accordingly. -/
theorem pathint_split_pole {gam gam' : ℝ → ℂ} {f phi : ℂ → ℂ} (c : ℂ) (a b : ℝ)
    (hsplit : ∀ u, f (gam u) * gam' u = phi (gam u) * gam' u + c * ((gam u)⁻¹ * gam' u))
    (hP : Continuous fun u => phi (gam u) * gam' u)
    (hW : Continuous fun u => (gam u)⁻¹ * gam' u) :
    pathint gam gam' f a b =
      pathint gam gam' phi a b + c * pathint gam gam' (fun z => z⁻¹) a b := by
  have hcW : Continuous fun u => c * ((gam u)⁻¹ * gam' u) := continuous_const.mul hW
  have hf : Continuous fun u => f (gam u) * gam' u := by
    rw [funext hsplit]; exact hP.add hcW
  rw [pathint_eq ((Ccont_iff _).2 hf), pathint_eq ((Ccont_iff _).2 hP),
    pathint_eq (f := fun z => z⁻¹) ((Ccont_iff _).2 hW), funext hsplit,
    intervalIntegral.integral_add (hP.intervalIntegrable _ _) (hcW.intervalIntegrable _ _)]
  have := intervalIntegral.integral_const_mul (a := a) (b := b) (μ := MeasureTheory.volume) c
    (fun u => (gam u)⁻¹ * gam' u)
  erw [this]
  rfl

/-! ## The truncated Cauchy formula (the Rocq interface) -/

/-- ORACLE: spectral-theory/CTruncCauchy.v : trunc_cauchy.
`∫_arc F/z + ∫_chord F/z = F(0)·2πi`, given the removable quotient `φ` with the
exceptional-point interface on an open convex `U ⊇` contour `∪ {0}`. -/
theorem trunc_cauchy {Rr alpha : ℝ} {U : ℂ → Prop} {z0 : ℂ} {F phi : ℂ → ℂ} (HR : 0 < Rr)
    (Halpha : Real.pi / 2 < alpha ∧ alpha < Real.pi) (HUconv : Convex U) (HUopen : Open U)
    (HU0 : U 0) (HarcU : ∀ s, -alpha ≤ s ∧ s ≤ alpha → U (arc Rr s))
    (HchordU : ∀ s, 0 ≤ s ∧ s ≤ 1 → U (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
      ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s))
    (HUz0 : U z0) (Hphic : CcontC phi)
    (Hpath_arc : ∀ s, phi (arc Rr s) = (F (arc Rr s) - F 0) * (arc Rr s)⁻¹)
    (Hpath_chord : ∀ s, phi (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
        ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s) =
      (F (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
        ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s) - F 0) *
      (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
        ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s)⁻¹)
    (Hphi_hol : ∀ z, U z → z ≠ 0 → ∃ d, HasDerivAt phi d z)
    (Hphi_bd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - 0‖ < eta → ‖phi w‖ ≤ M)
    (Hphi_cont : ∀ z, U z → ContinuousAt phi z) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * z⁻¹) (-alpha) alpha
      + pathint (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                    ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩)
          (seg' ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩) (fun z => F z * z⁻¹) 0 1
      = F 0 * ⟨0, 2 * Real.pi⟩ := by
  set P : ℂ := ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩ with hPdef
  set Q : ℂ := ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ with hQdef
  have hcos := cos_neg_on_quad2 alpha Halpha
  have hane : Rr * Real.cos alpha ≠ 0 := mul_ne_zero HR.ne' hcos.ne
  -- the exceptional-point primitive of `φ`
  have HH : ∀ z, U z → HasDerivAt (PrimE phi z0) (phi z) z := fun z hz =>
    PrimE_deriv HUconv HUopen Hphic HU0 Hphi_hol Hphi_bd Hphi_cont HUz0 z hz
  have hPa : Continuous fun u => phi (arc Rr u) * arc' Rr u :=
    ((Ccont_iff _).1 (Hphic _ ((Ccont_iff _).2 (CWindingOffCenter.continuous_arc Rr)))).mul
      (CWindingOffCenter.continuous_arc' Rr)
  have hPc : Continuous fun u => phi (seg P Q u) * seg' P Q u :=
    (continuous_seg_of_CcontC Hphic P Q).mul (Ccont_seg' P Q)
  -- the `φ` loop telescopes
  have Iarc : pathint (arc Rr) (arc' Rr) phi (-alpha) alpha =
      PrimE phi z0 (arc Rr alpha) - PrimE phi z0 (arc Rr (-alpha)) :=
    pathint_FTC_pathint _ phi _ _ hPa (-alpha) alpha (by linarith [Real.pi_pos])
      (fun s h1 h2 => HH _ (HarcU s ⟨h1, h2⟩)) (fun s _ _ => arc_Re_deriv Rr s)
      (fun s _ _ => arc_Im_deriv Rr s)
  have Ichord : pathint (seg P Q) (seg' P Q) phi 0 1 =
      PrimE phi z0 (seg P Q 1) - PrimE phi z0 (seg P Q 0) :=
    pathint_FTC_pathint _ phi _ _ hPc 0 1 zero_le_one
      (fun s h1 h2 => HH _ (HchordU s ⟨h1, h2⟩)) (fun s _ _ => chord_Re_deriv P Q s)
      (fun s _ _ => chord_Im_deriv P Q s)
  have ha1 : arc Rr alpha = P := rfl
  have ha2 : arc Rr (-alpha) = Q := arc_neg Rr alpha
  have Hphisum : pathint (arc Rr) (arc' Rr) phi (-alpha) alpha +
      pathint (seg P Q) (seg' P Q) phi 0 1 = 0 := by
    rw [Iarc, Ichord, seg_at0, seg_at1, ha1, ha2]; ring
  -- split each piece
  have harc_ne : ∀ u, arc Rr u ≠ 0 := fun u h => by
    have := Cmod_arc Rr u HR.le
    rw [← arc_eq_circleMap, h, norm_zero] at this; linarith
  have hseg_ne : ∀ u, seg P Q u ≠ 0 := fun u h => by
    have := congrArg re h
    rw [hPdef, hQdef, seg_chord] at this
    exact hane this
  have hWc : Continuous fun u => (seg P Q u)⁻¹ * seg' P Q u :=
    chord_cont (Rr * Real.cos alpha) (Rr * Real.sin alpha) hane
  have Harc := pathint_split_pole (gam := arc Rr) (gam' := arc' Rr) (f := fun z => F z * z⁻¹)
    (phi := phi) (F 0) (-alpha) alpha (fun u => by
      simp only [Hpath_arc]; field_simp [harc_ne u]; ring) hPa (arc_int_cont Rr HR)
  have Hchord := pathint_split_pole (gam := seg P Q) (gam' := seg' P Q)
    (f := fun z => F z * z⁻¹) (phi := phi) (F 0) 0 1 (fun u => by
      simp only [Hpath_chord]; field_simp [hseg_ne u]; ring) hPc hWc
  have Hwind := trunc_winding Rr alpha HR Halpha
  rw [Harc, Hchord]
  linear_combination Hphisum + F 0 * Hwind

/-- The unconditional form, already in the repository (`TDLean.Newman.trunc_cauchy`): `F`
holomorphic on an open star-shaped `U ∋ 0` containing the contour (which avoids `0`) gives
`∮_C F(z)/z dz = 2πi F(0)`; no hypothesis on any quotient `φ`. -/
theorem trunc_cauchy_unconditional {F : ℂ → ℂ} {U : Set ℂ} {R α : ℝ} (hR : 0 < R)
    (hα : Real.pi / 2 < α) (hα2 : α ≤ Real.pi) (hU : IsOpen U)
    (hstar : TDLean.Newman.StarAboutZero U) (h0 : (0 : ℂ) ∈ U) (hF : DifferentiableOn ℂ F U)
    (hsubset : TDLean.Newman.contourSet R α ⊆ U)
    (hzero : (0 : ℂ) ∉ TDLean.Newman.contourSet R α) :
    TDLean.Newman.truncContour (fun z => F z / z) R α = 2 * Real.pi * I * F 0 :=
  TDLean.Newman.trunc_cauchy hR hα hα2 hU hstar h0 hF hsubset hzero

end TDLean.Spectral.CTruncCauchy
