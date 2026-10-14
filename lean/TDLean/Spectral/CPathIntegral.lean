/-
  TDLean.Spectral.CPathIntegral

  ORACLE: spectral-theory/CPathIntegral.v

  What the Rocq file proves. The parametrised path integral
  `pathint gam gam' f Hf a b := Cintf (fun u ↦ f (gam u) · gam' u) a b`, with concatenation
  (`pathint_split`), reversal (`pathint_swap`) and the ML estimate (`pathint_ML`, factor 2);
  the segment `seg z0 z1 u = z0 + u (z1 - z0)`, `seg' = z1 - z0` (endpoints, continuity);
  and the arc `arc r u = (r cos u, r sin u)`, `arc' r u = (-r sin u, r cos u)` (modulus `r`,
  continuity).

  mathlib identification.
  * `pathint gam gam' f a b = ∫ u in a..b, f (gam u) * gam' u` (`pathint_eq`) -- exact for a
    continuous integrand (`Ccont`). Nothing ties `gam'` to `gam` in the Coq definition: it
    is an arbitrary weight; it is the derivative only for `seg` and `arc`
    (`hasDerivAt_seg`, `hasDerivAt_arc`).
  * `seg z0 z1 = TDLean.Newman.chord z0 z1` (`seg_eq_chord`, `rfl`).
  * `arc r = circleMap 0 r` and `arc' r = deriv (circleMap 0 r)` (`arc_eq_circleMap`,
    `arc'_eq_deriv_circleMap`), hence the full-turn arc integral is mathlib's
    `circleIntegral`: `pathint (arc r) (arc' r) f 0 (2π) = ∮ z in C(0, r), f z`
    (`pathint_arc_eq_circleIntegral`), and over `[-α, α]` it is
    `TDLean.Newman.arcIntegral f r α` (`pathint_arc_eq_arcIntegral`).
  Results are stated with `∫ u in a..b, f (gam u) * gam' u`, `circleMap` and `deriv`.

  Findings. As in `CIntegral2`, the factor 2 in `pathint_ML` is not needed
  (`pathint_ML_sharp`). `Cmod_arc` / `Cmod_arc'` need `0 ≤ r`; for all `r` the modulus is
  `|r|`.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Newman.Contour

namespace TDLean.Spectral.CPathIntegral

open Complex Set MeasureTheory TDLean.Spectral.CIntegral2

/-- ORACLE: spectral-theory/CPathIntegral.v : pathint. -/
noncomputable def pathint (gam gam' : ℝ → ℂ) (f : ℂ → ℂ) (a b : ℝ) : ℂ :=
  Cintf (fun u => f (gam u) * gam' u) a b

/-- Bridge: for a continuous integrand, `pathint` is the interval integral. Exact. -/
theorem pathint_eq {gam gam' : ℝ → ℂ} {f : ℂ → ℂ} (hf : Ccont fun u => f (gam u) * gam' u)
    (a b : ℝ) : pathint gam gam' f a b = ∫ u in a..b, f (gam u) * gam' u :=
  Cintf_eq hf a b

/-- ORACLE: spectral-theory/CPathIntegral.v : pathint_split. -/
theorem pathint_split {gam gam' : ℝ → ℂ} {f : ℂ → ℂ}
    (hf : Continuous fun u => f (gam u) * gam' u) (a b c : ℝ) :
    ∫ u in a..c, f (gam u) * gam' u =
      (∫ u in a..b, f (gam u) * gam' u) + ∫ u in b..c, f (gam u) * gam' u :=
  Cintf_additive hf a b c

/-- ORACLE: spectral-theory/CPathIntegral.v : pathint_swap. -/
theorem pathint_swap (gam gam' : ℝ → ℂ) (f : ℂ → ℂ) (a b : ℝ) :
    ∫ u in b..a, f (gam u) * gam' u = -∫ u in a..b, f (gam u) * gam' u :=
  Cintf_swap _ a b

/-- ORACLE: spectral-theory/CPathIntegral.v : pathint_ML. -/
theorem pathint_ML (gam gam' : ℝ → ℂ) (f : ℂ → ℂ) (a b M : ℝ) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f (gam u) * gam' u‖ ≤ M) :
    ‖∫ u in a..b, f (gam u) * gam' u‖ ≤ 2 * M * (b - a) :=
  Cintf_ML _ a b M hab hbd

/-- The sharp ML estimate. -/
theorem pathint_ML_sharp (gam gam' : ℝ → ℂ) (f : ℂ → ℂ) (a b M : ℝ) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f (gam u) * gam' u‖ ≤ M) :
    ‖∫ u in a..b, f (gam u) * gam' u‖ ≤ M * (b - a) :=
  Cintf_ML_sharp _ a b M hab hbd

/-! ## The segment -/

/-- ORACLE: spectral-theory/CPathIntegral.v : seg. -/
def seg (z0 z1 : ℂ) (u : ℝ) : ℂ := z0 + (u : ℂ) * (z1 - z0)

/-- ORACLE: spectral-theory/CPathIntegral.v : seg'. -/
def seg' (z0 z1 : ℂ) (_u : ℝ) : ℂ := z1 - z0

/-- Bridge: `seg` is the chord of `TDLean.Newman.Contour`. -/
theorem seg_eq_chord (z0 z1 : ℂ) : seg z0 z1 = TDLean.Newman.chord z0 z1 := rfl

/-- `seg'` is the derivative of `seg`. -/
theorem hasDerivAt_seg (z0 z1 : ℂ) (u : ℝ) : HasDerivAt (seg z0 z1) (seg' z0 z1 u) u := by
  have h := (((hasDerivAt_id (u : ℂ)).mul_const (z1 - z0)).const_add z0).comp_ofReal
  rw [one_mul] at h
  exact h

/-- ORACLE: spectral-theory/CPathIntegral.v : seg_0. -/
theorem seg_0 (z0 z1 : ℂ) : seg z0 z1 0 = z0 := by simp [seg]

/-- ORACLE: spectral-theory/CPathIntegral.v : seg_1. -/
theorem seg_1 (z0 z1 : ℂ) : seg z0 z1 1 = z1 := by simp [seg]

/-- ORACLE: spectral-theory/CPathIntegral.v : Ccont_seg. -/
theorem Ccont_seg (z0 z1 : ℂ) : Continuous (seg z0 z1) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- ORACLE: spectral-theory/CPathIntegral.v : Ccont_seg'. -/
theorem Ccont_seg' (z0 z1 : ℂ) : Continuous (seg' z0 z1) := continuous_const

/-! ## The arc -/

/-- ORACLE: spectral-theory/CPathIntegral.v : arc. -/
noncomputable def arc (r u : ℝ) : ℂ := ⟨r * Real.cos u, r * Real.sin u⟩

/-- ORACLE: spectral-theory/CPathIntegral.v : arc'. -/
noncomputable def arc' (r u : ℝ) : ℂ := ⟨-(r * Real.sin u), r * Real.cos u⟩

/-- Bridge: `arc r = circleMap 0 r`. Exact. -/
theorem arc_eq_circleMap (r : ℝ) : arc r = circleMap 0 r := by
  funext u
  apply Complex.ext <;> simp [arc, circleMap, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- Bridge: `arc' r = deriv (circleMap 0 r)`. Exact. -/
theorem arc'_eq_deriv_circleMap (r : ℝ) : arc' r = deriv (circleMap 0 r) := by
  funext u
  rw [deriv_circleMap]
  apply Complex.ext <;> simp [arc', circleMap, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- `arc'` is the derivative of `arc`. -/
theorem hasDerivAt_arc (r u : ℝ) : HasDerivAt (arc r) (arc' r u) u := by
  rw [arc_eq_circleMap, arc'_eq_deriv_circleMap, deriv_circleMap]
  exact hasDerivAt_circleMap 0 r u

/-- ORACLE: spectral-theory/CPathIntegral.v : Cmod_arc. -/
theorem Cmod_arc (r u : ℝ) (hr : 0 ≤ r) : ‖circleMap 0 r u‖ = r := by
  rw [norm_circleMap_zero, abs_of_nonneg hr]

/-- ORACLE: spectral-theory/CPathIntegral.v : Cmod_arc'. -/
theorem Cmod_arc' (r u : ℝ) (hr : 0 ≤ r) : ‖deriv (circleMap 0 r) u‖ = r := by
  rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hr]

/-- ORACLE: spectral-theory/CPathIntegral.v : Ccont_arc. -/
theorem Ccont_arc (r : ℝ) : Continuous (circleMap 0 r) := continuous_circleMap 0 r

/-- ORACLE: spectral-theory/CPathIntegral.v : Ccont_arc'. -/
theorem Ccont_arc' (r : ℝ) : Continuous (deriv (circleMap 0 r)) := by
  have : deriv (circleMap 0 r) = fun u => circleMap 0 r u * I := funext (deriv_circleMap 0 r)
  rw [this]; exact (continuous_circleMap 0 r).mul continuous_const

/-- Bridge: the full-turn arc path integral is mathlib's `circleIntegral`. -/
theorem pathint_arc_eq_circleIntegral (r : ℝ) (f : ℂ → ℂ)
    (hf : Continuous fun u => f (arc r u) * arc' r u) :
    pathint (arc r) (arc' r) f 0 (2 * Real.pi) = ∮ z in C(0, r), f z := by
  rw [pathint_eq ((Ccont_iff _).2 hf), circleIntegral, arc_eq_circleMap,
    arc'_eq_deriv_circleMap]
  simp only [smul_eq_mul, mul_comm]

/-- Bridge: the arc path integral over `[-α, α]` is `TDLean.Newman.arcIntegral`. -/
theorem pathint_arc_eq_arcIntegral (r α : ℝ) (f : ℂ → ℂ)
    (hf : Continuous fun u => f (arc r u) * arc' r u) :
    pathint (arc r) (arc' r) f (-α) α = TDLean.Newman.arcIntegral f r α := by
  rw [pathint_eq ((Ccont_iff _).2 hf), TDLean.Newman.arcIntegral, arc_eq_circleMap,
    arc'_eq_deriv_circleMap]
  simp only [mul_comm]

end TDLean.Spectral.CPathIntegral
