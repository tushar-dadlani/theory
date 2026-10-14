/-
  TDLean.Spectral.CPolarPath

  ORACLE: spectral-theory/CPolarPath.v

  WHAT IS PROVED. All nine Rocq results. If along a path `γ` the function `F` has the polar
  form `F(γ u) = e^{Lg u} (cos ph u, sin ph u)` with differentiable `Lg`, `ph`
  (`Lg' = Ld`, `ph' = phd`), and `F' = Fd` along `γ`, then the two components of `F(γ u)`
  have the derivatives forced by the polar form (`polar_Re_deriv`, `polar_Im_deriv`), the
  chain rule identifies `Fd(γ u)·γ'(u)` componentwise (`chain_Re`, `chain_Im`), the
  log-derivative integrand collapses to `(Ld u, phd u)` (`quot_polar`, `integrand_polar`),
  and so
  `∫ₐᵇ Fd(γ u)/F(γ u) · γ'(u) du = (Lg b - Lg a) + i (ph b - ph a)`
  (`pathint_logderiv_phase`). `pathint_phase_loc` is the same conclusion with all
  hypotheses on `[a, b]` only and the collapse of the integrand assumed. `count_eq_phase`:
  if four complex numbers `(rᵢ, dᵢ)` sum to `2πi n`, then `∑ dᵢ = 2πn` and `∑ rᵢ = 0`.

  MATHLIB IDENTIFICATIONS. `derivable_pt_lim ↔ HasDerivAt`, `is_Cderiv ↔ HasDerivAt`;
  Rocq's componentwise path derivative (`HgR`, `HgI`) is `HasDerivAt γ (γ' u) u`
  (`CPathFTC.hasDerivAt_iff_re_im`); `pathint` is `∫ u in a..b, f (γ u) * γ' u` for
  continuous integrands (`CPathIntegral.pathint_eq`); `mkC x y = ⟨x, y⟩`. The polar
  hypothesis is `F(γ u) = exp (Lg u + ph u · i)` (`polar_iff_exp`), so `Lg + i·ph` is a
  continuous logarithm of `F ∘ γ` and the theorem is the FTC for it
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).

  FINDINGS. All true as stated. As in Rocq, the section hypotheses are global (`∀ u : ℝ`);
  `pathint_phase_loc` is the localised version. `count_eq_phase` is pure bookkeeping (real
  and imaginary parts). Axioms: the standard three.
-/
import TDLean.Spectral.CPathFTC
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace TDLean.Spectral.CPolarPath

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CPathFTC

/-- The polar hypothesis is `F(γ u) = exp (Lg u + ph u · i)`. -/
theorem polar_iff_exp (z : ℂ) (L p : ℝ) :
    (z.re = Real.exp L * Real.cos p ∧ z.im = Real.exp L * Real.sin p) ↔
      z = Complex.exp ((L : ℂ) + (p : ℂ) * I) := by
  have e : Complex.exp ((L : ℂ) + (p : ℂ) * I)
      = ⟨Real.exp L * Real.cos p, Real.exp L * Real.sin p⟩ := by
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    apply Complex.ext <;>
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_re]
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩; exact Complex.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

section PolarPath

variable (F Fd : ℂ → ℂ) (gam gam' : ℝ → ℂ) (Lg ph Ld phd : ℝ → ℝ)

/-- ORACLE: spectral-theory/CPolarPath.v : polar_Re_deriv. -/
theorem polar_Re_deriv (HL : ∀ u, HasDerivAt Lg (Ld u) u) (Hp : ∀ u, HasDerivAt ph (phd u) u)
    (Hre : ∀ u, (F (gam u)).re = Real.exp (Lg u) * Real.cos (ph u)) (u : ℝ) :
    HasDerivAt (fun s => (F (gam s)).re)
      (Real.exp (Lg u) * Ld u * Real.cos (ph u)
        + Real.exp (Lg u) * (-Real.sin (ph u) * phd u)) u := by
  have e : (fun s => (F (gam s)).re) = fun s => Real.exp (Lg s) * Real.cos (ph s) :=
    funext Hre
  rw [e]
  have h1 : HasDerivAt (fun s => Real.exp (Lg s)) (Real.exp (Lg u) * Ld u) u := (HL u).exp
  have h2 : HasDerivAt (fun s => Real.cos (ph s)) (-Real.sin (ph u) * phd u) u := by
    simpa using (Hp u).cos
  exact h1.mul h2

/-- ORACLE: spectral-theory/CPolarPath.v : polar_Im_deriv. -/
theorem polar_Im_deriv (HL : ∀ u, HasDerivAt Lg (Ld u) u) (Hp : ∀ u, HasDerivAt ph (phd u) u)
    (Him : ∀ u, (F (gam u)).im = Real.exp (Lg u) * Real.sin (ph u)) (u : ℝ) :
    HasDerivAt (fun s => (F (gam s)).im)
      (Real.exp (Lg u) * Ld u * Real.sin (ph u)
        + Real.exp (Lg u) * (Real.cos (ph u) * phd u)) u := by
  have e : (fun s => (F (gam s)).im) = fun s => Real.exp (Lg s) * Real.sin (ph s) :=
    funext Him
  rw [e]
  have h1 : HasDerivAt (fun s => Real.exp (Lg s)) (Real.exp (Lg u) * Ld u) u := (HL u).exp
  have h2 : HasDerivAt (fun s => Real.sin (ph s)) (Real.cos (ph u) * phd u) u := by
    simpa using (Hp u).sin
  exact h1.mul h2

/-- ORACLE: spectral-theory/CPolarPath.v : chain_Re. -/
theorem chain_Re (Hg : ∀ u, HasDerivAt gam (gam' u) u)
    (HF : ∀ u, HasDerivAt F (Fd (gam u)) (gam u))
    (HL : ∀ u, HasDerivAt Lg (Ld u) u) (Hp : ∀ u, HasDerivAt ph (phd u) u)
    (Hre : ∀ u, (F (gam u)).re = Real.exp (Lg u) * Real.cos (ph u)) (u : ℝ) :
    (Fd (gam u) * gam' u).re
      = Real.exp (Lg u) * Ld u * Real.cos (ph u)
        + Real.exp (Lg u) * (-Real.sin (ph u) * phd u) :=
  ((hasDerivAt_iff_re_im _ _ u).1 (hasDerivAt_comp_path (HF u) (Hg u))).1.unique
    (polar_Re_deriv F gam Lg ph Ld phd HL Hp Hre u)

/-- ORACLE: spectral-theory/CPolarPath.v : chain_Im. -/
theorem chain_Im (Hg : ∀ u, HasDerivAt gam (gam' u) u)
    (HF : ∀ u, HasDerivAt F (Fd (gam u)) (gam u))
    (HL : ∀ u, HasDerivAt Lg (Ld u) u) (Hp : ∀ u, HasDerivAt ph (phd u) u)
    (Him : ∀ u, (F (gam u)).im = Real.exp (Lg u) * Real.sin (ph u)) (u : ℝ) :
    (Fd (gam u) * gam' u).im
      = Real.exp (Lg u) * Ld u * Real.sin (ph u)
        + Real.exp (Lg u) * (Real.cos (ph u) * phd u) :=
  ((hasDerivAt_iff_re_im _ _ u).1 (hasDerivAt_comp_path (HF u) (Hg u))).2.unique
    (polar_Im_deriv F gam Lg ph Ld phd HL Hp Him u)

end PolarPath

/-- ORACLE: spectral-theory/CPolarPath.v : quot_polar. -/
theorem quot_polar (W V : ℂ) (e Lc pc c s : ℝ) (He : 0 < e) (Hsc : c * c + s * s = 1)
    (HWr : W.re = e * Lc * c + e * (-s * pc)) (HWi : W.im = e * Lc * s + e * (c * pc))
    (HVr : V.re = e * c) (HVi : V.im = e * s) : W * V⁻¹ = ⟨Lc, pc⟩ := by
  have hV : V = ⟨e * c, e * s⟩ := Complex.ext HVr HVi
  have hW : W = ⟨e * c, e * s⟩ * ⟨Lc, pc⟩ := by
    apply Complex.ext
    · simp [HWr]; ring
    · simp [HWi]; ring
  have hV0 : V ≠ 0 := by
    intro h
    have : V.re * V.re + V.im * V.im = 0 := by simp [h]
    rw [HVr, HVi] at this
    nlinarith [mul_pos He He]
  rw [hW, ← hV, mul_comm V, mul_assoc, mul_inv_cancel₀ hV0, mul_one]

section PolarPath2

variable (F Fd : ℂ → ℂ) (gam gam' : ℝ → ℂ) (Lg ph Ld phd : ℝ → ℝ)

/-- ORACLE: spectral-theory/CPolarPath.v : integrand_polar.
    `Fd(γ u) / F(γ u) · γ'(u) = Ld u + i phd u`. -/
theorem integrand_polar (Hg : ∀ u, HasDerivAt gam (gam' u) u)
    (HF : ∀ u, HasDerivAt F (Fd (gam u)) (gam u))
    (HL : ∀ u, HasDerivAt Lg (Ld u) u) (Hp : ∀ u, HasDerivAt ph (phd u) u)
    (Hre : ∀ u, (F (gam u)).re = Real.exp (Lg u) * Real.cos (ph u))
    (Him : ∀ u, (F (gam u)).im = Real.exp (Lg u) * Real.sin (ph u)) (u : ℝ) :
    Fd (gam u) * (F (gam u))⁻¹ * gam' u = ⟨Ld u, phd u⟩ := by
  rw [mul_right_comm]
  exact quot_polar _ _ (Real.exp (Lg u)) (Ld u) (phd u) (Real.cos (ph u)) (Real.sin (ph u))
    (Real.exp_pos _) (by nlinarith [Real.sin_sq_add_cos_sq (ph u)])
    (chain_Re F Fd gam gam' Lg ph Ld phd Hg HF HL Hp Hre u)
    (chain_Im F Fd gam gam' Lg ph Ld phd Hg HF HL Hp Him u) (Hre u) (Him u)

/-- ORACLE: spectral-theory/CPolarPath.v : pathint_phase_loc.
    Hypotheses on `[a, b]` only: `Lg' = Ld`, `ph' = phd`, and the integrand is `Ld + i phd`
    there; then `∫ₐᵇ Fd(γ)/F(γ) · γ' = (Lg b - Lg a) + i (ph b - ph a)`. -/
theorem pathint_phase_loc (a b : ℝ) (Hab : a ≤ b)
    (HL : ∀ u, a ≤ u → u ≤ b → HasDerivAt Lg (Ld u) u)
    (Hp : ∀ u, a ≤ u → u ≤ b → HasDerivAt ph (phd u) u)
    (Hint : ∀ u, a ≤ u → u ≤ b → Fd (gam u) * (F (gam u))⁻¹ * gam' u = ⟨Ld u, phd u⟩)
    (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b = ⟨Lg b - Lg a, ph b - ph a⟩ := by
  rw [pathint_eq ((Ccont_iff _).2 Hf)]
  have hG : ∀ u ∈ uIcc a b, HasDerivAt (fun s => (Lg s : ℂ) + (ph s : ℂ) * I)
      (Fd (gam u) * (F (gam u))⁻¹ * gam' u) u := by
    intro u hu
    rw [uIcc_of_le Hab] at hu
    rw [Hint u hu.1 hu.2]
    have := (HL u hu.1 hu.2).ofReal_comp.add ((Hp u hu.1 hu.2).ofReal_comp.mul_const I)
    convert this using 1
    apply Complex.ext <;> simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (Hf.intervalIntegrable a b)]
  apply Complex.ext <;> simp

/-- ORACLE: spectral-theory/CPolarPath.v : pathint_logderiv_phase.
    With the polar form `F(γ u) = e^{Lg u}(cos ph u, sin ph u)` everywhere:
    `∫ₐᵇ Fd(γ)/F(γ) · γ' = (Lg b - Lg a) + i (ph b - ph a)`. -/
theorem pathint_logderiv_phase (Hg : ∀ u, HasDerivAt gam (gam' u) u)
    (HF : ∀ u, HasDerivAt F (Fd (gam u)) (gam u))
    (HL : ∀ u, HasDerivAt Lg (Ld u) u) (Hp : ∀ u, HasDerivAt ph (phd u) u)
    (Hre : ∀ u, (F (gam u)).re = Real.exp (Lg u) * Real.cos (ph u))
    (Him : ∀ u, (F (gam u)).im = Real.exp (Lg u) * Real.sin (ph u))
    (a b : ℝ) (Hab : a ≤ b) (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b = ⟨Lg b - Lg a, ph b - ph a⟩ :=
  pathint_phase_loc F Fd gam gam' Lg ph Ld phd a b Hab (fun u _ _ => HL u) (fun u _ _ => Hp u)
    (fun u _ _ => integrand_polar F Fd gam gam' Lg ph Ld phd Hg HF HL Hp Hre Him u) Hf

end PolarPath2

/-- ORACLE: spectral-theory/CPolarPath.v : count_eq_phase. -/
theorem count_eq_phase (n : ℕ) (r1 r2 r3 r4 d1 d2 d3 d4 : ℝ)
    (H : (⟨r1, d1⟩ : ℂ) + (⟨r2, d2⟩ + (⟨r3, d3⟩ + ⟨r4, d4⟩))
      = ((n : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩) :
    d1 + d2 + d3 + d4 = 2 * Real.pi * n ∧ r1 + r2 + r3 + r4 = 0 := by
  have HR := congrArg Complex.re H
  have HI := congrArg Complex.im H
  simp at HR HI
  constructor <;> linarith

end TDLean.Spectral.CPolarPath
