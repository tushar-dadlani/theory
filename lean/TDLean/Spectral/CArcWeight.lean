/-
  TDLean.Spectral.CArcWeight

  ORACLE: spectral-theory/CArcWeight.v

  WHAT IS PROVED. All eleven Rocq results and the definition. The circle weight
  `wgt Rr t = (arc Rr t)⁻²` on `|z| = Rr`: the point is never `0` (`arc_ne0`), the tangent is
  `i` times the position (`arc_deriv_i`), `|wgt| = Rr⁻²` (`Cmod_wgt`); the order-3 Cauchy
  kernel at the centre collapses, `G(arc)·(arc − 0)⁻³·arc' = i·G(arc)·wgt` (`kernel3_wgt`);
  `wgt` and `G(arc)·wgt` are continuous (`Ccont_wgt`, `Ccont_G_wgt`); `arc² = Rr²(cos 2t,
  sin 2t)` (`arc_sq`, `Cnorm2_arc_sq`), so `Re wgt = Rr⁻² cos 2t`, `Im wgt = −Rr⁻² sin 2t`
  (`Re_wgt`, `Im_wgt`), and `∫₀^{2π} wgt = 0` (`Cintf_wgt_zero`, by wave 1's
  `JensenOrthogonality.cos_int_2PI`/`sin_int_2PI`, as in Rocq).

  MATHLIB IDENTIFICATIONS. `arc Rr = circleMap 0 Rr`, `arc' Rr = deriv (circleMap 0 Rr)`
  (`CPathIntegral`), `Cpow`/`Cinv` are `^`/`⁻¹`, `Cnorm2` is `Complex.normSq`, `Ccont` is
  `Continuous` (`CIntegral2.Ccont_iff`), `Cintf` the interval integral (`CIntegral2.Cintf_eq`).
  * `wgt_eq_exp`: `wgt Rr t = Rr⁻² e^{−2it}` — the `n = 2` Fourier mode, as the header says.
  * `circleIntegral_mul_inv_cube`: `∮_{C(0,Rr)} G(z)/z³ dz = i ∫₀^{2π} G(arc t)·wgt t dt` for
    every `G` (the use of `kernel3_wgt` the header describes), with no continuity hypothesis.
  * `integral_wgt_eq_zero_mathlib`: `Cintf_wgt_zero` again, from mathlib's
    `circleIntegral.integral_sub_zpow_of_ne` (`∮ z⁻³ = 0`) through the previous identity.

  FINDINGS. All true as stated, none vacuous. `arc_deriv_i` holds for every `Rr`; `Cmod_wgt`,
  `Re_wgt`, `Im_wgt` need `Rr ≠ 0` only. The Rocq `Ccont` witness of `Cintf_wgt_zero` is not
  needed (Lean's `Cintf` takes none). Borel–Carathéodory, named in the header, is not in the
  file. Axioms: the standard three.
-/
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegInt
import TDLean.Spectral.JensenOrthogonality

namespace TDLean.Spectral.CArcWeight

open Complex TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt

/-- ORACLE: spectral-theory/CArcWeight.v : wgt. `wgt Rr t = (arc Rr t)⁻²`. -/
noncomputable def wgt (Rr t : ℝ) : ℂ := ((arc Rr t) ^ 2)⁻¹

/-- ORACLE: spectral-theory/CArcWeight.v : arc_ne0. -/
theorem arc_ne0 (Rr t : ℝ) (hR : 0 < Rr) : arc Rr t ≠ 0 := by
  intro h
  have := Cmod_arc Rr t hR.le
  rw [← arc_eq_circleMap, h, norm_zero] at this
  exact hR.ne this

/-- ORACLE: spectral-theory/CArcWeight.v : arc_deriv_i.
The tangent to the circle is `i` times the position. -/
theorem arc_deriv_i (Rr t : ℝ) : arc' Rr t = I * arc Rr t := by
  apply Complex.ext <;> simp [arc, arc']

/-- ORACLE: spectral-theory/CArcWeight.v : Cmod_wgt. -/
theorem Cmod_wgt (Rr t : ℝ) (hR : 0 < Rr) : ‖wgt Rr t‖ = (Rr ^ 2)⁻¹ := by
  rw [wgt, norm_inv, norm_pow, arc_eq_circleMap, Cmod_arc Rr t hR.le]

/-- ORACLE: spectral-theory/CArcWeight.v : kernel3_wgt.
The order-3 Cauchy kernel at the centre: `G(arc)·(arc − 0)⁻³·arc' = i·G(arc)·wgt`. -/
theorem kernel3_wgt (G : ℂ → ℂ) (Rr t : ℝ) (hR : 0 < Rr) :
    G (arc Rr t) * ((arc Rr t - 0) ^ 3)⁻¹ * arc' Rr t = I * (G (arc Rr t) * wgt Rr t) := by
  have hA := arc_ne0 Rr t hR
  rw [arc_deriv_i, wgt, sub_zero]
  field_simp

/-- ORACLE: spectral-theory/CArcWeight.v : Ccont_wgt. -/
theorem Ccont_wgt (Rr : ℝ) (hR : 0 < Rr) : Ccont (wgt Rr) := by
  rw [Ccont_iff, show wgt Rr = fun t => ((arc Rr t) ^ 2)⁻¹ from rfl, arc_eq_circleMap]
  exact ((continuous_circleMap 0 Rr).pow 2).inv₀ fun t =>
    pow_ne_zero 2 (by rw [← arc_eq_circleMap]; exact arc_ne0 Rr t hR)

/-- ORACLE: spectral-theory/CArcWeight.v : Ccont_G_wgt. -/
theorem Ccont_G_wgt (G : ℂ → ℂ) (Rr : ℝ) (hR : 0 < Rr) (hG : CcontC G) :
    Ccont fun t => G (arc Rr t) * wgt Rr t := by
  have h1 : Ccont fun t => G (arc Rr t) :=
    hG (arc Rr) ((Ccont_iff _).2 (by rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr))
  rw [Ccont_iff] at h1 ⊢
  exact h1.mul ((Ccont_iff _).1 (Ccont_wgt Rr hR))

/-- ORACLE: spectral-theory/CArcWeight.v : arc_sq. -/
theorem arc_sq (Rr t : ℝ) :
    (arc Rr t) ^ 2 = ⟨Rr ^ 2 * Real.cos (2 * t), Rr ^ 2 * Real.sin (2 * t)⟩ := by
  apply Complex.ext <;> simp [arc, pow_two, Real.cos_two_mul, Real.sin_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- ORACLE: spectral-theory/CArcWeight.v : Cnorm2_arc_sq. -/
theorem Cnorm2_arc_sq (Rr t : ℝ) :
    normSq ⟨Rr ^ 2 * Real.cos (2 * t), Rr ^ 2 * Real.sin (2 * t)⟩ = Rr ^ 4 := by
  rw [normSq_mk]
  nlinarith [Real.sin_sq_add_cos_sq (2 * t)]

/-- ORACLE: spectral-theory/CArcWeight.v : Re_wgt. -/
theorem Re_wgt (Rr t : ℝ) (hR : 0 < Rr) :
    (wgt Rr t).re = (Rr ^ 2)⁻¹ * Real.cos (2 * t) := by
  rw [wgt, arc_sq, inv_re, Cnorm2_arc_sq]
  field_simp

/-- ORACLE: spectral-theory/CArcWeight.v : Im_wgt. -/
theorem Im_wgt (Rr t : ℝ) (hR : 0 < Rr) :
    (wgt Rr t).im = -(Rr ^ 2)⁻¹ * Real.sin (2 * t) := by
  rw [wgt, arc_sq, inv_im, Cnorm2_arc_sq]
  field_simp

/-- ORACLE: spectral-theory/CArcWeight.v : Cintf_wgt_zero.
`∫₀^{2π} wgt Rr t dt = 0`. (The Rocq `Ccont` witness is not needed.) -/
theorem Cintf_wgt_zero (Rr : ℝ) (hR : 0 < Rr) : Cintf (wgt Rr) 0 (2 * Real.pi) = 0 := by
  have hc := JensenOrthogonality.cos_int_2PI 2 (by norm_num)
  have hs := JensenOrthogonality.sin_int_2PI 2 (by norm_num)
  push_cast at hc hs
  apply Complex.ext
  · simp only [Cintf, zero_re]
    simp_rw [Re_wgt Rr _ hR]
    rw [intervalIntegral.integral_const_mul, hc, mul_zero]
  · simp only [Cintf, zero_im]
    simp_rw [Im_wgt Rr _ hR]
    rw [intervalIntegral.integral_const_mul, hs, mul_zero]

/-! ## Identifications -/

/-- `wgt Rr t = Rr⁻² e^{−2it}`: the `n = 2` Fourier mode. -/
theorem wgt_eq_exp (Rr t : ℝ) : wgt Rr t = ((Rr : ℂ) ^ 2)⁻¹ * exp (-(2 * t * I)) := by
  rw [wgt, arc_eq_circleMap, circleMap, zero_add, mul_pow, mul_inv, ← Complex.exp_nat_mul,
    ← Complex.exp_neg]
  push_cast; ring_nf

/-- The header's use of `kernel3_wgt`: `∮_{C(0,Rr)} G(z)·z⁻³ dz = i ∫₀^{2π} G(arc t)·wgt t dt`,
for every `G`. -/
theorem circleIntegral_mul_inv_cube (G : ℂ → ℂ) (Rr : ℝ) (hR : 0 < Rr) :
    (∮ z in C(0, Rr), G z * (z ^ 3)⁻¹)
      = I * ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * wgt Rr t := by
  rw [circleIntegral, intervalIntegral.integral_congr (g := fun t =>
    I * (G (arc Rr t) * wgt Rr t)) fun t _ => ?_]
  · exact intervalIntegral.integral_const_mul _ _
  simp only [smul_eq_mul]
  rw [← kernel3_wgt G Rr t hR, arc_eq_circleMap, arc'_eq_deriv_circleMap, sub_zero]
  ring

/-- `Cintf_wgt_zero` by Cauchy instead of orthogonality: mathlib's `∮ z⁻³ = 0`
(`circleIntegral.integral_sub_zpow_of_ne`). -/
theorem integral_wgt_eq_zero_mathlib (Rr : ℝ) (hR : 0 < Rr) :
    ∫ t in (0 : ℝ)..2 * Real.pi, wgt Rr t = 0 := by
  have h := circleIntegral_mul_inv_cube (fun _ => 1) Rr hR
  have h0 : (∮ z in C(0, Rr), (z - 0) ^ (-3 : ℤ)) = 0 :=
    circleIntegral.integral_sub_zpow_of_ne (by norm_num) 0 0 Rr
  simp only [sub_zero, zpow_neg] at h0
  simp only [one_mul] at h
  rw [show (fun z : ℂ => (z ^ 3)⁻¹) = fun z => (z ^ (3 : ℤ))⁻¹ by
    funext z; rw [zpow_ofNat]] at h
  rw [h0] at h
  exact (mul_eq_zero.1 h.symm).resolve_left I_ne_zero

end TDLean.Spectral.CArcWeight
