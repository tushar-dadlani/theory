/-
  TDLean.Spectral.PerronVertical

  ORACLE: spectral-theory/PerronVertical.v

  WHAT THE ROCQ FILE PROVES. The vertical Perron integral and the right edge of the Perron
  rectangle. With `Gint y c t = y^{c+it}/(c + it)`,
    `Vraw y c T = ∫_{−T}^{T} Gint y c t dt`,   `Vperron = Vraw/(2π)`,
  `right_edge_Vraw`: the integral of `y^s/s` along the segment `c − iT → c + iT` is
  `i · Vraw y c T` (substitution `t = −T + 2Tu`). Helpers: `Ccont_comp_R`, `Ld_cont`,
  `mkC_c_cont`, `mkC_c_ne0`, `Cmul_mkC0_i`, `Gint_cont`. All 7 Rocq results and the three
  definitions are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cintf` is `CIntegral2.Cintf` (no witness; the Rocq
  witness `Gint_cont y c Hc` becomes the unused argument `Hc` of `Vraw`), `pathint`, `seg`,
  `seg'` are `CPathIntegral`'s, `Cpw` is `CexpFull.Cpw`, `Ci` is `I`, `mkC a b` is `⟨a, b⟩`,
  `RtoC (/ (2 * PI))` is `((2π)⁻¹ : ℝ)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Vraw_eq_integral`: for `y > 0`, `Vraw y c T = ∫ t in −T..T, y^(c + ti)/(c + ti)` (`cpow`).
  * `right_edge_eq_integral`: the right edge is `i • ∫ t in −T..T, y^(c + ti)/(c + ti)`.
  * `right_edge_div_two_pi_I`: `(2πi)⁻¹ ∫_{c−iT}^{c+iT} y^s/s ds = Vperron y c T`.

  FINDINGS. All true. `right_edge_Vraw` does not need `0 < T` nor its continuity witness
  `HfF` (`right_edge_Vraw_all`: every real `T`; the Rocq proof needs `T > 0` only for the
  monotone change of variables of `Cintf_cov`). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.CSegCoV
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CexpFull
import TDLean.Spectral.PerronPower
import TDLean.Spectral.RectWinding
import TDLean.Spectral.PerronKernel

namespace TDLean.Spectral.PerronVertical

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.RectWinding

/-! ## Continuity helpers -/

/-- ORACLE: spectral-theory/PerronVertical.v : Ccont_comp_R. -/
theorem Ccont_comp_R (f : ℝ → ℂ) (g : ℝ → ℝ) (Hf : Ccont f)
    (Hg : ∀ x, continuity_pt g x) : Ccont fun u => f (g u) :=
  (Ccont_iff _).2 (((Ccont_iff f).1 Hf).comp
    (continuous_iff_continuousAt.2 fun x => (continuity_pt_iff g x).1 (Hg x)))

/-- ORACLE: spectral-theory/PerronVertical.v : Ld_cont. -/
theorem Ld_cont (p q x : ℝ) : continuity_pt (Ld p q) x :=
  (continuity_pt_iff _ _).2 (Ld_deriv p q x).continuousAt

theorem continuous_mkC_c (c : ℝ) : Continuous fun t : ℝ => (⟨c, t⟩ : ℂ) := by
  have : (fun t : ℝ => (⟨c, t⟩ : ℂ)) = fun t : ℝ => (c : ℂ) + (t : ℂ) * I :=
    funext fun t => mk_eq_add_mul_I c t
  rw [this]; fun_prop

/-- ORACLE: spectral-theory/PerronVertical.v : mkC_c_cont. -/
theorem mkC_c_cont (c : ℝ) : Ccont fun t : ℝ => (⟨c, t⟩ : ℂ) :=
  (Ccont_iff _).2 (continuous_mkC_c c)

/-- ORACLE: spectral-theory/PerronVertical.v : mkC_c_ne0. -/
theorem mkC_c_ne0 (c t : ℝ) (Hc : c ≠ 0) : (⟨c, t⟩ : ℂ) ≠ 0 := fun h =>
  Hc (by simpa using congrArg Complex.re h)

/-- ORACLE: spectral-theory/PerronVertical.v : Cmul_mkC0_i. `G · (ri) = i · (r G)`. -/
theorem Cmul_mkC0_i (G : ℂ) (r : ℝ) : G * ⟨0, r⟩ = I * ((r : ℂ) * G) := by
  apply Complex.ext <;> simp <;> ring

/-! ## The vertical Perron integrand and integral -/

/-- ORACLE: spectral-theory/PerronVertical.v : Gint. `y^{c+it}/(c + it)`. -/
noncomputable def Gint (y c t : ℝ) : ℂ := Cpw y ⟨c, t⟩ * (⟨c, t⟩ : ℂ)⁻¹

/-- ORACLE: spectral-theory/PerronVertical.v : Gint_cont. -/
theorem Gint_cont (y c : ℝ) (Hc : c ≠ 0) : Ccont (Gint y c) :=
  (Ccont_iff _).2 (((PerronPower.differentiable_Cpw y).continuous.comp (continuous_mkC_c c)).mul
    ((continuous_mkC_c c).inv₀ fun t => mkC_c_ne0 c t Hc))

/-- ORACLE: spectral-theory/PerronVertical.v : Vraw. `∫_{−T}^{T} y^{c+it}/(c + it) dt`
(`Hc` is the Rocq continuity witness argument, unused by `Cintf`). -/
noncomputable def Vraw (y c T : ℝ) (_Hc : c ≠ 0) : ℂ := Cintf (Gint y c) (-T) T

/-- ORACLE: spectral-theory/PerronVertical.v : Vperron. `Vraw/(2π)`. -/
noncomputable def Vperron (y c T : ℝ) (Hc : c ≠ 0) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Vraw y c T Hc

theorem Gint_eq_cpow {y : ℝ} (hy : 0 < y) (c t : ℝ) :
    Gint y c t = (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) := by
  rw [Gint, Cpw_eq_cpow hy, mk_eq_add_mul_I, div_eq_mul_inv]

/-- `Vraw` is mathlib's interval integral of `Gint`. -/
theorem Vraw_eq (y c T : ℝ) (Hc : c ≠ 0) : Vraw y c T Hc = ∫ t in -T..T, Gint y c t :=
  Cintf_eq (Gint_cont y c Hc) _ _

/-- **mathlib form**: `Vraw y c T = ∫ t in −T..T, y^(c + ti)/(c + ti)` for `y > 0`. -/
theorem Vraw_eq_integral {y : ℝ} (hy : 0 < y) (c T : ℝ) (Hc : c ≠ 0) :
    Vraw y c T Hc = ∫ t in -T..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) := by
  rw [Vraw_eq]; simp only [Gint_eq_cpow hy]

/-! ## The right edge is `i · Vraw` -/

/-- The right edge as mathlib's `i • ∫ t in −T..T, Gint y c t`, every real `T`. -/
theorem right_edge_eq_integral_Gint (y c T : ℝ) (Hc : c ≠ 0) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      = I • ∫ t in -T..T, Gint y c t := by
  have hcont : Continuous fun u => (fun z => Cpw y z * z⁻¹) (seg ⟨c, -T⟩ ⟨c, T⟩ u) :=
    ((PerronPower.differentiable_Cpw y).continuous.comp (Ccont_seg _ _)).mul
      ((Ccont_seg _ _).inv₀ fun u => vseg_ne c (-T) T u Hc)
  rw [vseg_eq_integral _ c (-T) T hcont]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Gint, ← mk_eq_add_mul_I]

/-- `right_edge_Vraw` for **every** real `T`, with no continuity witness. -/
theorem right_edge_Vraw_all (y c T : ℝ) (Hc : c ≠ 0) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      = I * Vraw y c T Hc := by
  rw [right_edge_eq_integral_Gint y c T Hc, Vraw_eq, smul_eq_mul]

/-- ORACLE: spectral-theory/PerronVertical.v : right_edge_Vraw.
`∫_{c−iT}^{c+iT} y^s/s ds = i · Vraw y c T` (`0 < T` and `HfF` unused:
`right_edge_Vraw_all`). -/
theorem right_edge_Vraw (y c T : ℝ) (Hc : c ≠ 0) (_HT : 0 < T)
    (_HfF : Ccont fun u => Cpw y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * (seg ⟨c, -T⟩ ⟨c, T⟩ u)⁻¹
      * seg' ⟨c, -T⟩ ⟨c, T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      = I * Vraw y c T Hc :=
  right_edge_Vraw_all y c T Hc

/-- **mathlib form** of the right edge, `y > 0`:
`∫_{c−iT}^{c+iT} y^s/s ds = i • ∫ t in −T..T, y^(c + ti)/(c + ti)`. -/
theorem right_edge_eq_integral {y : ℝ} (hy : 0 < y) (c T : ℝ) (Hc : c ≠ 0) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => (y : ℂ) ^ z / z) 0 1
      = I • ∫ t in -T..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) := by
  have hK : (fun z : ℂ => (y : ℂ) ^ z / z) = fun z => Cpw y z * z⁻¹ :=
    funext fun z => by rw [Cpw_eq_cpow hy, div_eq_mul_inv]
  rw [hK, right_edge_Vraw_all y c T Hc, ← Vraw_eq_integral hy c T Hc, smul_eq_mul]

/-- The truncated Perron integral: `(2πi)⁻¹ ∫_{c−iT}^{c+iT} y^s/s ds = Vperron y c T`. -/
theorem right_edge_div_two_pi_I (y c T : ℝ) (Hc : c ≠ 0) :
    (2 * Real.pi * I)⁻¹
        * pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      = Vperron y c T Hc := by
  rw [right_edge_Vraw_all y c T Hc, Vperron]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

end TDLean.Spectral.PerronVertical
