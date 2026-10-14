/-
  TDLean.Spectral.CIntfLinear

  ORACLE: spectral-theory/CIntfLinear.v

  WHAT IS PROVED. Linearity of the complex integral `Cintf` of continuous integrands: complex
  scaling `∫ c·f = c ∫ f` (`Cintf_scal`) and additivity `∫ (f + g) = ∫ f + ∫ g` (`Cintf_add`);
  underneath, for Rocq's Riemann integral, transport of the integral along an equality of
  integrands (`RiemannInt_ext_fun`), real scaling (`RInt_scal`) and two-term linearity
  (`RInt_lin2`); the componentwise algebra `Re_Cmul`, `Im_Cmul`, `Re_Cadd`, `Im_Cadd`; and
  domination by a function, `|∫ f| ≤ 2 ∫ g` when `|f| ≤ g` on `[a, b]` (`Cintf_dom`). All ten
  Rocq results are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` the norm, `Ccont f` is the repository's
  `CIntegral2.Ccont` (`↔ Continuous f`, `Ccont_iff`), `Cintf f Hf a b` is `CIntegral2.Cintf f a b`
  (the witness `Hf` is not an argument), Rocq's `Riemann_integrable`/`RiemannInt` are the
  repository's literal transcriptions in `RiemannInt` (witness-carrying).

  MATHLIB IDENTIFICATIONS. `Cintf f a b = ∫ x in a..b, f x` for continuous `f`
  (`CIntegral2.Cintf_eq`) and `RiemannInt pr = ∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`), so the results are `intervalIntegral.integral_const_mul`,
  `integral_add`, and `intervalIntegral.norm_integral_le_of_norm_le`. `Re_Cmul` … `Im_Cadd` are
  `Complex.mul_re`, `mul_im`, `add_re`, `add_im`.

  FINDINGS. All true, none vacuous. `RiemannInt_ext_fun` is the witness-irrelevance of the Rocq
  integral (in Lean, both sides are `∫ x in a..b`). The factor `2` in `Cintf_dom` is an artifact
  of the Re/Im split; the sharp form is `|∫ f| ≤ ∫ g` (`Cintf_dom_sharp`). For the interval
  integral, `Cintf_scal` holds with no continuity hypothesis at all (`integral_const_mul`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CHoloCcontC
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.RiemannInt

namespace TDLean.Spectral.CIntfLinear

open MeasureTheory Set TDLean.Spectral.CIntegral2 TDLean.Spectral.RiemannInt

/-! ## A. Transport along an equality of integrands -/

/-- ORACLE: spectral-theory/CIntfLinear.v : RiemannInt_ext_fun.
The Rocq integral does not depend on the integrand's syntax or on the witness. -/
theorem RiemannInt_ext_fun (f g : ℝ → ℝ) (a b : ℝ) (prf : Riemann_integrable f a b)
    (prg : Riemann_integrable g a b) (E : f = g) : RiemannInt prf = RiemannInt prg := by
  rw [RiemannInt_eq, RiemannInt_eq, E]

/-- ORACLE: spectral-theory/CIntfLinear.v : Re_Cmul. -/
theorem Re_Cmul (c w : ℂ) : (c * w).re = c.re * w.re - c.im * w.im := Complex.mul_re c w

/-- ORACLE: spectral-theory/CIntfLinear.v : Im_Cmul. -/
theorem Im_Cmul (c w : ℂ) : (c * w).im = c.re * w.im + c.im * w.re := Complex.mul_im c w

/-- ORACLE: spectral-theory/CIntfLinear.v : Re_Cadd. -/
theorem Re_Cadd (x w : ℂ) : (x + w).re = x.re + w.re := Complex.add_re x w

/-- ORACLE: spectral-theory/CIntfLinear.v : Im_Cadd. -/
theorem Im_Cadd (x w : ℂ) : (x + w).im = x.im + w.im := Complex.add_im x w

/-! ## B. Real scaling and two-term linearity -/

/-- ORACLE: spectral-theory/CIntfLinear.v : RInt_scal. -/
theorem RInt_scal (c : ℝ) (h : ℝ → ℝ) (a b : ℝ) (prh : Riemann_integrable h a b)
    (pr : Riemann_integrable (fun x => c * h x) a b) : RiemannInt pr = c * RiemannInt prh := by
  rw [RiemannInt_eq, RiemannInt_eq, intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/CIntfLinear.v : RInt_lin2. -/
theorem RInt_lin2 (c1 c2 : ℝ) (h1 h2 : ℝ → ℝ) (a b : ℝ) (pr1 : Riemann_integrable h1 a b)
    (pr2 : Riemann_integrable h2 a b)
    (pr : Riemann_integrable (fun x => c1 * h1 x + c2 * h2 x) a b) :
    RiemannInt pr = c1 * RiemannInt pr1 + c2 * RiemannInt pr2 := by
  have i1 := Riemann_integrable.intervalIntegrable pr1
  have i2 := Riemann_integrable.intervalIntegrable pr2
  rw [RiemannInt_eq, RiemannInt_eq, RiemannInt_eq,
    intervalIntegral.integral_add (i1.const_mul c1) (i2.const_mul c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-! ## C, D. Complex scaling and addition -/

/-- ORACLE: spectral-theory/CIntfLinear.v : Cintf_scal. -/
theorem Cintf_scal (c : ℂ) (f : ℝ → ℂ) (Hf : Ccont f) (Hcf : Ccont fun u => c * f u)
    (a b : ℝ) : Cintf (fun u => c * f u) a b = c * Cintf f a b := by
  rw [Cintf_eq Hcf, Cintf_eq Hf]; exact intervalIntegral.integral_const_mul c f

/-- ORACLE: spectral-theory/CIntfLinear.v : Cintf_add. -/
theorem Cintf_add (f g : ℝ → ℂ) (Hf : Ccont f) (Hg : Ccont g)
    (Hfg : Ccont fun u => f u + g u) (a b : ℝ) :
    Cintf (fun u => f u + g u) a b = Cintf f a b + Cintf g a b := by
  rw [Cintf_eq Hfg, Cintf_eq Hf, Cintf_eq Hg]
  exact intervalIntegral.integral_add (((Ccont_iff f).1 Hf).intervalIntegrable a b)
    (((Ccont_iff g).1 Hg).intervalIntegrable a b)

/-- mathlib's form of `Cintf_scal`: no hypothesis on `f` (`integral_const_mul`). -/
theorem integral_scal (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ u in a..b, c * f u = c * ∫ u in a..b, f u :=
  intervalIntegral.integral_const_mul c f

/-! ## E. Domination by a function -/

/-- Sharp form of `Cintf_dom` (no factor `2`): `|∫ f| ≤ ∫ g` when `|f| ≤ g` on `[a, b]`. -/
theorem Cintf_dom_sharp (f : ℝ → ℂ) (Hf : Ccont f) (g : ℝ → ℝ) (a b : ℝ)
    (prg : Riemann_integrable g a b) (hab : a ≤ b)
    (Hdom : ∀ t, a ≤ t → t ≤ b → ‖f t‖ ≤ g t) : ‖Cintf f a b‖ ≤ RiemannInt prg := by
  rw [Cintf_eq Hf, RiemannInt_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun t ht => Hdom t ht.1.le ht.2)
    (Riemann_integrable.intervalIntegrable prg)

/-- ORACLE: spectral-theory/CIntfLinear.v : Cintf_dom. -/
theorem Cintf_dom (f : ℝ → ℂ) (Hf : Ccont f) (g : ℝ → ℝ) (a b : ℝ)
    (prg : Riemann_integrable g a b) (hab : a ≤ b)
    (Hdom : ∀ t, a ≤ t → t ≤ b → ‖f t‖ ≤ g t) : ‖Cintf f a b‖ ≤ 2 * RiemannInt prg := by
  have h := Cintf_dom_sharp f Hf g a b prg hab Hdom
  have h0 : 0 ≤ RiemannInt prg := (norm_nonneg _).trans h
  linarith

end TDLean.Spectral.CIntfLinear
