/-
  TDLean.Spectral.WeylFunction

  ORACLE: spectral-theory/WeylFunction.v

  WHAT THE ROCQ FILE PROVES. With `uDir = −1`, `cayley z = (z − i)/(z + i)`, `U1`, `ext_point`
  (`SelfAdjointExtension`): `uDir ∈ U1`, `uDir ≠ 1` (`uDir_unit`, `uDir_ne_C1`);
  `cayley 0 = uDir` (`cayley_zero`); `Re (cayley x) · (x² + 1) = x² − 1` (`cayley_RtoC_Re`);
  `cayley x = uDir ↔ x = 0` for real `x` (`cayley_eq_uDir`); `ext_point uDir = 0`
  (`ext_point_uDir`). With `Wxi t = cayley (xir t)`, `xir t = Ξ(t) = Re XiC(½ + it)`:
  `Wxi t ∈ U1` (`Wxi_unit`) and `spec Bxi t ↔ Wxi t = uDir` (`zeros_are_Dirichlet_phase`,
  i.e. `Ξ(t) = 0 ↔ Wxi t = −1`). With `Smat t = XiC(1 − s)/XiC(s)`, `s = ½ + it`:
  `Smat = Sphase` (`Smat_eq_Sphase`), `Smat t = 1` where `Bxi t ≠ 0` (`scattering_trivial`),
  `Smat t = XiC(s)/XiC(s)` (`Smat_from_FE`). All 11 Rocq results and the definitions `uDir`,
  `Wxi`, `Smat` are ported with their names.

  WHAT IT DOES NOT PROVE. No operator, boundary triple or Weyl function in the operator-theory
  sense is constructed: `Wxi` is the Cayley transform of the real number `Ξ(t)`, and
  `zeros_are_Dirichlet_phase` is `cayley x = −1 ↔ x = 0` applied at `x = Ξ(t)`. `Smat` is
  not a scattering matrix: by the functional equation it is the constant `1` off the zeros of
  `Ξ` and `0` at them (`Smat_eq_ite`; `0⁻¹ = 0`). The "Hilbert–Pólya gap" in the header is
  untouched.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Wxi_eq_Zline`: `Wxi = cayley ∘ TDLean.FE.Zline` (`xir = Zline`,
    `XirIntegralReduction.xir_eq_Zline`); `Wxi t = cayleyEquiv (Ξ t)`; `Wxi` is continuous.
  * `Wxi_eq_uDir_iff_xi`: `Wxi t = −1 ↔ ξ(½ + it) = 0` (`TDLean.FE.xi`).
  * `Wxi_zero_ne_uDir`: `Wxi 0 ≠ −1` (from `Ξ(0) > 0`); `exists_Dirichlet_phase`: `Wxi t = −1`
    for some `t ∈ (14, 15)` (from the kernel-checked zero `XirSignChange.xir_zero_14_15`).

  FINDINGS.
  * `Smat_eq_Sphase`, `scattering_trivial`, `Smat_from_FE` hold, but "the FE IS the
    unitarity of scattering" is the identity `XiC(1 − s) = XiC(s)`; `Smat` carries no
    information beyond the zero set of `Ξ` (`Smat_eq_ite`).
  * `Smat_from_FE`'s hypothesis `Bxi t ≠ 0` is unused (`Smat_from_FE'`).
  * The Rocq file locates no zero of `Ξ`; the one used in `exists_Dirichlet_phase` comes from
    `XirSignChange` (beyond Rocq).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.DilationBoundary
import TDLean.Spectral.SelfAdjointExtension
import TDLean.Spectral.XirIntegralReduction
import TDLean.Spectral.XirSignChange

namespace TDLean.Spectral.WeylFunction

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC XiC_symmetric)
open TDLean.Spectral.CoherenceSingularity (crit xir XiC_crit_eq)
open TDLean.Spectral.BerryKeatingDilation (spec Bxi spec_Bxi_xir)
open TDLean.Spectral.DilationBoundary (Sphase Sphase_unit FE_crit)
open TDLean.Spectral.SelfAdjointExtension (cayley U1 ext_point icayley cayley_maps_unit
  cayleyEquiv)

/-! ## A. The Dirichlet extension phase `u = −1 = cayley 0` -/

/-- ORACLE (definition): spectral-theory/WeylFunction.v : uDir. `−1`. -/
def uDir : ℂ := -1

/-- ORACLE: spectral-theory/WeylFunction.v : uDir_unit. -/
theorem uDir_unit : U1 uDir := by simp [U1, uDir]

/-- ORACLE: spectral-theory/WeylFunction.v : uDir_ne_C1. -/
theorem uDir_ne_C1 : uDir ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp [uDir] at this; norm_num at this

/-- ORACLE: spectral-theory/WeylFunction.v : cayley_zero. `cayley 0 = −1`. -/
theorem cayley_zero : cayley ((0 : ℝ) : ℂ) = uDir := by
  simp [cayley, uDir]

/-- ORACLE: spectral-theory/WeylFunction.v : cayley_RtoC_Re.
`Re (cayley x) · (x² + 1) = x² − 1`. -/
theorem cayley_RtoC_Re (x : ℝ) : (cayley x).re * (x * x + 1) = x * x - 1 := by
  have hd := SelfAdjointExtension.ofReal_add_I_ne_zero x
  have hn : normSq ((x : ℂ) + I) = x * x + 1 := by simp [normSq_apply]
  rw [cayley, div_re]
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, hn]
  field_simp
  ring

/-- ORACLE: spectral-theory/WeylFunction.v : cayley_eq_uDir. `cayley x = −1 ↔ x = 0`. -/
theorem cayley_eq_uDir (x : ℝ) : cayley x = uDir ↔ x = 0 := by
  constructor
  · intro h
    have HR := cayley_RtoC_Re x
    rw [h] at HR; simp [uDir] at HR; nlinarith
  · rintro rfl; exact cayley_zero

/-- ORACLE: spectral-theory/WeylFunction.v : ext_point_uDir. `ext_point (−1) = 0`. -/
theorem ext_point_uDir : ext_point uDir = 0 := by
  simp [ext_point, icayley, uDir]

/-! ## B. The "Weyl function" `Wxi t = cayley (Ξ t)` -/

/-- ORACLE (definition): spectral-theory/WeylFunction.v : Wxi. `cayley (xir t)`. -/
noncomputable def Wxi (t : ℝ) : ℂ := cayley (xir t)

/-- ORACLE: spectral-theory/WeylFunction.v : Wxi_unit. `Wxi t ∈ U1`. -/
theorem Wxi_unit (t : ℝ) : U1 (Wxi t) := cayley_maps_unit _

/-- ORACLE: spectral-theory/WeylFunction.v : zeros_are_Dirichlet_phase.
`spec Bxi t ↔ Wxi t = −1`, i.e. `Ξ(t) = 0 ↔ cayley (Ξ t) = −1`. -/
theorem zeros_are_Dirichlet_phase (t : ℝ) : spec Bxi t ↔ Wxi t = uDir := by
  rw [spec_Bxi_xir, Wxi, cayley_eq_uDir]

/-- `Wxi` is `cayley ∘ Z` with `Z = TDLean.FE.Zline` (`= Ξ`). -/
theorem Wxi_eq_Zline (t : ℝ) : Wxi t = cayley (TDLean.FE.Zline t) := by
  rw [Wxi, XirIntegralReduction.xir_eq_Zline]

/-- `Wxi t` is the bijection `cayleyEquiv : ℝ ≃ U1 \ {1}` applied to `Ξ(t)`. -/
theorem Wxi_eq_cayleyEquiv (t : ℝ) : Wxi t = (cayleyEquiv (xir t) : ℂ) := rfl

/-- `Wxi` never takes the value `1`. -/
theorem Wxi_ne_one (t : ℝ) : Wxi t ≠ 1 := SelfAdjointExtension.cayley_ne_one _

/-- `Wxi` is continuous. -/
theorem continuous_Wxi : Continuous Wxi := by
  have hc : Continuous fun x : ℝ => ((x : ℂ) - I) / ((x : ℂ) + I) :=
    Continuous.div (by fun_prop) (by fun_prop)
      (fun x => SelfAdjointExtension.ofReal_add_I_ne_zero x)
  exact hc.comp CoherenceSingularity.continuous_xir

/-- `Wxi t = −1 ↔ ξ(½ + it) = 0` (`ξ = TDLean.FE.xi`). -/
theorem Wxi_eq_uDir_iff_xi (t : ℝ) : Wxi t = uDir ↔ TDLean.FE.xi (1 / 2 + t * I) = 0 := by
  rw [Wxi, cayley_eq_uDir, CoherenceSingularity.xir_eq_xi, Complex.ofReal_eq_zero]

/-- `Wxi 0 ≠ −1`, since `Ξ(0) > 0`. -/
theorem Wxi_zero_ne_uDir : Wxi 0 ≠ uDir := by
  rw [Wxi, Ne, cayley_eq_uDir]; exact CoherenceSingularity.xir_zero_pos.ne'

/-- **Beyond Rocq.** The Dirichlet phase is attained: `Wxi t = −1` for some `t ∈ (14, 15)`
(the kernel-checked zero `XirSignChange.xir_zero_14_15`). -/
theorem exists_Dirichlet_phase : ∃ t ∈ Set.Ioo (14 : ℝ) 15, Wxi t = uDir := by
  obtain ⟨t, ht, hz⟩ := XirSignChange.xir_zero_14_15
  exact ⟨t, ht, (cayley_eq_uDir _).2 hz⟩

/-! ## C. `Smat` -/

/-- ORACLE (definition): spectral-theory/WeylFunction.v : Smat.
`XiC(1 − s)/XiC(s)`, `s = ½ + it`. -/
noncomputable def Smat (t : ℝ) : ℂ := XiC (1 - crit t) / XiC (crit t)

/-- ORACLE: spectral-theory/WeylFunction.v : Smat_eq_Sphase. -/
theorem Smat_eq_Sphase (t : ℝ) : Smat t = Sphase t := by
  rw [Smat, Sphase, FE_crit, div_eq_mul_inv]; rfl

/-- ORACLE: spectral-theory/WeylFunction.v : scattering_trivial.
`Bxi t ≠ 0 → Smat t = 1`. -/
theorem scattering_trivial (t : ℝ) (H : Bxi t ≠ 0) : Smat t = 1 := by
  rw [Smat_eq_Sphase]; exact Sphase_unit t H

/-- `Smat t = XiC(s)/XiC(s)` for every `t` (no hypothesis). -/
theorem Smat_from_FE' (t : ℝ) : Smat t = XiC (crit t) / XiC (crit t) := by
  rw [Smat, ← XiC_symmetric]

/-- ORACLE: spectral-theory/WeylFunction.v : Smat_from_FE.
`Smat t = XiC(s)/XiC(s)`; the hypothesis `Bxi t ≠ 0` is unused (`Smat_from_FE'`). -/
theorem Smat_from_FE (t : ℝ) (_H : Bxi t ≠ 0) : Smat t = XiC (crit t) / XiC (crit t) :=
  Smat_from_FE' t

/-- **Finding.** `Smat` is `1` off the zeros of `Ξ` and `0` at them: it is the indicator of
`Ξ(t) ≠ 0`, nothing more. -/
theorem Smat_eq_ite (t : ℝ) : Smat t = if xir t = 0 then 0 else 1 := by
  rw [Smat_from_FE', XiC_crit_eq]
  split_ifs with h
  · simp [h]
  · exact div_self (by exact_mod_cast h)

end TDLean.Spectral.WeylFunction
