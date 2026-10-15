/-
  TDLean.Spectral.DilationBoundary

  ORACLE: spectral-theory/DilationBoundary.v

  WHAT THE ROCQ FILE PROVES. Facts about the function `Bxi t = XiC (½ + it)` (Riemann's
  `Ξ(t)` as a complex number, `BerryKeatingDilation`) and about the two reflections
  `z ↦ 1 − z`, `z ↦ z̄` at points `crit t = ½ + it`:
  * `Bxi_real` (`Bxi t = xir t`, real), `crit_neg_conj` (`crit (−t) = conj (crit t)`),
    `Bxi_even` (`Bxi (−t) = Bxi t`), `Sphase_unit` (`Bxi(−t)/Bxi(t) = 1` where `Bxi t ≠ 0`);
  * `weight_half_center` (`Re (1 − z) = Re z ↔ Re z = ½`);
  * `boundary_selects_zeros`, `boundary_zeros_real` (`spec Bxi t ↔ XiC (crit t) = 0 ↔
    xir t = 0`), `Bxi_zero_reflect` (`spec Bxi t ↔ spec Bxi (−t)`);
  * `refl_collapse_iff` (`1 − z = z̄ ↔ Re z = ½`), `offaxis_no_collapse`, `FE_crit`
    (`1 − crit t = crit (−t)`), `Sbar_crit_fixed`, `Bxi_no_offaxis_zero`,
    `Bxi_zero_orbit_pair`.
  All 14 Rocq results and the definition `Sphase` are ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Bxi_eq_xi`: `Bxi t = TDLean.FE.xi (½ + t i)`;
  `Bxi_eq_ofReal_xir`, so `Bxi_even` is `CoherenceSingularity.xir_neg`; `Sbar` is
  `TDLean.Zeta.refl` (`CoherenceSingularity.Sbar_eq_refl`); `boundary_spectrum_countable`:
  the set `{t | spec Bxi t}` is countable (`BerryKeatingDilation.countable_critical_zeros`).

  FINDINGS.
  * No operator, boundary condition, dilation, theta self-duality or scattering theory occurs:
    every statement is about the single function `t ↦ ξ(½ + it)` and elementary algebra of
    `1 − z` and `z̄`. Nothing about zeros of `ξ` off the line `Re z = ½` is proved; this is
    not Hilbert–Pólya and not RH.
  * `Bxi_no_offaxis_zero` is misnamed and its hypothesis `spec Bxi t` is unused: it says only
    that `crit t = ½ + it` lies on `Re z = ½` (`Sbar` fixes it, `1 − crit t = conj (crit t)`),
    true for every `t` by definition (`crit_on_axis`). `Bxi` samples `ξ` only on the line, so
    "Bxi has no off-axis zero" carries no information about zeros of `ξ` elsewhere.
  * `weight_half_center` is `SelfDualCenter.self_dual_center`: `Re (1 − z) = Re z ↔
    Re z = ½`; no theta weight is involved.
  * `Sphase_unit` is evenness: `Sphase t = Bxi(t)·Bxi(t)⁻¹`, which is `1` off the zeros and
    `0` at them (`Sphase_eq_ite`, since `0⁻¹ = 0`). `boundary_selects_zeros` is
    `spec_Bxi_zero`, the unfolding of definitions.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaZeroQuadruple
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.SelfDualCenter
import TDLean.Spectral.BerryKeatingDilation

namespace TDLean.Spectral.DilationBoundary

open Complex TDLean.Spectral.RiemannXiEntire TDLean.Spectral.BerryKeatingDilation
open TDLean.Spectral.CoherenceSingularity (crit xir XiC_crit_eq Sbar Sbar_fixed_iff)
open TDLean.Spectral.SelfDualCenter (wrefl)

local notation "cj" => starRingEnd ℂ

/-- ORACLE: spectral-theory/DilationBoundary.v : Bxi_real.
`Bxi t = xir t`: `ξ(½ + it)` is real. -/
theorem Bxi_real (t : ℝ) : Bxi t = (xir t : ℂ) := XiC_crit_eq t

/-- ORACLE: spectral-theory/DilationBoundary.v : crit_neg_conj. `crit (−t) = conj (crit t)`. -/
theorem crit_neg_conj (t : ℝ) : crit (-t) = cj (crit t) := by
  apply Complex.ext <;> simp [crit]

/-- ORACLE: spectral-theory/DilationBoundary.v : Bxi_even. `Bxi (−t) = Bxi t` (`Ξ` is even). -/
theorem Bxi_even (t : ℝ) : Bxi (-t) = Bxi t := by
  unfold Bxi
  rw [crit_neg_conj, ZetaZeroQuadruple.XiC_conj, XiC_crit_eq, Complex.conj_ofReal]

/-- ORACLE: spectral-theory/DilationBoundary.v : Sphase. `Bxi(−t) · Bxi(t)⁻¹`. -/
noncomputable def Sphase (t : ℝ) : ℂ := Bxi (-t) * (Bxi t)⁻¹

/-- ORACLE: spectral-theory/DilationBoundary.v : Sphase_unit.
Where `Bxi t ≠ 0`, `Sphase t = 1` (evenness of `Bxi`). -/
theorem Sphase_unit (t : ℝ) (Ht : Bxi t ≠ 0) : Sphase t = 1 := by
  rw [Sphase, Bxi_even, mul_inv_cancel₀ Ht]

/-- `Sphase` is `1` off the zeros of `Bxi` and `0` at them. -/
theorem Sphase_eq_ite (t : ℝ) : Sphase t = if Bxi t = 0 then 0 else 1 := by
  split_ifs with h
  · rw [Sphase, h, inv_zero, mul_zero]
  · exact Sphase_unit t h

/-- ORACLE: spectral-theory/DilationBoundary.v : weight_half_center.
`Re (1 − z) = Re z ↔ Re z = ½` (elementary; no theta weight is involved). -/
theorem weight_half_center (z : ℂ) : (wrefl 1 z).re = z.re ↔ z.re = 2⁻¹ :=
  SelfDualCenter.self_dual_center z

/-- ORACLE: spectral-theory/DilationBoundary.v : boundary_selects_zeros.
Definitional: `spec Bxi t ↔ XiC (crit t) = 0`. -/
theorem boundary_selects_zeros (t : ℝ) : spec Bxi t ↔ XiC (crit t) = 0 := spec_Bxi_zero t

/-- ORACLE: spectral-theory/DilationBoundary.v : boundary_zeros_real.
`spec Bxi t ↔ Ξ(t) = 0`. -/
theorem boundary_zeros_real (t : ℝ) : spec Bxi t ↔ xir t = 0 := spec_Bxi_xir t

/-- ORACLE: spectral-theory/DilationBoundary.v : refl_collapse_iff. `1 − z = z̄ ↔ Re z = ½`. -/
theorem refl_collapse_iff (z : ℂ) : 1 - z = cj z ↔ z.re = 2⁻¹ := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro h
    apply Complex.ext <;> norm_num [h]

/-- ORACLE: spectral-theory/DilationBoundary.v : offaxis_no_collapse.
Off `Re z = ½`, `1 − z ≠ z̄`. -/
theorem offaxis_no_collapse (z : ℂ) (H : z.re ≠ 2⁻¹) : 1 - z ≠ cj z := fun Hc =>
  H ((refl_collapse_iff z).1 Hc)

/-- ORACLE: spectral-theory/DilationBoundary.v : FE_crit. `1 − crit t = crit (−t)`. -/
theorem FE_crit (t : ℝ) : 1 - crit t = crit (-t) := by
  apply Complex.ext <;> norm_num [crit]

/-- ORACLE: spectral-theory/DilationBoundary.v : Sbar_crit_fixed. `Sbar (crit t) = crit t`. -/
theorem Sbar_crit_fixed (t : ℝ) : Sbar (crit t) = crit t := (Sbar_fixed_iff _).2 rfl

/-- ORACLE: spectral-theory/DilationBoundary.v : Bxi_zero_reflect.
`spec Bxi t ↔ spec Bxi (−t)`. -/
theorem Bxi_zero_reflect (t : ℝ) : spec Bxi t ↔ spec Bxi (-t) := by
  unfold spec; rw [Bxi_even]

/-- The honest content of `Bxi_no_offaxis_zero`, for every `t` (no zero hypothesis):
`crit t` lies on `Re z = ½`. -/
theorem crit_on_axis (t : ℝ) : Sbar (crit t) = crit t ∧ 1 - crit t = cj (crit t) :=
  ⟨Sbar_crit_fixed t, by rw [FE_crit, crit_neg_conj]⟩

/-- ORACLE: spectral-theory/DilationBoundary.v : Bxi_no_offaxis_zero.
Misnamed, hypothesis unused: `crit t` is on `Re z = ½` for every `t` (`crit_on_axis`). Says
nothing about zeros of `ξ` off the line. -/
theorem Bxi_no_offaxis_zero (t : ℝ) (_ : spec Bxi t) :
    Sbar (crit t) = crit t ∧ 1 - crit t = cj (crit t) :=
  crit_on_axis t

/-- ORACLE: spectral-theory/DilationBoundary.v : Bxi_zero_orbit_pair.
A zero `t` of `Bxi` gives zeros `crit t`, `crit (−t)` of `XiC`. -/
theorem Bxi_zero_orbit_pair (t : ℝ) (Ht : spec Bxi t) :
    XiC (crit t) = 0 ∧ XiC (crit (-t)) = 0 := by
  have H0 := (spec_Bxi_zero t).1 Ht
  refine ⟨H0, ?_⟩
  rw [crit_neg_conj, ZetaZeroQuadruple.XiC_conj, H0, map_zero]

/-! ## Identifications -/

/-- `Bxi t = ξ(½ + it)` for the repository's completed `ξ`. -/
theorem Bxi_eq_xi (t : ℝ) : Bxi t = TDLean.FE.xi (1 / 2 + t * I) := by
  rw [Bxi_real, CoherenceSingularity.xir_eq_xi]

/-- `Bxi_even` is the evenness of Riemann's `Ξ = xir`. -/
theorem Bxi_even_xir (t : ℝ) : xir (-t) = xir t := CoherenceSingularity.xir_neg t

/-- The zero set of `Bxi` is countable. -/
theorem boundary_spectrum_countable : {t : ℝ | spec Bxi t}.Countable := by
  have : {t : ℝ | spec Bxi t} = {t : ℝ | xir t = 0} := Set.ext fun t => spec_Bxi_xir t
  rw [this]; exact countable_critical_zeros

end TDLean.Spectral.DilationBoundary
