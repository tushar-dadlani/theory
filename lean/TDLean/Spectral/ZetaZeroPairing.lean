/-
  TDLean.Spectral.ZetaZeroPairing

  ORACLE: spectral-theory/ZetaZeroPairing.v

  WHAT THE ROCQ FILE PROVES. Pure consequences of `XiC z = XiC (1 − z)` and of `Re`:
  * `XiC_zero_reflect`: if `XiC z = 0` then `XiC (1 − z) = 0`;
  * `Re_one_minus`, `zero_pair_straddle`, `zero_pair_symmetric`: `Re (1 − z) = 1 − Re z`,
    so `Re z + Re (1 − z) = 1`, and `Re z = ½ + d → Re (1 − z) = ½ − d` (for ANY `z`, zero
    or not);
  * `reflect_fixed_point`: `1 − z = z → Re z = ½`.
  All 5 Rocq results are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `one_sub_eq_self_iff`: the honest form of `reflect_fixed_point`, `1 − z = z ↔ z = ½`.
  * `XiC_conj`: `XiC (z̄) = conj (XiC z)` (from `TDLean.FE.mellinTail_conj`), the reflection
    the Rocq file says is "not yet built"; hence the zero quadruple `z, 1 − z, z̄, 1 − z̄`
    (`XiC_zero_quadruple`) and invariance of the zero set under `refl z = 1 − z̄`, whose
    fixed-point set is exactly `Re z = ½` (`TDLean.Zeta.refl_fixed_iff`; `XiC_zero_refl`).

  FINDINGS. All true, axiom-clean. `zero_pair_straddle` and `zero_pair_symmetric` do not
  mention zeros at all (they hold for every `z`). Neither reflection, nor both together, says
  anything about whether a zero lies ON the line: they show the zero set is symmetric about
  it. RH is not proved, and nothing here exhibits or locates a zero.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ComplexField
import TDLean.FE.CriticalFormula
import TDLean.Zeta.CriticalLine

namespace TDLean.Spectral.ZetaZeroPairing

open Complex TDLean.Spectral.RiemannXiEntire

/-- ORACLE: spectral-theory/ZetaZeroPairing.v : Re_one_minus. `Re (1 − z) = 1 − Re z`. -/
theorem Re_one_minus (z : ℂ) : (1 - z).re = 1 - z.re := by simp

/-- ORACLE: spectral-theory/ZetaZeroPairing.v : XiC_zero_reflect.
If `XiC z = 0` then `XiC (1 − z) = 0`. -/
theorem XiC_zero_reflect (z : ℂ) (hz : XiC z = 0) : XiC (1 - z) = 0 := by
  rw [← XiC_symmetric z]; exact hz

/-- ORACLE: spectral-theory/ZetaZeroPairing.v : zero_pair_straddle.
`Re z + Re (1 − z) = 1` for every `z` (no zero involved). -/
theorem zero_pair_straddle (z : ℂ) : z.re + (1 - z).re = 1 := by
  rw [Re_one_minus]; ring

/-- ORACLE: spectral-theory/ZetaZeroPairing.v : zero_pair_symmetric.
`Re z = ½ + d → Re (1 − z) = ½ − d` for every `z` (no zero involved). -/
theorem zero_pair_symmetric (z : ℂ) (d : ℝ) (h : z.re = 2⁻¹ + d) : (1 - z).re = 2⁻¹ - d := by
  rw [Re_one_minus, h]; norm_num; ring

/-- ORACLE: spectral-theory/ZetaZeroPairing.v : reflect_fixed_point.
`1 − z = z → Re z = ½`. (Honest form: `one_sub_eq_self_iff`, `1 − z = z ↔ z = ½`.) -/
theorem reflect_fixed_point (z : ℂ) (h : 1 - z = z) : z.re = 2⁻¹ := by
  have h' := congrArg Complex.re h
  rw [Re_one_minus] at h'
  linarith

/-- The fixed point of `z ↦ 1 − z` is exactly `z = ½`. -/
theorem one_sub_eq_self_iff (z : ℂ) : 1 - z = z ↔ z = 1 / 2 := by
  constructor
  · intro h; linear_combination -h / 2
  · rintro rfl; norm_num

/-! ## Beyond Rocq: the conjugate reflection -/

/-- **`XiC (z̄) = conj (XiC z)`.** -/
theorem XiC_conj (z : ℂ) : XiC ((starRingEnd ℂ) z) = (starRingEnd ℂ) (XiC z) := by
  rw [XiC_eq_xi]
  simp only [TDLean.FE.xi, map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat,
    ← TDLean.FE.mellinTail_conj]

/-- If `XiC z = 0` then `XiC (z̄) = 0`. -/
theorem XiC_zero_conj {z : ℂ} (hz : XiC z = 0) : XiC ((starRingEnd ℂ) z) = 0 := by
  rw [XiC_conj, hz, map_zero]

/-- **The zero quadruple**: `XiC z = 0` forces `XiC` to vanish at `1 − z`, `z̄`, `1 − z̄`. -/
theorem XiC_zero_quadruple {z : ℂ} (hz : XiC z = 0) :
    XiC (1 - z) = 0 ∧ XiC ((starRingEnd ℂ) z) = 0 ∧ XiC (1 - (starRingEnd ℂ) z) = 0 :=
  ⟨XiC_zero_reflect z hz, XiC_zero_conj hz, XiC_zero_reflect _ (XiC_zero_conj hz)⟩

/-- The zero set of `XiC` is invariant under `refl z = 1 − z̄`, whose fixed points are exactly
the line `Re z = ½` (`TDLean.Zeta.refl_fixed_iff`). This does not put any zero on the line. -/
theorem XiC_zero_refl {z : ℂ} (hz : XiC z = 0) : XiC (TDLean.Zeta.refl z) = 0 :=
  (XiC_zero_quadruple hz).2.2

end TDLean.Spectral.ZetaZeroPairing
