/-
  TDLean.Spectral.ExplicitFormulaMainTerm

  ORACLE: spectral-theory/ExplicitFormulaMainTerm.v

  WHAT THE ROCQ FILE PROVES. A contour computation for the shifted Perron kernel
  `K1 y s = y^s/(s − 1)`: integrated around the rectangle
  `c − iT → c + iT → −U + iT → −U − iT → c − iT` (`c > 1`, `U, T > 0`, `y > 0`) it gives
  `2πi·y` (`rect_residue_pole1`). Mechanism: `seg_shift`, `segp_shift` (the shift `w = s − 1`
  is pointwise on the segment parameter), `Cpw_C1_val` (`y^1 = y`), and `edge_shift`
  (`∫_{[P,Q]} K1 y = y·∫_{[P−1,Q−1]} y^w/w`), reducing to `PerronKernel.perron_rect_residue`
  on the rectangle shifted left by `1`. All 5 Rocq results and the definition `K1` are
  ported with their names. (The Rocq `Notation KER0 y` is `PerronPower.Kperron y`.)

  TRANSCRIPTION (`DICTIONARY.md`). `Cpw` is `CexpFull.Cpw`, `Cinv` is `⁻¹`, `Ccont` is
  `CIntegral2.Ccont`, `pathint`, `seg`, `seg'` are `CPathIntegral`'s (no witness argument; the
  Rocq continuity witnesses become hypotheses), `mkC a b` is `⟨a, b⟩`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `K1_eq_cpow`: for `y > 0`, `K1 y s = (y : ℂ) ^ s / (s − 1)`.
  * `rect_residue_pole1_eq_circleIntegral`: the rectangle integral equals
    `∮ z in C(1, R), K1 y z` for every `R > 0` (every real `y`; mathlib's Cauchy integral
    formula `DifferentiableOn.circleIntegral_sub_inv_smul`), and for `y > 0` it is
    `∮ z in C(1, R), (y : ℂ) ^ z / (z − 1)` (`rect_residue_pole1_cpow`).

  FINDINGS. True as stated. The eight continuity witnesses of `rect_residue_pole1` and the two
  of `edge_shift` are unnecessary (`rect_residue_pole1_all`, `edge_shift_all`): the real
  scalar `y` passes through Rocq's componentwise integral unconditionally, and the shifted
  edges avoid `0`. The file computes the residue of `y^s/(s − 1)` only; no `ζ`, `ζ'/ζ` or
  explicit formula appears in any statement (the "main term" reading is the header's).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.CLeibniz
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.ExplicitFormulaMainTerm

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.PerronPower TDLean.Spectral.PerronKernel

/-- ORACLE (definition): spectral-theory/ExplicitFormulaMainTerm.v : K1.
The shifted Perron kernel `y^s · (s − 1)⁻¹`. -/
noncomputable def K1 (y : ℝ) (s : ℂ) : ℂ := Cpw y s * (s - 1)⁻¹

/-- For `y > 0`, `K1 y s = (y : ℂ) ^ s / (s − 1)`. -/
theorem K1_eq_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) : K1 y s = (y : ℂ) ^ s / (s - 1) := by
  rw [K1, Cpw_eq_cpow hy, div_eq_mul_inv]

/-- ORACLE: spectral-theory/ExplicitFormulaMainTerm.v : Cpw_C1_val. `y^1 = y` for `y > 0`. -/
theorem Cpw_C1_val (y : ℝ) (Hy : 0 < y) : Cpw y 1 = (y : ℂ) := by
  rw [Cpw_eq_cpow Hy, cpow_one]

/-- ORACLE: spectral-theory/ExplicitFormulaMainTerm.v : seg_shift. -/
theorem seg_shift (P Q : ℂ) (u : ℝ) : seg P Q u = seg (P - 1) (Q - 1) u + 1 := by
  simp only [seg]; ring

/-- ORACLE: spectral-theory/ExplicitFormulaMainTerm.v : segp_shift. -/
theorem segp_shift (P Q : ℂ) (u : ℝ) : seg' P Q u = seg' (P - 1) (Q - 1) u := by
  simp only [seg']; ring

/-- Rocq's componentwise integral commutes with a real scalar, unconditionally. -/
theorem Cintf_ofReal_mul (y : ℝ) (g : ℝ → ℂ) (a b : ℝ) :
    Cintf (fun u => (y : ℂ) * g u) a b = (y : ℂ) * Cintf g a b := by
  apply Complex.ext <;>
    simp [Cintf, intervalIntegral.integral_const_mul]

/-- The integrand identity behind `edge_shift`. -/
theorem K1_integrand_shift {y : ℝ} (hy : 0 < y) (P Q : ℂ) (u : ℝ) :
    K1 y (seg P Q u) * seg' P Q u
      = (y : ℂ) * (Cpw y (seg (P - 1) (Q - 1) u) * (seg (P - 1) (Q - 1) u)⁻¹
          * seg' (P - 1) (Q - 1) u) := by
  rw [K1, seg_shift P Q u, segp_shift P Q u, add_sub_cancel_right, Cpw_split, Cpw_C1_val y hy]
  ring

/-- `edge_shift` with no continuity witnesses. -/
theorem edge_shift_all (y : ℝ) (P Q : ℂ) (Hy : 0 < y) :
    pathint (seg P Q) (seg' P Q) (K1 y) 0 1
      = (y : ℂ) * pathint (seg (P - 1) (Q - 1)) (seg' (P - 1) (Q - 1)) (Kperron y) 0 1 := by
  unfold pathint
  rw [← Cintf_ofReal_mul]
  congr 1
  funext u
  rw [K1_integrand_shift Hy, Kperron]

/-- ORACLE: spectral-theory/ExplicitFormulaMainTerm.v : edge_shift.
`∫_{[P,Q]} y^s/(s−1) = y · ∫_{[P−1,Q−1]} y^w/w` (`y > 0`). The witnesses are unused
(`edge_shift_all`). -/
theorem edge_shift (y : ℝ) (P Q P' Q' : ℂ)
    (_Hf : Ccont fun u => K1 y (seg P Q u) * seg' P Q u)
    (_Hg : Ccont fun u => Cpw y (seg P' Q' u) * (seg P' Q' u)⁻¹ * seg' P' Q' u)
    (Hy : 0 < y) (HP : P' = P - 1) (HQ : Q' = Q - 1) :
    pathint (seg P Q) (seg' P Q) (K1 y) 0 1
      = (y : ℂ) * pathint (seg P' Q') (seg' P' Q') (fun z => Cpw y z * z⁻¹) 0 1 := by
  subst HP HQ
  exact edge_shift_all y P Q Hy

/-- `rect_residue_pole1` with no continuity witnesses. -/
theorem rect_residue_pole1_all (y c Uu T : ℝ) (Hy : 0 < y) (Hc : 1 < c) (HU : 0 < Uu)
    (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (K1 y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (K1 y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (K1 y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (K1 y) 0 1))
      = ⟨0, 2 * Real.pi * y⟩ := by
  have E : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) - 1 = ⟨a - 1, b⟩ := fun a b => by
    apply Complex.ext <;> simp
  have Eo : ∀ b : ℝ, (⟨-Uu, b⟩ : ℂ) - 1 = ⟨-(Uu + 1), b⟩ := fun b => by
    apply Complex.ext <;> simp; ring
  simp only [edge_shift_all y _ _ Hy, E c, Eo]
  have H := perron_rect_residue_all y (c - 1) (Uu + 1) T (by linarith) (by linarith) HT
  rw [← mul_add, ← mul_add, ← mul_add, H]
  apply Complex.ext <;> simp; ring

/-- ORACLE: spectral-theory/ExplicitFormulaMainTerm.v : rect_residue_pole1.
**`∮_rect y^s/(s−1) = 2πi·y`** over `c − iT → c + iT → −U + iT → −U − iT → c − iT`
(`y > 0`, `c > 1`, `U, T > 0`). The eight witnesses are unused (`rect_residue_pole1_all`). -/
theorem rect_residue_pole1 (y c Uu T : ℝ) (Hy : 0 < y) (Hc : 1 < c) (HU : 0 < Uu)
    (HT : 0 < T)
    (_Hf1 : Ccont fun u => K1 y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (_Hf2 : Ccont fun u => K1 y (seg ⟨c, T⟩ ⟨-Uu, T⟩ u) * seg' ⟨c, T⟩ ⟨-Uu, T⟩ u)
    (_Hf3 : Ccont fun u => K1 y (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u) * seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)
    (_Hf4 : Ccont fun u => K1 y (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u) * seg' ⟨-Uu, -T⟩ ⟨c, -T⟩ u)
    (_Hg1 : Ccont fun u => Cpw y (seg ⟨c - 1, -T⟩ ⟨c - 1, T⟩ u)
      * (seg ⟨c - 1, -T⟩ ⟨c - 1, T⟩ u)⁻¹ * seg' ⟨c - 1, -T⟩ ⟨c - 1, T⟩ u)
    (_Hg2 : Ccont fun u => Cpw y (seg ⟨c - 1, T⟩ ⟨-(Uu + 1), T⟩ u)
      * (seg ⟨c - 1, T⟩ ⟨-(Uu + 1), T⟩ u)⁻¹ * seg' ⟨c - 1, T⟩ ⟨-(Uu + 1), T⟩ u)
    (_Hg3 : Ccont fun u => Cpw y (seg ⟨-(Uu + 1), T⟩ ⟨-(Uu + 1), -T⟩ u)
      * (seg ⟨-(Uu + 1), T⟩ ⟨-(Uu + 1), -T⟩ u)⁻¹ * seg' ⟨-(Uu + 1), T⟩ ⟨-(Uu + 1), -T⟩ u)
    (_Hg4 : Ccont fun u => Cpw y (seg ⟨-(Uu + 1), -T⟩ ⟨c - 1, -T⟩ u)
      * (seg ⟨-(Uu + 1), -T⟩ ⟨c - 1, -T⟩ u)⁻¹ * seg' ⟨-(Uu + 1), -T⟩ ⟨c - 1, -T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (K1 y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (K1 y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (K1 y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (K1 y) 0 1))
      = ⟨0, 2 * Real.pi * y⟩ :=
  rect_residue_pole1_all y c Uu T Hy Hc HU HT

/-! ## Mathlib: the Cauchy integral formula -/

/-- `∮ z in C(1, R), K1 y z = 2πi · y^1` for every real `y`, `R > 0` (mathlib's Cauchy
integral formula applied to the entire function `Cpw y`). -/
theorem circleIntegral_K1 (y : ℝ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(1, R), K1 y z) = 2 * Real.pi * I * Cpw y 1 := by
  have h := (differentiable_Cpw y).differentiableOn.circleIntegral_sub_inv_smul
    (c := 1) (R := R) (w := 1) (Metric.mem_ball_self hR)
  simp only [smul_eq_mul] at h
  rw [← h]
  congr 1
  funext z
  rw [K1, mul_comm]

/-- The rectangle integral of `rect_residue_pole1` equals the circle integral
`∮ z in C(1, R), K1 y z` for every `R > 0`. -/
theorem rect_residue_pole1_eq_circleIntegral (y c Uu T R : ℝ) (Hy : 0 < y) (Hc : 1 < c)
    (HU : 0 < Uu) (HT : 0 < T) (HR : 0 < R) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (K1 y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (K1 y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (K1 y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (K1 y) 0 1))
      = ∮ z in C(1, R), K1 y z := by
  rw [rect_residue_pole1_all y c Uu T Hy Hc HU HT, circleIntegral_K1 y HR, Cpw_C1_val y Hy]
  apply Complex.ext <;> simp

/-- **mathlib form**: for `y > 0`, `c > 1`, `U, T > 0`, the rectangle integral of
`(y : ℂ) ^ s / (s − 1)` is `2πi·y`, and equals `∮ z in C(1, R), (y : ℂ) ^ z / (z − 1)`. -/
theorem rect_residue_pole1_cpow {y : ℝ} (Hy : 0 < y) (c Uu T R : ℝ) (Hc : 1 < c)
    (HU : 0 < Uu) (HT : 0 < T) (HR : 0 < R) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => (y : ℂ) ^ z / (z - 1)) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩)
          (fun z => (y : ℂ) ^ z / (z - 1)) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩)
          (fun z => (y : ℂ) ^ z / (z - 1)) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩)
          (fun z => (y : ℂ) ^ z / (z - 1)) 0 1))
      = 2 * Real.pi * I * y ∧
    (2 * Real.pi * I * y = ∮ z in C(1, R), (y : ℂ) ^ z / (z - 1)) := by
  have hK : (fun z : ℂ => (y : ℂ) ^ z / (z - 1)) = K1 y :=
    funext fun z => (K1_eq_cpow Hy z).symm
  rw [hK, rect_residue_pole1_all y c Uu T Hy Hc HU HT, circleIntegral_K1 y HR,
    Cpw_C1_val y Hy]
  refine ⟨?_, rfl⟩
  apply Complex.ext <;> simp

end TDLean.Spectral.ExplicitFormulaMainTerm
