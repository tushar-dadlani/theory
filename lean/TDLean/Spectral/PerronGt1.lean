/-
  TDLean.Spectral.PerronGt1

  ORACLE: spectral-theory/PerronGt1.v

  WHAT IS PROVED. All 8 Rocq results. The headline `perron_gt1` is the truncated Perron bound
  for `y > 1`, `c > 0`, `T > 0`:
  `‖(1/2π) ∫_{−T}^{T} y^{c+it}/(c+it) dt − 1‖ ≤ 2 y^c/(π T ln y)` (`Vperron`).
  Route (Rocq's): the rectangle residue `∮ y^s/s = 2πi` (`PerronKernel.perron_rect_residue`)
  with the right edge `= i · Vraw` (`PerronVertical.right_edge_Vraw`) gives
  `‖Vperron − 1‖ = ‖top + left + bottom‖/(2π)` (`vperron_error_eq`); the horizontal edges are
  bounded by `PerronEdge.horiz_edge_bound`, the far left edge by `left_edge_bound`
  (`O(T y^{−U}/U)`), and `U → ∞`. Helpers: `mkC_Re_ne0`, `Cmod_mkC0`, `edge_yss_cont`,
  `Cmod_Ci`, `Rle_epsilon`.

  TRANSCRIPTION. `C` is `ℂ`, `mkC a b` is `⟨a, b⟩`, `Ci` is `I`, `Cmod` is `‖·‖`, `Cpw` is
  `CexpFull.Cpw` (`= cpow` for `y > 0`), `Rpower`, `ln` are Rocq's (`CoqReals`; `= rpow`, `log`
  for `y > 0`), `PI` is `Real.pi`, `pathint`, `seg`, `seg'` are `CPathIntegral`'s, `Ccont` is
  `CIntegral2.Ccont`, `Vperron`, `Vraw` are `PerronVertical`'s.

  MATHLIB IDENTIFICATIONS / SHARP FORMS (beyond Rocq).
  * `perron_gt1_sharp`: the classical constant, `‖Vperron − 1‖ ≤ y^c/(π T ln y)` — half the
    Rocq bound (whose `2` comes from the Re/Im factor in `Cintf_ML` and `horiz_edge_bound`).
  * `perron_gt1_cpow`: the same over mathlib,
    `‖(2π)⁻¹ ∫ t in −T..T, y^(c+ti)/(c+ti) − 1‖ ≤ y^c/(π T log y)` (`cpow`, `rpow`, `log`).
  * `left_edge_bound_sharp`: `‖∫_{−U+iT}^{−U−iT} y^s/s ds‖ ≤ 2T y^{−U}/U` (any real `y`).
  * `vperron_error_eq_all`: `Vperron − 1 = (2π)⁻¹ · i · E` exactly, under the residue relation.

  FINDINGS. All true as stated, none vacuous. The Rocq constant `2` is twice the classical one
  (`perron_gt1_sharp`). In `perron_gt1`, the hypothesis `Hc : c ≠ 0` is implied by `0 < c`;
  the continuity witness `HfF` of `left_edge_bound` is unnecessary (it always holds).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PerronVertical
import TDLean.Spectral.PerronEdge
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.CTruncCauchy

namespace TDLean.Spectral.PerronGt1

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.RectWinding
  TDLean.Spectral.PerronVertical

/-- ORACLE: spectral-theory/PerronGt1.v : mkC_Re_ne0. -/
theorem mkC_Re_ne0 (a b : ℝ) (Ha : a ≠ 0) : (⟨a, b⟩ : ℂ) ≠ 0 := fun h =>
  Ha (by simpa using congrArg Complex.re h)

/-- ORACLE: spectral-theory/PerronGt1.v : Cmod_mkC0. -/
theorem Cmod_mkC0 (z : ℝ) : ‖(⟨0, z⟩ : ℂ)‖ = |z| := by
  have : (⟨0, z⟩ : ℂ) = (z : ℂ) * I := by apply Complex.ext <;> simp
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- ORACLE: spectral-theory/PerronGt1.v : edge_yss_cont.
The kernel `y^s/s` along an edge that avoids `0` is continuous. -/
theorem edge_yss_cont (y : ℝ) (P Q : ℂ) (H0 : ∀ u, seg P Q u ≠ 0) :
    Ccont fun u => Cpw y (seg P Q u) * (seg P Q u)⁻¹ * seg' P Q u :=
  PerronKernel.Ccont_Kperron_edge y P Q H0

/-! ## The far left edge -/

/-- **Sharp left-edge bound** (constant `1`, no witness, any real `y`):
`‖∫_{−U+iT}^{−U−iT} y^s/s ds‖ ≤ 2T y^{−U}/U` for `U > 0`, `T ≥ 0`. -/
theorem left_edge_bound_sharp (y U T : ℝ) (HU : 0 < U) (HT : 0 ≤ T) :
    ‖pathint (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ 2 * T * Rpower y (-U) / U := by
  rw [pathint_eq (edge_yss_cont y _ _ fun u => vseg_ne (-U) T (-T) u (by linarith))]
  have h := pathint_ML_sharp (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩)
    (fun z => Cpw y z * z⁻¹) 0 1 (2 * T * Rpower y (-U) / U) zero_le_one (fun u _ _ => by
      simp only
      rw [segv, segv', norm_mul, norm_mul, Cpw_mod, norm_inv, Cmod_mkC0]
      have hge : U ≤ ‖(⟨-U, Ld T (-T) u⟩ : ℂ)‖ := by
        have := Complex.abs_re_le_norm (⟨-U, Ld T (-T) u⟩ : ℂ)
        simp only [abs_neg, abs_of_pos HU] at this
        exact this
      have hR : 0 ≤ Rpower y (-U) := (Real.exp_pos _).le
      have habs : |-T - T| = 2 * T := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      calc Rpower y (-U) * ‖(⟨-U, Ld T (-T) u⟩ : ℂ)‖⁻¹ * (2 * T)
          ≤ Rpower y (-U) * U⁻¹ * (2 * T) := by gcongr
        _ = 2 * T * Rpower y (-U) / U := by ring)
  simpa using h

/-- ORACLE: spectral-theory/PerronGt1.v : left_edge_bound.
`‖∫_{−U+iT}^{−U−iT} y^s/s ds‖ ≤ 2 (2T y^{−U}/U)` (sharp: `left_edge_bound_sharp`). -/
theorem left_edge_bound (y U T : ℝ) (_Hy1 : 1 < y) (HU : 0 < U) (HT : 0 < T)
    (_HfF : Ccont fun u => Cpw y (seg ⟨-U, T⟩ ⟨-U, -T⟩ u) * (seg ⟨-U, T⟩ ⟨-U, -T⟩ u)⁻¹
      * seg' ⟨-U, T⟩ ⟨-U, -T⟩ u) :
    ‖pathint (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ 2 * (2 * T * Rpower y (-U) / U) := by
  have h := left_edge_bound_sharp y U T HU HT.le
  have h0 := (norm_nonneg _).trans h
  linarith

/-! ## The residue algebra -/

/-- ORACLE: spectral-theory/PerronGt1.v : Cmod_Ci. -/
theorem Cmod_Ci : ‖I‖ = 1 := Complex.norm_I

/-- ORACLE: spectral-theory/PerronGt1.v : Rle_epsilon. -/
theorem Rle_epsilon (a b : ℝ) (H : ∀ eps, 0 < eps → a ≤ b + eps) : a ≤ b :=
  le_of_forall_pos_le_add H

/-- Under the residue relation `i · Vraw + E = 2πi`: `Vperron − 1 = (2π)⁻¹ · i · E`. -/
theorem vperron_error_eq_all (y c T : ℝ) (Hc : c ≠ 0) (E : ℂ)
    (Hres : I * Vraw y c T Hc + E = ⟨0, 2 * Real.pi⟩) :
    Vperron y c T Hc - 1 = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (I * E) := by
  have hmk : (⟨0, 2 * Real.pi⟩ : ℂ) = 2 * Real.pi * I := by apply Complex.ext <;> simp
  rw [hmk] at Hres
  have hV : Vraw y c T Hc = 2 * Real.pi + I * E := by
    linear_combination (-I) * Hres + (Vraw y c T Hc - 2 * Real.pi) * I_sq
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Vperron, hV]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/PerronGt1.v : vperron_error_eq.
From the residue relation, `‖Vperron − 1‖ = (2π)⁻¹ ‖E‖`. -/
theorem vperron_error_eq (y c T : ℝ) (Hc : c ≠ 0) (E : ℂ)
    (Hres : I * Vraw y c T Hc + E = ⟨0, 2 * Real.pi⟩) :
    ‖Vperron y c T Hc - 1‖ = (2 * Real.pi)⁻¹ * ‖E‖ := by
  rw [vperron_error_eq_all y c T Hc E Hres, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-! ## The truncated Perron bound -/

theorem Rpower_pos (y a : ℝ) : 0 < Rpower y a := Real.exp_pos _

theorem Rpower_lt (y p q : ℝ) (Hy1 : 1 < y) (h : p < q) : Rpower y p < Rpower y q := by
  have hln : 0 < ln y := by rw [ln_of_pos (by linarith)]; exact Real.log_pos Hy1
  unfold Rpower
  exact Real.exp_lt_exp.2 (by nlinarith)

/-- For every `U > 0`: `‖Vperron − 1‖ ≤ y^c/(π T ln y) + T y^{−U}/(π U)`. -/
theorem perron_error_le_U (y c T U : ℝ) (Hy1 : 1 < y) (Hcpos : 0 < c) (HT : 0 < T)
    (HU : 0 < U) (Hc : c ≠ 0) :
    ‖Vperron y c T Hc - 1‖
      ≤ Rpower y c / (Real.pi * T * ln y) + T * Rpower y (-U) / (Real.pi * U) := by
  have hln : 0 < ln y := by rw [ln_of_pos (by linarith)]; exact Real.log_pos Hy1
  have hpi := Real.pi_pos
  have hres := PerronKernel.perron_rect_residue_all y c U T Hcpos HU HT
  have hK : PerronPower.Kperron y = fun z => Cpw y z * z⁻¹ := rfl
  rw [hK, right_edge_Vraw_all y c T Hc, ← add_assoc] at hres
  set Etop := pathint (seg ⟨c, T⟩ ⟨-U, T⟩) (seg' ⟨c, T⟩ ⟨-U, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
  set Eleft := pathint (seg ⟨-U, T⟩ ⟨-U, -T⟩) (seg' ⟨-U, T⟩ ⟨-U, -T⟩)
    (fun z => Cpw y z * z⁻¹) 0 1
  set Ebot := pathint (seg ⟨-U, -T⟩ ⟨c, -T⟩) (seg' ⟨-U, -T⟩ ⟨c, -T⟩)
    (fun z => Cpw y z * z⁻¹) 0 1
  have hres' : I * Vraw y c T Hc + (Etop + (Eleft + Ebot)) = ⟨0, 2 * Real.pi⟩ := by
    rw [← hres]; ring
  rw [vperron_error_eq y c T Hc _ hres']
  have hlt : Rpower y (-U) < Rpower y c := Rpower_lt y (-U) c Hy1 (by linarith)
  have hpu := Rpower_pos y (-U)
  have htop : ‖Etop‖ ≤ Rpower y c / (T * ln y) := by
    refine (PerronEdge.horiz_edge_bound_sharp y c (-U) T Hy1 HT.ne').trans ?_
    rw [abs_of_neg (by linarith), abs_of_pos HT]
    gcongr; linarith
  have hbot : ‖Ebot‖ ≤ Rpower y c / (T * ln y) := by
    refine (PerronEdge.horiz_edge_bound_sharp y (-U) c (-T) Hy1 (by linarith)).trans ?_
    rw [abs_of_pos (by linarith), abs_neg, abs_of_pos HT]
    gcongr; linarith
  have hleft : ‖Eleft‖ ≤ 2 * T * Rpower y (-U) / U := left_edge_bound_sharp y U T HU HT.le
  have htri : ‖Etop + (Eleft + Ebot)‖ ≤ ‖Etop‖ + ‖Eleft‖ + ‖Ebot‖ := by
    have := norm_add_le Etop (Eleft + Ebot)
    have := norm_add_le Eleft Ebot
    linarith
  calc (2 * Real.pi)⁻¹ * ‖Etop + (Eleft + Ebot)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (Rpower y c / (T * ln y)) + 2 * T * Rpower y (-U) / U) := by
        gcongr; linarith
    _ = Rpower y c / (Real.pi * T * ln y) + T * Rpower y (-U) / (Real.pi * U) := by
        field_simp

/-- **The truncated Perron bound, sharp constant**: for `y > 1`, `c, T > 0`,
`‖Vperron y c T − 1‖ ≤ y^c/(π T ln y)` (half the Rocq bound). -/
theorem perron_gt1_sharp (y c T : ℝ) (Hy1 : 1 < y) (Hcpos : 0 < c) (HT : 0 < T)
    (Hc : c ≠ 0) :
    ‖Vperron y c T Hc - 1‖ ≤ Rpower y c / (Real.pi * T * ln y) := by
  have hln : 0 < ln y := by rw [ln_of_pos (by linarith)]; exact Real.log_pos Hy1
  -- the left-edge term `T y^{−U}/(π U) ≤ T y^{−U}/π → 0` as `U → ∞`
  have hlim : Tendsto (fun U : ℝ => Rpower y c / (Real.pi * T * ln y)
      + T * Rpower y (-U) / Real.pi) atTop (𝓝 (Rpower y c / (Real.pi * T * ln y))) := by
    have h0 : Tendsto (fun U : ℝ => Rpower y (-U)) atTop (𝓝 0) := by
      unfold Rpower
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hln)
      refine this.congr fun U => ?_
      simp [neg_mul]
    have := ((h0.const_mul T).div_const Real.pi).const_add (Rpower y c / (Real.pi * T * ln y))
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
  refine (perron_error_le_U y c T U Hy1 Hcpos HT (by linarith) Hc).trans ?_
  have hpu := Rpower_pos y (-U)
  have hpi := Real.pi_pos
  gcongr
  nlinarith

/-- ORACLE: spectral-theory/PerronGt1.v : perron_gt1.
**The truncated Perron bound** (`y > 1`, `c, T > 0`): `‖Vperron y c T − 1‖ ≤ 2 y^c/(π T ln y)`,
`Vperron = (1/2π) ∫_{−T}^{T} y^{c+it}/(c+it) dt` (sharp constant: `perron_gt1_sharp`). -/
theorem perron_gt1 (y c T : ℝ) (Hy1 : 1 < y) (Hcpos : 0 < c) (HT : 0 < T) (Hc : c ≠ 0) :
    ‖Vperron y c T Hc - 1‖ ≤ 2 * Rpower y c / (Real.pi * T * ln y) := by
  have hln : 0 < ln y := by rw [ln_of_pos (by linarith)]; exact Real.log_pos Hy1
  have h := perron_gt1_sharp y c T Hy1 Hcpos HT Hc
  have : 0 ≤ Rpower y c / (Real.pi * T * ln y) := by
    have := Rpower_pos y c; have := Real.pi_pos; positivity
  rw [mul_div_assoc]
  linarith

/-- **mathlib form**: for `y > 1`, `c, T > 0`,
`‖(2π)⁻¹ ∫ t in −T..T, y^(c+ti)/(c+ti) dt − 1‖ ≤ y^c/(π T log y)` (`cpow`, `rpow`). -/
theorem perron_gt1_cpow {y : ℝ} (Hy1 : 1 < y) {c T : ℝ} (Hcpos : 0 < c) (HT : 0 < T) :
    ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in -T..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)) - 1‖
      ≤ y ^ c / (Real.pi * T * Real.log y) := by
  have hy : 0 < y := by linarith
  have h := perron_gt1_sharp y c T Hy1 Hcpos HT Hcpos.ne'
  rwa [Vperron, Vraw_eq_integral hy, Rpower_eq_rpow hy, ln_of_pos hy] at h

end TDLean.Spectral.PerronGt1
