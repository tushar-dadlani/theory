/-
  TDLean.Spectral.PerronLt1

  ORACLE: spectral-theory/PerronLt1.v

  WHAT IS PROVED. All 8 Rocq results. The headline `perron_lt1` is the truncated Perron bound
  for `0 < y < 1`, `c, T > 0`:
  `‖(1/2π) ∫_{−T}^{T} y^{c+it}/(c+it) dt‖ ≤ 2 y^c/(π T (−ln y))` (`Vperron`).
  Route (Rocq's): close the contour to the RIGHT. The right rectangle
  `c − iT → c + iT → U + iT → U − iT → c − iT` (`c < U`) encloses no pole:
  `∮ dz/z = 0` (`rect_winding_right`, the arctangent identity on both sides), the removable
  part `∮ (y^s − 1)/s = 0` over any quadrilateral (`phi_ext_quad`), so `∮ y^s/s = 0`
  (`right_rect_residue`). Then `‖Vperron‖ = ‖E‖/(2π)` (`vperron_error_eq0`), the horizontal
  edges are bounded by `horiz_edge_bound_gen` (any `y > 0`, `y ≠ 1`, `|ln y|` form; sign lemma
  `Rpower_diff_sign_gen`), the far edge by `far_edge_bound` (`O(T y^U/U)`), and `U → ∞`.

  TRANSCRIPTION. As in `PerronGt1`: `C` is `ℂ`, `mkC a b` is `⟨a, b⟩`, `Ci` is `I`, `Cmod` is
  `‖·‖`, `Cpw` is `CexpFull.Cpw` (`= cpow` for `y > 0`), `Rpower`, `ln` are `CoqReals`' (`= rpow`,
  `log` for `y > 0`), `pathint`, `seg`, `seg'` are `CPathIntegral`'s, `Ccont` is `CIntegral2`'s,
  `phi_ext` is `PerronRemovable`'s, `Vperron`, `Vraw` are `PerronVertical`'s.

  MATHLIB IDENTIFICATIONS / SHARP FORMS (beyond Rocq).
  * `perron_lt1_sharp`: `‖Vperron‖ ≤ y^c/(π T (−ln y))`, half the Rocq bound;
    `perron_lt1_cpow`: the same over mathlib (`cpow`, `rpow`, `log`), the classical
    `y < 1` case of Perron's formula (Davenport ch. 17), mirror of `PerronGt1.perron_gt1_cpow`;
    `perron_lt1_tendsto`: hence `(2π)⁻¹ ∫_{−T}^{T} y^{c+it}/(c+it) dt → 0` as `T → ∞`.
  * `right_rect_boundary_cpow`: `right_rect_residue` in the boundary form of mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (Cauchy for rectangles).
  * `horiz_edge_bound_gen_cpow`, `far_edge_bound_sharp`, `vperron_error_eq0_all`.

  FINDINGS. All true as stated, none vacuous. The Rocq constant `2` in `perron_lt1`,
  `horiz_edge_bound_gen`, `far_edge_bound` is twice the sharp one (Re/Im artifact).
  Unnecessary hypotheses: `c < U` in `rect_winding_right`/`right_rect_residue` (any `c, U > 0`:
  the `_all` forms), `0 < y` there and in `phi_ext_quad`, `Rpower_diff_sign_gen` (Rocq's
  `ln y = 0` for `y ≤ 0`), `0 < y` and `q ≠ p` in `horiz_edge_bound_gen`, `0 < y` in
  `far_edge_bound`, all continuity witnesses (they always hold), and `Hc : c ≠ 0` in
  `perron_lt1` (implied by `0 < c`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PerronGt1
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CWinding

namespace TDLean.Spectral.PerronLt1

open Complex Filter Topology Set TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.RectWinding
  TDLean.Spectral.PerronVertical TDLean.Spectral.PerronRemovable

/-! ## `∮ dz/z = 0` over the right rectangle -/

/-- `rect_winding_right` for every `c, U > 0` (no `c < U`), no witnesses. -/
theorem rect_winding_right_all (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨U, T⟩) (seg' ⟨c, T⟩ ⟨U, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩) (fun z => z⁻¹) 0 1
      + pathint (seg ⟨U, -T⟩ ⟨c, -T⟩) (seg' ⟨U, -T⟩ ⟨c, -T⟩) (fun z => z⁻¹) 0 1)) = 0 := by
  rw [vseg_winding c (-T) T Hc.ne', hseg_winding c U T HT.ne',
    vseg_winding U T (-T) HU.ne', hseg_winding U c (-T) (by linarith)]
  have h1 := atan_compl (T / c) (div_pos HT Hc)
  have h2 := atan_compl (T / U) (div_pos HT HU)
  rw [inv_div] at h1 h2
  apply Complex.ext
  · simp only [add_re, zero_re]; ring_nf
  · simp only [add_im, zero_im, neg_div, div_neg, Real.arctan_neg]
    linarith

/-- ORACLE: spectral-theory/PerronLt1.v : rect_winding_right.
`∮ dz/z = 0` over the right rectangle `c − iT → c + iT → U + iT → U − iT → c − iT`
(`0 < c < U`, `T > 0`; no pole inside). Witnesses and `c < U` unused:
`rect_winding_right_all`. -/
theorem rect_winding_right (c U T : ℝ) (Hc : 0 < c) (HU : c < U) (HT : 0 < T)
    (_Hf1 : Ccont fun u => (seg ⟨c, -T⟩ ⟨c, T⟩ u)⁻¹ * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (_Hf2 : Ccont fun u => (seg ⟨c, T⟩ ⟨U, T⟩ u)⁻¹ * seg' ⟨c, T⟩ ⟨U, T⟩ u)
    (_Hf3 : Ccont fun u => (seg ⟨U, T⟩ ⟨U, -T⟩ u)⁻¹ * seg' ⟨U, T⟩ ⟨U, -T⟩ u)
    (_Hf4 : Ccont fun u => (seg ⟨U, -T⟩ ⟨c, -T⟩ u)⁻¹ * seg' ⟨U, -T⟩ ⟨c, -T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨U, T⟩) (seg' ⟨c, T⟩ ⟨U, T⟩) (fun z => z⁻¹) 0 1
      + (pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩) (fun z => z⁻¹) 0 1
      + pathint (seg ⟨U, -T⟩ ⟨c, -T⟩) (seg' ⟨U, -T⟩ ⟨c, -T⟩) (fun z => z⁻¹) 0 1)) = 0 :=
  rect_winding_right_all c U T Hc (by linarith) HT

/-! ## The removable part over any quadrilateral -/

/-- Each `phi_ext` edge integral telescopes, every real `y` (`PerronRemovable.HH_all'`). -/
theorem phi_ext_edge_all (y : ℝ) (P Q : ℂ) :
    pathint (seg P Q) (seg' P Q) (phi_ext y) 0 1 = PE y Q - PE y P := by
  rw [CPathFTC.pathint_FTC_pathint (PE y) (phi_ext y) (seg P Q) (seg' P Q)
    ((Ccont_iff _).1 (Ccont_edge y P Q)) 0 1 zero_le_one
    (fun s _ _ => HH_all' y (seg P Q s)) (fun s _ _ => CTruncCauchy.chord_Re_deriv P Q s)
    (fun s _ _ => CTruncCauchy.chord_Im_deriv P Q s), seg_1, seg_0]

/-- `phi_ext_quad` for every real `y`, with no witnesses. -/
theorem phi_ext_quad_all (y : ℝ) (P1 P2 P3 P4 : ℂ) :
    pathint (seg P1 P2) (seg' P1 P2) (phi_ext y) 0 1
      + (pathint (seg P2 P3) (seg' P2 P3) (phi_ext y) 0 1
      + (pathint (seg P3 P4) (seg' P3 P4) (phi_ext y) 0 1
      + pathint (seg P4 P1) (seg' P4 P1) (phi_ext y) 0 1)) = 0 := by
  rw [phi_ext_edge_all, phi_ext_edge_all, phi_ext_edge_all, phi_ext_edge_all]
  ring

/-- ORACLE: spectral-theory/PerronLt1.v : phi_ext_quad.
The removable part `(y^s − 1)/s` integrates to `0` over any closed quadrilateral
(`0 < y` and the witnesses unused: `phi_ext_quad_all`). -/
theorem phi_ext_quad (y : ℝ) (Hy : 0 < y) (P1 P2 P3 P4 : ℂ)
    (Hf12 : Ccont fun u => phi_ext y (seg P1 P2 u) * seg' P1 P2 u)
    (Hf23 : Ccont fun u => phi_ext y (seg P2 P3 u) * seg' P2 P3 u)
    (Hf34 : Ccont fun u => phi_ext y (seg P3 P4 u) * seg' P3 P4 u)
    (Hf41 : Ccont fun u => phi_ext y (seg P4 P1 u) * seg' P4 P1 u) :
    pathint (seg P1 P2) (seg' P1 P2) (phi_ext y) 0 1
      + (pathint (seg P2 P3) (seg' P2 P3) (phi_ext y) 0 1
      + (pathint (seg P3 P4) (seg' P3 P4) (phi_ext y) 0 1
      + pathint (seg P4 P1) (seg' P4 P1) (phi_ext y) 0 1)) = 0 := by
  rw [Iedge y Hy P1 P2 Hf12, Iedge y Hy P2 P3 Hf23, Iedge y Hy P3 P4 Hf34,
    Iedge y Hy P4 P1 Hf41]
  ring

/-! ## `∮ y^s/s = 0` over the right rectangle -/

/-- `right_rect_residue` for every real `y` and `c, U > 0`, with no witnesses. -/
theorem right_rect_residue_all (y c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨U, T⟩) (seg' ⟨c, T⟩ ⟨U, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + (pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + pathint (seg ⟨U, -T⟩ ⟨c, -T⟩) (seg' ⟨U, -T⟩ ⟨c, -T⟩)
          (fun z => Cpw y z * z⁻¹) 0 1)) = 0 := by
  rw [show (fun z : ℂ => Cpw y z * z⁻¹) = PerronPower.Kperron y from rfl,
    PerronKernel.edge_split_all y _ _ fun u => PerronKernel.seg_ne0_v c (-T) T u Hc.ne',
    PerronKernel.edge_split_all y _ _ fun u => PerronKernel.seg_ne0_h c U T u HT.ne',
    PerronKernel.edge_split_all y _ _ fun u => PerronKernel.seg_ne0_v U T (-T) u HU.ne',
    PerronKernel.edge_split_all y _ _ fun u => PerronKernel.seg_ne0_h U c (-T) u
      (by linarith)]
  have h1 := phi_ext_quad_all y ⟨c, -T⟩ ⟨c, T⟩ ⟨U, T⟩ ⟨U, -T⟩
  have h2 := rect_winding_right_all c U T Hc HU HT
  linear_combination h1 + h2

/-- ORACLE: spectral-theory/PerronLt1.v : right_rect_residue.
**`∮ y^s/s = 0` over the right rectangle** (`0 < c < U`, `T > 0`: no pole enclosed).
(`0 < y`, `c < U` and the witnesses are unused: `right_rect_residue_all`.) -/
theorem right_rect_residue (y c U T : ℝ) (_Hy : 0 < y) (Hc : 0 < c) (HU : c < U) (HT : 0 < T)
    (_HfF1 : Ccont fun u => Cpw y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * (seg ⟨c, -T⟩ ⟨c, T⟩ u)⁻¹
      * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (_HfF2 : Ccont fun u => Cpw y (seg ⟨c, T⟩ ⟨U, T⟩ u) * (seg ⟨c, T⟩ ⟨U, T⟩ u)⁻¹
      * seg' ⟨c, T⟩ ⟨U, T⟩ u)
    (_HfF3 : Ccont fun u => Cpw y (seg ⟨U, T⟩ ⟨U, -T⟩ u) * (seg ⟨U, T⟩ ⟨U, -T⟩ u)⁻¹
      * seg' ⟨U, T⟩ ⟨U, -T⟩ u)
    (_HfF4 : Ccont fun u => Cpw y (seg ⟨U, -T⟩ ⟨c, -T⟩ u) * (seg ⟨U, -T⟩ ⟨c, -T⟩ u)⁻¹
      * seg' ⟨U, -T⟩ ⟨c, -T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨U, T⟩) (seg' ⟨c, T⟩ ⟨U, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + (pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + pathint (seg ⟨U, -T⟩ ⟨c, -T⟩) (seg' ⟨U, -T⟩ ⟨c, -T⟩)
          (fun z => Cpw y z * z⁻¹) 0 1)) = 0 :=
  right_rect_residue_all y c U T Hc (by linarith) HT

/-- **mathlib boundary form** (Cauchy for rectangles,
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`): for `y > 0` and `c, U > 0`, the
boundary integral of `y^s/s` over the rectangle with corners `z = c − iT`, `w = U + iT` is `0`. -/
theorem right_rect_boundary_cpow {y : ℝ} (hy : 0 < y) (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U) :
    let z : ℂ := ⟨c, -T⟩
    let w : ℂ := ⟨U, T⟩
    (∫ x : ℝ in z.re..w.re, (y : ℂ) ^ ((x : ℂ) + z.im * I) / ((x : ℂ) + z.im * I))
      - (∫ x : ℝ in z.re..w.re, (y : ℂ) ^ ((x : ℂ) + w.im * I) / ((x : ℂ) + w.im * I))
      + I • (∫ t : ℝ in z.im..w.im, (y : ℂ) ^ ((w.re : ℂ) + t * I) / ((w.re : ℂ) + t * I))
      - I • (∫ t : ℝ in z.im..w.im, (y : ℂ) ^ ((z.re : ℂ) + t * I) / ((z.re : ℂ) + t * I))
      = 0 := by
  intro z w
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun s : ℂ => (y : ℂ) ^ s / s) z w (fun s hs => by
      have hre : s.re ∈ uIcc z.re w.re := (mem_reProdIm.1 hs).1
      have hpos : 0 < s.re := by
        rcases mem_uIcc.1 hre with h | h <;> simp only [z, w] at h <;> linarith [h.1]
      have hs0 : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos
      exact ((differentiableAt_id.const_cpow
        (Or.inl (ofReal_ne_zero.2 hy.ne'))).div differentiableAt_id hs0).differentiableWithinAt)
  simpa using key

/-! ## The horizontal and far edges -/

/-- `Rpower_diff_sign_gen` for every real `y`: `0 ≤ ln y · (q − p)(y^q − y^p)`. -/
theorem Rpower_diff_sign_all (y p q : ℝ) :
    0 ≤ ln y * ((q - p) * (Rpower y q - Rpower y p)) := by
  have key : ∀ a b : ℝ, 0 ≤ (a - b) * (Real.exp a - Real.exp b) := fun a b => by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Real.exp_le_exp.2 h])
    · exact mul_nonneg (by linarith) (by linarith [Real.exp_le_exp.2 h])
  have := key (q * ln y) (p * ln y)
  unfold Rpower
  linarith [show ln y * ((q - p) * (Real.exp (q * ln y) - Real.exp (p * ln y)))
    = (q * ln y - p * ln y) * (Real.exp (q * ln y) - Real.exp (p * ln y)) by ring]

/-- ORACLE: spectral-theory/PerronLt1.v : Rpower_diff_sign_gen.
`0 ≤ ln y · ((q − p)(y^q − y^p))` (`0 < y` unused: `Rpower_diff_sign_all`). -/
theorem Rpower_diff_sign_gen (y p q : ℝ) (_Hy : 0 < y) :
    0 ≤ ln y * ((q - p) * (Rpower y q - Rpower y p)) :=
  Rpower_diff_sign_all y p q

/-- **Sharp horizontal-edge bound**, any `y` with `ln y ≠ 0` (constant `1`, no `q ≠ p`):
`‖∫_{p+bi}^{q+bi} y^s/s ds‖ ≤ |y^q − y^p|/(|b| |ln y|)`. -/
theorem horiz_edge_bound_gen_sharp (y p q b : ℝ) (Hlne : ln y ≠ 0) (Hb : b ≠ 0) :
    ‖pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ |Rpower y q - Rpower y p| / (|b| * |ln y|) := by
  have hb : 0 < |b| := abs_pos.2 Hb
  have hL : 0 < |ln y| := abs_pos.2 Hlne
  have hcont : Ccont fun u => (fun z => Cpw y z * z⁻¹) (seg ⟨p, b⟩ ⟨q, b⟩ u)
      * seg' ⟨p, b⟩ ⟨q, b⟩ u :=
    PerronKernel.Ccont_Kperron_edge y _ _ fun u => hseg_ne p q b u Hb
  rw [pathint_eq hcont]
  by_cases hpq : q = p
  · subst hpq; simp [seg']
  set g : ℝ → ℝ := fun u => |q - p| / |b| * Rpower y (Ld p q u) with hg_def
  have hg : Continuous g := continuous_const.mul (PerronEdge.continuous_Rpower_Ld y p q)
  have hpt : ∀ u, ‖(fun z => Cpw y z * z⁻¹) (seg ⟨p, b⟩ ⟨q, b⟩ u)
      * seg' ⟨p, b⟩ ⟨q, b⟩ u‖ ≤ g u := by
    intro u
    simp only
    rw [segh, segh', norm_mul, norm_mul, Cpw_mod, norm_inv]
    have h1 : |b| ≤ ‖(⟨Ld p q u, b⟩ : ℂ)‖ := Complex.abs_im_le_norm (⟨Ld p q u, b⟩ : ℂ)
    have h2 : ‖(⟨q - p, 0⟩ : ℂ)‖ = |q - p| := by
      have : (⟨q - p, 0⟩ : ℂ) = ((q - p : ℝ) : ℂ) := rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [h2, hg_def]
    have hR : 0 ≤ Rpower y (Ld p q u) := (Real.exp_pos _).le
    calc Rpower y (Ld p q u) * ‖(⟨Ld p q u, b⟩ : ℂ)‖⁻¹ * |q - p|
        ≤ Rpower y (Ld p q u) * |b|⁻¹ * |q - p| := by gcongr
      _ = |q - p| / |b| * Rpower y (Ld p q u) := by ring
  have hpq' : q - p ≠ 0 := sub_ne_zero.2 hpq
  have hqp : 0 < |q - p| := abs_pos.2 hpq'
  have hs : (q - p) * ln y ≠ 0 := mul_ne_zero hpq' Hlne
  have hsD : 0 ≤ (Rpower y q - Rpower y p) / ((q - p) * ln y) := by
    have h := Rpower_diff_sign_all y p q
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact div_nonneg_of_nonpos (by nlinarith) hlt.le
    · exact div_nonneg (by nlinarith) hgt.le
  calc _ ≤ ∫ u in (0 : ℝ)..1, g u :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun u _ => hpt u) (hg.intervalIntegrable _ _)
    _ = |q - p| / |b| * ((Rpower y q - Rpower y p) / ((q - p) * ln y)) :=
        PerronEdge.int_kRpower_Ld_integral y p q _ Hlne hpq'
    _ = |q - p| / |b| * |(Rpower y q - Rpower y p) / ((q - p) * ln y)| := by
        rw [abs_of_nonneg hsD]
    _ = |Rpower y q - Rpower y p| / (|b| * |ln y|) := by
        rw [abs_div, abs_mul]
        field_simp

/-- ORACLE: spectral-theory/PerronLt1.v : horiz_edge_bound_gen.
For `y > 0`, `ln y ≠ 0`, `b ≠ 0`: `‖∫_{p+bi}^{q+bi} y^s/s ds‖ ≤ 2 |y^q − y^p|/(|b| |ln y|)`
(sharp constant `1`, no `q ≠ p`, no witness: `horiz_edge_bound_gen_sharp`). -/
theorem horiz_edge_bound_gen (y p q b : ℝ) (_Hy : 0 < y) (Hlne : ln y ≠ 0) (Hb : b ≠ 0)
    (_Hpq : q ≠ p)
    (_HfF : Ccont fun u => Cpw y (seg ⟨p, b⟩ ⟨q, b⟩ u) * (seg ⟨p, b⟩ ⟨q, b⟩ u)⁻¹
      * seg' ⟨p, b⟩ ⟨q, b⟩ u) :
    ‖pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ 2 * (|Rpower y q - Rpower y p| / (|b| * |ln y|)) := by
  have h := horiz_edge_bound_gen_sharp y p q b Hlne Hb
  have h0 := (norm_nonneg _).trans h
  linarith

/-- **mathlib form**: for `y > 0`, `y ≠ 1`, `b ≠ 0`,
`‖∫ x in p..q, y^(x + bi)/(x + bi)‖ ≤ |y^q − y^p|/(|b| |log y|)` (`cpow`, `rpow`). -/
theorem horiz_edge_bound_gen_cpow {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (p q b : ℝ) (Hb : b ≠ 0) :
    ‖∫ x in p..q, (y : ℂ) ^ ((x : ℂ) + b * I) / ((x : ℂ) + b * I)‖
      ≤ |y ^ q - y ^ p| / (|b| * |Real.log y|) := by
  have hK : (fun z : ℂ => (y : ℂ) ^ z / z) = fun z => Cpw y z * z⁻¹ :=
    funext fun z => by rw [Cpw_eq_cpow hy, div_eq_mul_inv]
  have hcont : Continuous fun u => (fun z : ℂ => (y : ℂ) ^ z / z) (seg ⟨p, b⟩ ⟨q, b⟩ u) := by
    rw [hK]
    exact ((PerronPower.differentiable_Cpw y).continuous.comp (Ccont_seg _ _)).mul
      ((Ccont_seg _ _).inv₀ fun u => hseg_ne p q b u Hb)
  have e := hseg_eq_integral (fun z : ℂ => (y : ℂ) ^ z / z) p q b hcont
  simp only at e
  rw [← e, hK]
  have hln : ln y ≠ 0 := by
    rw [ln_of_pos hy]; exact Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have h := horiz_edge_bound_gen_sharp y p q b hln Hb
  rwa [Rpower_eq_rpow hy, Rpower_eq_rpow hy, ln_of_pos hy] at h

/-- **Sharp far-edge bound** (constant `1`, any real `y`, `T ≥ 0`, no witness):
`‖∫_{U+iT}^{U−iT} y^s/s ds‖ ≤ 2T y^U/U` for `U > 0`. -/
theorem far_edge_bound_sharp (y U T : ℝ) (HU : 0 < U) (HT : 0 ≤ T) :
    ‖pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ 2 * T * Rpower y U / U := by
  rw [pathint_eq (PerronGt1.edge_yss_cont y _ _ fun u => vseg_ne U T (-T) u HU.ne')]
  have h := pathint_ML_sharp (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩)
    (fun z => Cpw y z * z⁻¹) 0 1 (2 * T * Rpower y U / U) zero_le_one (fun u _ _ => by
      simp only
      rw [segv, segv', norm_mul, norm_mul, Cpw_mod, norm_inv, PerronGt1.Cmod_mkC0]
      have hge : U ≤ ‖(⟨U, Ld T (-T) u⟩ : ℂ)‖ := by
        have := Complex.abs_re_le_norm (⟨U, Ld T (-T) u⟩ : ℂ)
        simp only [abs_of_pos HU] at this
        exact this
      have hR : 0 ≤ Rpower y U := (Real.exp_pos _).le
      have habs : |-T - T| = 2 * T := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      calc Rpower y U * ‖(⟨U, Ld T (-T) u⟩ : ℂ)‖⁻¹ * (2 * T)
          ≤ Rpower y U * U⁻¹ * (2 * T) := by gcongr
        _ = 2 * T * Rpower y U / U := by ring)
  simpa using h

/-- ORACLE: spectral-theory/PerronLt1.v : far_edge_bound.
`‖∫_{U+iT}^{U−iT} y^s/s ds‖ ≤ 2 (2T y^U/U)` (sharp: `far_edge_bound_sharp`). -/
theorem far_edge_bound (y U T : ℝ) (_Hy : 0 < y) (HU : 0 < U) (HT : 0 < T)
    (_HfF : Ccont fun u => Cpw y (seg ⟨U, T⟩ ⟨U, -T⟩ u) * (seg ⟨U, T⟩ ⟨U, -T⟩ u)⁻¹
      * seg' ⟨U, T⟩ ⟨U, -T⟩ u) :
    ‖pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ 2 * (2 * T * Rpower y U / U) := by
  have h := far_edge_bound_sharp y U T HU HT.le
  have h0 := (norm_nonneg _).trans h
  linarith

/-! ## The residue-free algebra -/

/-- Under `i · Vraw + E = 0`: `Vperron = (2π)⁻¹ · i · E`, exactly. -/
theorem vperron_error_eq0_all (y c T : ℝ) (Hc : c ≠ 0) (E : ℂ)
    (Hres : I * Vraw y c T Hc + E = 0) :
    Vperron y c T Hc = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (I * E) := by
  have hV : Vraw y c T Hc = I * E := by
    linear_combination (-I) * Hres + Vraw y c T Hc * I_sq
  rw [Vperron, hV]

/-- ORACLE: spectral-theory/PerronLt1.v : vperron_error_eq0.
From `i · Vraw + E = 0` (no pole): `‖Vperron‖ = (2π)⁻¹ ‖E‖`. -/
theorem vperron_error_eq0 (y c T : ℝ) (Hc : c ≠ 0) (E : ℂ)
    (Hres : I * Vraw y c T Hc + E = 0) :
    ‖Vperron y c T Hc‖ = (2 * Real.pi)⁻¹ * ‖E‖ := by
  rw [vperron_error_eq0_all y c T Hc E Hres, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-! ## The truncated Perron bound for `0 < y < 1` -/

theorem ln_neg (y : ℝ) (Hy0 : 0 < y) (Hy1 : y < 1) : ln y < 0 := by
  rw [ln_of_pos Hy0]; exact Real.log_neg Hy0 Hy1

/-- For every `U > c`: `‖Vperron‖ ≤ y^c/(π T (−ln y)) + T y^U/(π U)`. -/
theorem perron_lt1_error_le_U (y c T U : ℝ) (Hy0 : 0 < y) (Hy1 : y < 1) (Hcpos : 0 < c)
    (HT : 0 < T) (HcU : c < U) (Hc : c ≠ 0) :
    ‖Vperron y c T Hc‖
      ≤ Rpower y c / (Real.pi * T * (-ln y)) + T * Rpower y U / (Real.pi * U) := by
  have hln := ln_neg y Hy0 Hy1
  have hpi := Real.pi_pos
  have HU : 0 < U := by linarith
  have hres := right_rect_residue_all y c U T Hcpos HU HT
  rw [right_edge_Vraw_all y c T Hc] at hres
  set Etop := pathint (seg ⟨c, T⟩ ⟨U, T⟩) (seg' ⟨c, T⟩ ⟨U, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
  set Efar := pathint (seg ⟨U, T⟩ ⟨U, -T⟩) (seg' ⟨U, T⟩ ⟨U, -T⟩)
    (fun z => Cpw y z * z⁻¹) 0 1
  set Ebot := pathint (seg ⟨U, -T⟩ ⟨c, -T⟩) (seg' ⟨U, -T⟩ ⟨c, -T⟩)
    (fun z => Cpw y z * z⁻¹) 0 1
  rw [vperron_error_eq0 y c T Hc _ hres]
  have hlt : Rpower y U < Rpower y c := by
    unfold Rpower; exact Real.exp_lt_exp.2 (by nlinarith)
  have hpu : 0 < Rpower y U := Real.exp_pos _
  have hTL : 0 < T * -ln y := by nlinarith
  have htop : ‖Etop‖ ≤ Rpower y c / (T * -ln y) := by
    refine (horiz_edge_bound_gen_sharp y c U T hln.ne HT.ne').trans ?_
    rw [abs_of_neg (by linarith), abs_of_pos HT, abs_of_neg hln,
      div_le_div_iff_of_pos_right hTL]
    linarith
  have hbot : ‖Ebot‖ ≤ Rpower y c / (T * -ln y) := by
    refine (horiz_edge_bound_gen_sharp y U c (-T) hln.ne (by linarith)).trans ?_
    rw [abs_of_pos (by linarith), abs_neg, abs_of_pos HT, abs_of_neg hln,
      div_le_div_iff_of_pos_right hTL]
    linarith
  have hfar : ‖Efar‖ ≤ 2 * T * Rpower y U / U := far_edge_bound_sharp y U T HU HT.le
  have htri : ‖Etop + (Efar + Ebot)‖ ≤ ‖Etop‖ + ‖Efar‖ + ‖Ebot‖ := by
    have := norm_add_le Etop (Efar + Ebot)
    have := norm_add_le Efar Ebot
    linarith
  calc (2 * Real.pi)⁻¹ * ‖Etop + (Efar + Ebot)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (Rpower y c / (T * -ln y)) + 2 * T * Rpower y U / U) := by
        gcongr; linarith
    _ = Rpower y c / (Real.pi * T * (-ln y)) + T * Rpower y U / (Real.pi * U) := by
        field_simp

/-- **The truncated Perron bound for `0 < y < 1`, sharp constant**:
`‖Vperron y c T‖ ≤ y^c/(π T (−ln y))` (half the Rocq bound). -/
theorem perron_lt1_sharp (y c T : ℝ) (Hy0 : 0 < y) (Hy1 : y < 1) (Hcpos : 0 < c) (HT : 0 < T)
    (Hc : c ≠ 0) :
    ‖Vperron y c T Hc‖ ≤ Rpower y c / (Real.pi * T * (-ln y)) := by
  have hln := ln_neg y Hy0 Hy1
  have hpi := Real.pi_pos
  have hlim : Tendsto (fun U : ℝ => Rpower y c / (Real.pi * T * (-ln y))
      + T * Rpower y U / Real.pi) atTop (𝓝 (Rpower y c / (Real.pi * T * (-ln y)))) := by
    have h0 : Tendsto (fun U : ℝ => Rpower y U) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (neg_pos.2 hln))
      refine this.congr fun U => ?_
      simp [Rpower, mul_neg]
    have := ((h0.const_mul T).div_const Real.pi).const_add
      (Rpower y c / (Real.pi * T * (-ln y)))
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with U hU
  have hU1 : 1 ≤ U := le_trans (le_max_right _ _) hU
  have hcU : c < U := by linarith [le_max_left (c + 1) 1]
  refine (perron_lt1_error_le_U y c T U Hy0 Hy1 Hcpos HT hcU Hc).trans ?_
  have hpu : 0 < Rpower y U := Real.exp_pos _
  gcongr
  nlinarith

/-- ORACLE: spectral-theory/PerronLt1.v : perron_lt1.
**The truncated Perron bound** (`0 < y < 1`, `c, T > 0`):
`‖Vperron y c T‖ ≤ 2 y^c/(π T (−ln y))`, `Vperron = (1/2π) ∫_{−T}^{T} y^{c+it}/(c+it) dt`
(sharp constant: `perron_lt1_sharp`). -/
theorem perron_lt1 (y c T : ℝ) (Hy0 : 0 < y) (Hy1 : y < 1) (Hcpos : 0 < c) (HT : 0 < T)
    (Hc : c ≠ 0) :
    ‖Vperron y c T Hc‖ ≤ 2 * Rpower y c / (Real.pi * T * (-ln y)) := by
  have hln := ln_neg y Hy0 Hy1
  have h := perron_lt1_sharp y c T Hy0 Hy1 Hcpos HT Hc
  have : 0 ≤ Rpower y c / (Real.pi * T * (-ln y)) := by
    have := PerronGt1.Rpower_pos y c; have := Real.pi_pos
    have : 0 < -ln y := by linarith
    positivity
  rw [mul_div_assoc]
  linarith

/-- **mathlib form**: for `0 < y < 1`, `c, T > 0`,
`‖(2π)⁻¹ ∫ t in −T..T, y^(c+ti)/(c+ti) dt‖ ≤ y^c/(π T (−log y))` (`cpow`, `rpow`). -/
theorem perron_lt1_cpow {y : ℝ} (Hy0 : 0 < y) (Hy1 : y < 1) {c T : ℝ} (Hcpos : 0 < c)
    (HT : 0 < T) :
    ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in -T..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))‖
      ≤ y ^ c / (Real.pi * T * (-Real.log y)) := by
  have h := perron_lt1_sharp y c T Hy0 Hy1 Hcpos HT Hcpos.ne'
  rwa [Vperron, Vraw_eq_integral Hy0, Rpower_eq_rpow Hy0, ln_of_pos Hy0] at h

/-- **Perron's discontinuous integral, `y < 1` side**: for `0 < y < 1`, `c > 0`,
`(2π)⁻¹ ∫_{−T}^{T} y^{c+it}/(c+it) dt → 0` as `T → ∞`. -/
theorem perron_lt1_tendsto {y : ℝ} (Hy0 : 0 < y) (Hy1 : y < 1) {c : ℝ} (Hcpos : 0 < c) :
    Tendsto (fun T : ℝ => (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in -T..T, (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I))) atTop (𝓝 0) := by
  have hlog : 0 < -Real.log y := neg_pos.2 (Real.log_neg Hy0 Hy1)
  have hpi := Real.pi_pos
  have hlim : Tendsto (fun T : ℝ => y ^ c / (Real.pi * T * (-Real.log y))) atTop (𝓝 0) := by
    have h := (tendsto_id.atTop_mul_const (mul_pos hpi hlog))
    have h2 := tendsto_const_nhds (x := y ^ c) |>.div_atTop h
    refine h2.congr fun T => ?_
    simp only [id]; ring_nf
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact perron_lt1_cpow Hy0 Hy1 Hcpos hT

end TDLean.Spectral.PerronLt1
