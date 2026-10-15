/-
  TDLean.Spectral.PerronEdge

  ORACLE: spectral-theory/PerronEdge.v

  WHAT THE ROCQ FILE PROVES. The horizontal-edge estimate of the Perron rectangle.
  * `Rpower_Ld_deriv`: `d/du y^{p + u(q − p)} = ln y · y^{Ld p q u} · (q − p)`;
  * `int_kRpower_Ld`: `∫₀¹ k y^{Ld p q u} du = k (y^q − y^p)/((q − p) ln y)` (FTC);
  * helpers `mkC_Im_ne0` (`b ≠ 0 → a + bi ≠ 0`), `Ccont_Cmod` (`‖f‖` continuous),
    `Rpower_diff_sign` (`(q − p)(y^q − y^p) ≥ 0` for `y > 1`);
  * `horiz_edge_bound`: for `y > 1`, `b ≠ 0`, the integral of `y^s/s` along the horizontal
    segment `p + bi → q + bi` has modulus `≤ 2 |y^q − y^p|/(|b| ln y)`.
  All 6 Rocq results are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Rpower`, `ln`, `derivable_pt_lim`, `continuity_pt` are
  `CoqReals`'; `Cpw` is `CexpFull.Cpw`, `Cmod` is `‖·‖`, `Cinv` is `⁻¹`, `mkC a b` is `⟨a, b⟩`;
  `pathint`, `seg`, `seg'` are `CPathIntegral`'s (no witness: the Rocq continuity witness
  `HfF` becomes an unused hypothesis); `RiemannInt pr` is `RiemannInt.RiemannInt` (any
  witness), which is the interval integral (`RiemannInt.RiemannInt_eq`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `int_kRpower_Ld_rpow`: `∫ u in 0..1, k · y^(p + u(q − p)) = k (y^q − y^p)/((q − p) log y)`
    (real `rpow`, `y > 0`, `y ≠ 1`, `q ≠ p`).
  * `horiz_edge_bound_cpow`: `‖∫ x in p..q, y^(x + bi)/(x + bi)‖ ≤ |y^q − y^p|/(|b| log y)`
    for `y > 1`, `b ≠ 0` (complex `cpow`, interval integral; sharp constant `1`).

  FINDINGS. All true. The factor `2` of `horiz_edge_bound` is the Re/Im artifact of
  `Cintf_mod_le2`: `horiz_edge_bound_sharp` has factor `1`. Unnecessary hypotheses:
  `0 < y` in `Rpower_Ld_deriv` (Rocq's `ln y = 0` for `y ≤ 0`, so the identity holds for every
  real `y`: `Rpower_Ld_hasDerivAt_all`); `0 < y` in `int_kRpower_Ld` (implied by `ln y ≠ 0`);
  `q ≠ p` and the witness `HfF` in `horiz_edge_bound` (`q = p` gives `0 ≤ 0`). `1 < y` is
  needed in `Rpower_diff_sign` (for `0 < y < 1` the sign flips). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CexpFull
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RectWinding
import TDLean.Spectral.PerronBound
import TDLean.Spectral.PerronKernel

namespace TDLean.Spectral.PerronEdge

open Complex Set Filter TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.RectWinding

/-! ## The exponent along a horizontal edge -/

/-- `d/du y^{Ld p q u} = ln y · y^{Ld p q x} · (q − p)` for **every** real `y`
(Rocq's `Rpower y t = exp (t ln y)`, with `ln y = 0` for `y ≤ 0`). -/
theorem Rpower_Ld_hasDerivAt_all (y p q x : ℝ) :
    HasDerivAt (fun u => Rpower y (Ld p q u)) (ln y * Rpower y (Ld p q x) * (q - p)) x := by
  have h := ((Ld_deriv p q x).mul_const (ln y)).exp
  convert h using 1
  simp only [Rpower]; ring

/-- ORACLE: spectral-theory/PerronEdge.v : Rpower_Ld_deriv.
`d/du y^{p + u(q − p)} = ln y · y^{Ld p q x} · (q − p)` (`0 < y` is unused). -/
theorem Rpower_Ld_deriv (y p q x : ℝ) (_Hy : 0 < y) :
    derivable_pt_lim (fun u => Rpower y (Ld p q u)) x (ln y * Rpower y (Ld p q x) * (q - p)) :=
  (derivable_pt_lim_iff _ _ _).2 (Rpower_Ld_hasDerivAt_all y p q x)

theorem continuous_Rpower_Ld (y p q : ℝ) : Continuous fun u => Rpower y (Ld p q u) :=
  continuous_iff_continuousAt.2 fun x => (Rpower_Ld_hasDerivAt_all y p q x).continuousAt

/-- The interval-integral form of `int_kRpower_Ld` (no witness). -/
theorem int_kRpower_Ld_integral (y p q k : ℝ) (Hln : ln y ≠ 0) (Hpq : q - p ≠ 0) :
    ∫ u in (0 : ℝ)..1, k * Rpower y (Ld p q u)
      = k * ((Rpower y q - Rpower y p) / ((q - p) * ln y)) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun u => k / ((q - p) * ln y) * Rpower y (Ld p q u)) (k * Rpower y (Ld p q x)) x := by
    intro x _
    have := (Rpower_Ld_hasDerivAt_all y p q x).const_mul (k / ((q - p) * ln y))
    convert this using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_Rpower_Ld y p q)).intervalIntegrable _ _)]
  simp only [Ld_0, Ld_1]; ring

/-- ORACLE: spectral-theory/PerronEdge.v : int_kRpower_Ld.
`∫₀¹ k y^{Ld p q u} du = k (y^q − y^p)/((q − p) ln y)`, for any integrability witness
(`0 < y` is implied by `ln y ≠ 0`). -/
theorem int_kRpower_Ld (y p q k : ℝ) (_Hy : 0 < y) (Hln : ln y ≠ 0) (Hpq : q - p ≠ 0)
    (pr : TDLean.Spectral.RiemannInt.Riemann_integrable (fun u => k * Rpower y (Ld p q u)) 0 1) :
    TDLean.Spectral.RiemannInt.RiemannInt pr
      = k * ((Rpower y q - Rpower y p) / ((q - p) * ln y)) := by
  rw [TDLean.Spectral.RiemannInt.RiemannInt_eq]
  exact int_kRpower_Ld_integral y p q k Hln Hpq

/-- `int_kRpower_Ld` over mathlib's `rpow` and `log`. -/
theorem int_kRpower_Ld_rpow {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (p q k : ℝ) (Hpq : q ≠ p) :
    ∫ u in (0 : ℝ)..1, k * y ^ (p + u * (q - p))
      = k * ((y ^ q - y ^ p) / ((q - p) * Real.log y)) := by
  have hln : ln y ≠ 0 := by
    rw [ln_of_pos hy]; exact Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have h := int_kRpower_Ld_integral y p q k hln (sub_ne_zero.2 Hpq)
  simp only [Rpower_eq_rpow hy, ln_of_pos hy, Ld] at h
  exact h

/-! ## Small helpers -/

/-- ORACLE: spectral-theory/PerronEdge.v : mkC_Im_ne0. -/
theorem mkC_Im_ne0 (a b : ℝ) (Hb : b ≠ 0) : (⟨a, b⟩ : ℂ) ≠ 0 := fun h =>
  Hb (by simpa using congrArg Complex.im h)

/-- ORACLE: spectral-theory/PerronEdge.v : Ccont_Cmod. -/
theorem Ccont_Cmod (f : ℝ → ℂ) (Hf : Ccont f) (x : ℝ) : continuity_pt (fun u => ‖f u‖) x :=
  (continuity_pt_iff _ _).2 ((Ccont_iff f).1 Hf).norm.continuousAt

theorem Rpower_mono (y p q : ℝ) (Hy1 : 1 < y) (h : p ≤ q) : Rpower y p ≤ Rpower y q := by
  have hln : 0 < ln y := by rw [ln_of_pos (by linarith)]; exact Real.log_pos Hy1
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h hln.le)

/-- ORACLE: spectral-theory/PerronEdge.v : Rpower_diff_sign.
`(q − p)(y^q − y^p) ≥ 0` for `y > 1`. -/
theorem Rpower_diff_sign (y p q : ℝ) (Hy1 : 1 < y) :
    0 ≤ (q - p) * (Rpower y q - Rpower y p) := by
  rcases le_total p q with h | h
  · exact mul_nonneg (by linarith) (by linarith [Rpower_mono y p q Hy1 h])
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Rpower_mono y q p Hy1 h])

/-- `1 < y` is needed in `Rpower_diff_sign`: at `y = 1/2`, `p = 0`, `q = 1` it fails. -/
theorem Rpower_diff_sign_fails_half :
    ¬ 0 ≤ ((1 : ℝ) - 0) * (Rpower (1 / 2) 1 - Rpower (1 / 2) 0) := by
  rw [Rpower_eq_rpow (by norm_num), Rpower_eq_rpow (by norm_num)]
  norm_num

/-! ## The horizontal-edge bound -/

/-- **Sharp horizontal-edge bound** (constant `1`, no `q ≠ p`, no witness):
`‖∫_{p+bi}^{q+bi} y^s/s ds‖ ≤ |y^q − y^p|/(|b| ln y)` for `y > 1`, `b ≠ 0`. -/
theorem horiz_edge_bound_sharp (y p q b : ℝ) (Hy1 : 1 < y) (Hb : b ≠ 0) :
    ‖pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ |Rpower y q - Rpower y p| / (|b| * ln y) := by
  have hy : 0 < y := by linarith
  have hln : 0 < ln y := by rw [ln_of_pos hy]; exact Real.log_pos Hy1
  have hb : 0 < |b| := abs_pos.2 Hb
  have hcont : Ccont fun u => (fun z => Cpw y z * z⁻¹) (seg ⟨p, b⟩ ⟨q, b⟩ u)
      * seg' ⟨p, b⟩ ⟨q, b⟩ u :=
    PerronKernel.Ccont_Kperron_edge y _ _ fun u => hseg_ne p q b u Hb
  rw [pathint_eq hcont]
  by_cases hpq : q = p
  · subst hpq; simp [seg']
  set g : ℝ → ℝ := fun u => |q - p| / |b| * Rpower y (Ld p q u) with hg_def
  have hg : Continuous g := continuous_const.mul (continuous_Rpower_Ld y p q)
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
  calc _ ≤ ∫ u in (0 : ℝ)..1, g u :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun u _ => hpt u) (hg.intervalIntegrable _ _)
    _ = |q - p| / |b| * ((Rpower y q - Rpower y p) / ((q - p) * ln y)) :=
        int_kRpower_Ld_integral y p q _ hln.ne' hpq'
    _ = |Rpower y q - Rpower y p| / (|b| * ln y) := by
        rcases lt_or_gt_of_ne hpq with h | h
        · rw [abs_of_neg (by linarith : q - p < 0),
            abs_of_nonpos (a := Rpower y q - Rpower y p)
              (by linarith [Rpower_mono y q p Hy1 h.le])]
          field_simp
        · rw [abs_of_pos (by linarith : 0 < q - p),
            abs_of_nonneg (a := Rpower y q - Rpower y p)
              (by linarith [Rpower_mono y p q Hy1 h.le])]
          field_simp

/-- ORACLE: spectral-theory/PerronEdge.v : horiz_edge_bound.
For `y > 1`, `b ≠ 0`: `‖∫_{p+bi}^{q+bi} y^s/s ds‖ ≤ 2 |y^q − y^p|/(|b| ln y)`.
(`q ≠ p` and `HfF` are unused; the sharp constant is `1`: `horiz_edge_bound_sharp`.) -/
theorem horiz_edge_bound (y p q b : ℝ) (Hy1 : 1 < y) (Hb : b ≠ 0) (_Hpq : q ≠ p)
    (_HfF : Ccont fun u => Cpw y (seg ⟨p, b⟩ ⟨q, b⟩ u) * (seg ⟨p, b⟩ ⟨q, b⟩ u)⁻¹
      * seg' ⟨p, b⟩ ⟨q, b⟩ u) :
    ‖pathint (seg ⟨p, b⟩ ⟨q, b⟩) (seg' ⟨p, b⟩ ⟨q, b⟩) (fun z => Cpw y z * z⁻¹) 0 1‖
      ≤ 2 * (|Rpower y q - Rpower y p| / (|b| * ln y)) := by
  have h := horiz_edge_bound_sharp y p q b Hy1 Hb
  have hln : 0 < ln y := by rw [ln_of_pos (by linarith)]; exact Real.log_pos Hy1
  have : 0 ≤ |Rpower y q - Rpower y p| / (|b| * ln y) := by positivity
  linarith

/-- **mathlib form**: for `y > 1`, `b ≠ 0`,
`‖∫ x in p..q, y^(x + bi)/(x + bi)‖ ≤ |y^q − y^p|/(|b| log y)` (`cpow`, `rpow`). -/
theorem horiz_edge_bound_cpow {y : ℝ} (Hy1 : 1 < y) (p q b : ℝ) (Hb : b ≠ 0) :
    ‖∫ x in p..q, (y : ℂ) ^ ((x : ℂ) + b * I) / ((x : ℂ) + b * I)‖
      ≤ |y ^ q - y ^ p| / (|b| * Real.log y) := by
  have hy : 0 < y := by linarith
  have hK : (fun z : ℂ => (y : ℂ) ^ z / z) = fun z => Cpw y z * z⁻¹ :=
    funext fun z => by rw [Cpw_eq_cpow hy, div_eq_mul_inv]
  have hcont : Continuous fun u => (fun z : ℂ => (y : ℂ) ^ z / z) (seg ⟨p, b⟩ ⟨q, b⟩ u) := by
    rw [hK]
    exact ((PerronPower.differentiable_Cpw y).continuous.comp (Ccont_seg _ _)).mul
      ((Ccont_seg _ _).inv₀ fun u => hseg_ne p q b u Hb)
  have e := hseg_eq_integral (fun z : ℂ => (y : ℂ) ^ z / z) p q b hcont
  simp only at e
  rw [← e, hK]
  have h := horiz_edge_bound_sharp y p q b Hy1 Hb
  rwa [Rpower_eq_rpow hy, Rpower_eq_rpow hy, ln_of_pos hy] at h

end TDLean.Spectral.PerronEdge
