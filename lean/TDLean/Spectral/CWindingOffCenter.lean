/-
  TDLean.Spectral.CWindingOffCenter

  ORACLE: spectral-theory/CWindingOffCenter.v

  What the Rocq file proves. The off-centre winding integral
    `∫₀^{2π} (arc R u − w)⁻¹ · arc' R u du = 2πi`   for `|w| < R`
  (`winding_offcenter` for `w ≠ 0`, `winding_interior` for every interior `w`), by parameter
  differentiation: slide the pole `w_s = s·w` from `0` to `w`; the `s`-derivative of the
  integrand, `w/(z − w_s)² · z'`, has the primitive `−w/(z − w_s)` on the circle, so its loop
  integral is `0` (`Jg_zero`); a uniform first-order estimate (`wphi_hunif`, from the
  remainder identity `rem_identity`) feeds the repository's Leibniz rule, after clamping the
  parameter into `[−d₀, 1 + d₀]` so the pole stays inside for every real parameter
  (`clamp*`, `phi_safe`, `Hunif_safe`); the mean value theorem makes the winding constant,
  and the centred value is `CWinding.winding_dz_z`. Plus a small `C`-algebra toolkit, the
  reverse triangle inequality, `arc` as a closed `C¹` loop, and continuity of `1/f`.

  mathlib identifications.
  * `arc R = circleMap 0 R`, `arc' R = deriv (circleMap 0 R)`, and the full-turn `pathint`
    is `circleIntegral` (`CPathIntegral.pathint_arc_eq_circleIntegral`). So the headline is
    `∮ z in C(0, R), (z − w)⁻¹ = 2πi` for `‖w‖ < R` (`winding_interior_circleIntegral`),
    proved here by the Rocq route and checked against mathlib's
    `circleIntegral.integral_sub_inv_of_mem_ball` (`winding_interior_mathlib`).
  * The Leibniz step is `CLeibniz.leibniz_hasDerivAt` (its `Unif` is Rocq's `Hunif`), the
    MVT step is `norm_image_sub_le_of_norm_deriv_le_segment_01'` (vector-valued, so no
    split into real and imaginary parts as with Rocq's `MVT_cor2`), the loop step is
    `CPathFTC.pathint_primitive_loop`.
  * The toolkit lemmas (`Cmul_comm`, …, `Cinv_l_mul`) are field identities in `ℂ`;
    `Cmod_rev_triangle` is `norm_sub_norm_le`; `Ccont_inv` is `Continuous.inv₀`;
    `derivable_pt_lim` is `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`).

  Findings. All statements are true as stated. `Cmod_inv`'s hypothesis `a ≠ 0` is not
  needed (mathlib's `norm_inv`; Rocq's `Cinv 0 = 0` as mathlib's). The continuity witness
  `Hf` of `winding_offcenter` / `winding_interior` is not an assumption here: Lean's
  `pathint` carries no witness, and the integrand is continuous (`wphi_cont`). `0 < R` is
  implied by `‖w‖ < R`. `wphi_hunif` holds for every `u`, not only `0 ≤ u ≤ 2π`.
  `denomA_lb` does not use `|w| < R` (without it `ballrad ≤ 0` and the claim is vacuous).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CWinding
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.CPathFTC
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Spectral.CWindingOffCenter

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CWinding TDLean.Spectral.CLeibniz TDLean.Spectral.CPathFTC

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmod_rev_triangle.
    `|a| − |b| ≤ |a − b|` (mathlib `norm_sub_norm_le`). -/
theorem Cmod_rev_triangle (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b

/-! ## The `C`-algebra toolkit: field identities in `ℂ` -/

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_comm. -/
theorem Cmul_comm (a b : ℂ) : a * b = b * a := mul_comm a b

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_assoc. -/
theorem Cmul_assoc (a b c : ℂ) : a * b * c = a * (b * c) := mul_assoc a b c

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_1_l. -/
theorem Cmul_1_l (a : ℂ) : 1 * a = a := one_mul a

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_1_r. -/
theorem Cmul_1_r (a : ℂ) : a * 1 = a := mul_one a

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_minus_r. -/
theorem Cmul_minus_r (a b c : ℂ) : (a - b) * c = a * c - b * c := sub_mul a b c

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_C0_r. -/
theorem Cmul_C0_r (a : ℂ) : a * 0 = 0 := mul_zero a

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cinv_r. -/
theorem Cinv_r (a : ℂ) (ha : a ≠ 0) : a * a⁻¹ = 1 := mul_inv_cancel₀ ha

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_eq0_l. -/
theorem Cmul_eq0_l (a b : ℂ) (ha : a ≠ 0) (hab : a * b = 0) : b = 0 :=
  (mul_eq_zero.1 hab).resolve_left ha

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_cancel_r. -/
theorem Cmul_cancel_r (a b c : ℂ) (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  mul_right_cancel₀ hc h

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_swap. -/
theorem Cmul_swap (a b c : ℂ) : a * (b * c) = b * (a * c) := mul_left_comm a b c

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cinv_l_mul. -/
theorem Cinv_l_mul (a Y : ℂ) (ha : a ≠ 0) : a⁻¹ * (a * Y) = Y := inv_mul_cancel_left₀ ha Y

/-! ## The arc is a closed `C¹` loop -/

/-- ORACLE: spectral-theory/CWindingOffCenter.v : arc_Re_deriv. -/
theorem arc_Re_deriv (r s : ℝ) : HasDerivAt (fun x => (arc r x).re) (arc' r s).re s :=
  ((hasDerivAt_iff_re_im _ _ _).1 (hasDerivAt_arc r s)).1

/-- ORACLE: spectral-theory/CWindingOffCenter.v : arc_Im_deriv. -/
theorem arc_Im_deriv (r s : ℝ) : HasDerivAt (fun x => (arc r x).im) (arc' r s).im s :=
  ((hasDerivAt_iff_re_im _ _ _).1 (hasDerivAt_arc r s)).2

/-- ORACLE: spectral-theory/CWindingOffCenter.v : arc_closed. -/
theorem arc_closed (r : ℝ) : arc r (2 * Real.pi) = arc r 0 := by
  simp [arc]

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Ccont_inv. (`Continuous.inv₀`.) -/
theorem Ccont_inv (f : ℝ → ℂ) (hf : Continuous f) (hne : ∀ u, f u ≠ 0) :
    Continuous fun u => (f u)⁻¹ := hf.inv₀ hne

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmul_self_ne0. -/
theorem Cmul_self_ne0 (a : ℂ) (ha : a ≠ 0) : a * a ≠ 0 := mul_ne_zero ha ha

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Ccont_minus. -/
theorem Ccont_minus (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => f u - g u := hf.sub hg

/-- ORACLE: spectral-theory/CWindingOffCenter.v : rem_identity.
    The second-order remainder of `1/(z − s w)`: for `B − A = w d`,
    `A⁻¹ − B⁻¹ − w (B²)⁻¹ d = w² d² · A⁻¹ (B²)⁻¹`. -/
theorem rem_identity (A B w d : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hrel : B - A = w * d) :
    A⁻¹ - B⁻¹ - w * (B * B)⁻¹ * d = w * w * (d * d) * (A⁻¹ * (B * B)⁻¹) := by
  rw [show w * (B * B)⁻¹ * d = (w * d) * (B * B)⁻¹ by ring,
    show w * w * (d * d) = (w * d) * (w * d) by ring, ← hrel]
  field_simp

/-- ORACLE: spectral-theory/CWindingOffCenter.v : factor_arc. -/
theorem factor_arc (iA iB iBB w a d : ℂ) :
    iA * a - iB * a - w * iBB * a * d = (iA - iB - w * iBB * d) * a := by ring

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmod_C1. -/
theorem Cmod_C1 : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmod_inv. (The hypothesis `a ≠ 0` is not
    needed; see `Cmod_inv'`.) -/
theorem Cmod_inv (a : ℂ) (_ha : a ≠ 0) : ‖a⁻¹‖ = ‖a‖⁻¹ := norm_inv a

/-- `‖a⁻¹‖ = ‖a‖⁻¹` for every `a` (both sides `0` at `0`). -/
theorem Cmod_inv' (a : ℂ) : ‖a⁻¹‖ = ‖a‖⁻¹ := norm_inv a

/-! ## The sliding pole -/

section OffCenterWinding

variable (Rr : ℝ) (w : ℂ)

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wp. The pole `w_s = s w`. -/
def wp (s : ℝ) : ℂ := (s : ℂ) * w

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wphi. The winding integrand. -/
noncomputable def wphi (s u : ℝ) : ℂ := (arc Rr u - wp w s)⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wdphi. Its `s`-derivative. -/
noncomputable def wdphi (s u : ℝ) : ℂ :=
  w * ((arc Rr u - wp w s) * (arc Rr u - wp w s))⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wprim. The primitive `−w/(z − w_s)`. -/
noncomputable def wprim (s : ℝ) (z : ℂ) : ℂ := -w * (z - wp w s)⁻¹

/-- ORACLE: spectral-theory/CWindingOffCenter.v : fder. `z ↦ w/(z − w_s)²`. -/
noncomputable def fder (s : ℝ) (z : ℂ) : ℂ := w * ((z - wp w s) * (z - wp w s))⁻¹

/-- ORACLE: spectral-theory/CWindingOffCenter.v : margin. -/
noncomputable def margin : ℝ := (Rr - ‖w‖) / 2

/-- ORACLE: spectral-theory/CWindingOffCenter.v : ballrad. -/
noncomputable def ballrad : ℝ := (Rr - ‖w‖) / (2 * (‖w‖ + 1))

variable {Rr w}

theorem norm_wp (s : ℝ) : ‖wp w s‖ = |s| * ‖w‖ := by
  rw [wp, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_arc (hR : 0 < Rr) (u : ℝ) : ‖arc Rr u‖ = Rr := by
  rw [arc_eq_circleMap]; exact Cmod_arc Rr u hR.le

theorem norm_arc' (hR : 0 < Rr) (u : ℝ) : ‖arc' Rr u‖ = Rr := by
  rw [arc'_eq_deriv_circleMap]; exact Cmod_arc' Rr u hR.le

theorem continuous_arc (r : ℝ) : Continuous (arc r) := by
  rw [arc_eq_circleMap]; exact Ccont_arc r

theorem continuous_arc' (r : ℝ) : Continuous (arc' r) := by
  rw [arc'_eq_deriv_circleMap]; exact Ccont_arc' r

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wp_mod. -/
theorem wp_mod (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) : ‖wp w s‖ ≤ ‖w‖ := by
  rw [norm_wp, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg w) hs.2

/-- ORACLE: spectral-theory/CWindingOffCenter.v : denom_lb. -/
theorem denom_lb (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s u : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 < Rr - ‖w‖ ∧ Rr - ‖w‖ ≤ ‖arc Rr u - wp w s‖ := by
  refine ⟨by linarith, ?_⟩
  have h1 := Cmod_rev_triangle (arc Rr u) (wp w s)
  rw [norm_arc hR] at h1
  linarith [wp_mod (w := w) s hs]

/-- ORACLE: spectral-theory/CWindingOffCenter.v : denom_ne. -/
theorem denom_ne (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s u : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    arc Rr u - wp w s ≠ 0 := by
  intro hc
  have := (denom_lb hR hw s u hs).2
  rw [hc, norm_zero] at this
  linarith

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wprim_deriv.
    `−w/(z − w_s)` is a primitive of `w/(z − w_s)²` on the circle. -/
theorem wprim_deriv (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s u : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    HasDerivAt (wprim w s) (w * ((arc Rr u - wp w s) * (arc Rr u - wp w s))⁻¹)
      (arc Rr u) := by
  have hD := denom_ne hR hw s u hs
  have h := (((hasDerivAt_id (arc Rr u)).sub_const (wp w s)).inv hD).const_mul (-w)
  convert h using 1
  simp only [id]
  field_simp

/-- ORACLE: spectral-theory/CWindingOffCenter.v : denom_cont. -/
theorem denom_cont (s : ℝ) : Continuous fun u => arc Rr u - wp w s :=
  (continuous_arc Rr).sub continuous_const

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wphi_cont. -/
theorem wphi_cont (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    Continuous fun u => wphi Rr w s u :=
  ((denom_cont s).inv₀ fun u => denom_ne hR hw s u hs).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wdphi_cont. -/
theorem wdphi_cont (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    Continuous fun u => wdphi Rr w s u :=
  (continuous_const.mul (((denom_cont s).mul (denom_cont s)).inv₀ fun u =>
    Cmul_self_ne0 _ (denom_ne hR hw s u hs))).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Jg_zero.
    The loop integral of the derivative integrand vanishes (it has the primitive `wprim`). -/
theorem Jg_zero (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    pathint (arc Rr) (arc' Rr) (fder w s) 0 (2 * Real.pi) = 0 := by
  have hc : Continuous fun u => fder w s (arc Rr u) * arc' Rr u := wdphi_cont hR hw s hs
  rw [pathint_eq ((Ccont_iff _).2 hc)]
  exact pathint_primitive_loop (wprim w s) (fder w s) (arc Rr) (arc' Rr) hc 0 (2 * Real.pi)
    (by positivity) (arc_closed Rr).symm (fun u _ _ => wprim_deriv hR hw s u hs)
    (fun u _ _ => arc_Re_deriv Rr u) (fun u _ _ => arc_Im_deriv Rr u)

/-! ## The uniform first-order estimate -/

/-- ORACLE: spectral-theory/CWindingOffCenter.v : margin_pos. -/
theorem margin_pos (hw : ‖w‖ < Rr) : 0 < margin Rr w := by unfold margin; linarith

/-- ORACLE: spectral-theory/CWindingOffCenter.v : ballrad_pos. -/
theorem ballrad_pos (hw : ‖w‖ < Rr) : 0 < ballrad Rr w := by
  unfold ballrad
  have : 0 < Rr - ‖w‖ := by linarith
  positivity

/-- ORACLE: spectral-theory/CWindingOffCenter.v : denomA_lb.
    For `|s − s₀| < ballrad`, `s₀ ∈ [0,1]`, the pole stays `margin` away from the circle. -/
theorem denomA_lb (hR : 0 < Rr) (_hw : ‖w‖ < Rr) (s s0 u : ℝ) (hs0 : 0 ≤ s0 ∧ s0 ≤ 1)
    (hd : |s - s0| < ballrad Rr w) : margin Rr w ≤ ‖arc Rr u - wp w s‖ := by
  have h1 := Cmod_rev_triangle (arc Rr u) (wp w s)
  rw [norm_arc hR, norm_wp] at h1
  have hW := norm_nonneg w
  have hs : |s| ≤ |s - s0| + 1 := by
    have := abs_sub_abs_le_abs_sub s s0
    rw [abs_of_nonneg hs0.1] at this; linarith
  have h2 : 0 < 2 * (‖w‖ + 1) := by linarith
  have hd2 : |s - s0| * (2 * (‖w‖ + 1)) < Rr - ‖w‖ := by
    rw [ballrad, lt_div_iff₀ h2] at hd; exact hd
  have hab := abs_nonneg (s - s0)
  unfold margin
  nlinarith [mul_le_mul_of_nonneg_right hs hW]

/-- ORACLE: spectral-theory/CWindingOffCenter.v : poled_rel. `B − A = w (s − s₀)`. -/
theorem poled_rel (s s0 u : ℝ) :
    (arc Rr u - wp w s0) - (arc Rr u - wp w s) = w * ((s - s0 : ℝ) : ℂ) := by
  simp only [wp]; push_cast; ring

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wphi_hunif. The uniform first-order
    estimate (Leibniz's `Hunif`). The range `0 ≤ u ≤ 2π` is not needed. -/
theorem wphi_hunif (hR : 0 < Rr) (hw : ‖w‖ < Rr) (s0 : ℝ) (hs0 : 0 ≤ s0 ∧ s0 ≤ 1)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ s u, 0 ≤ u ∧ u ≤ 2 * Real.pi → |s - s0| < del →
      ‖wphi Rr w s u - wphi Rr w s0 u - wdphi Rr w s0 u * ((s - s0 : ℝ) : ℂ)‖ ≤
        eps * |s - s0| := by
  have hmp := margin_pos hw
  have hW := norm_nonneg w
  set m := margin Rr w with hm
  set Cc : ℝ := Rr * (‖w‖ * ‖w‖) * (m⁻¹ * (m * m)⁻¹) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨min (ballrad Rr w) (eps / (Cc + 1)),
    lt_min (ballrad_pos hw) (by positivity), fun s u _ hsd => ?_⟩
  have hdb : |s - s0| < ballrad Rr w := lt_of_lt_of_le hsd (min_le_left _ _)
  have hde : |s - s0| < eps / (Cc + 1) := lt_of_lt_of_le hsd (min_le_right _ _)
  have hmA := denomA_lb hR hw s s0 u hs0 hdb
  have hmB : m ≤ ‖arc Rr u - wp w s0‖ :=
    denomA_lb hR hw s0 s0 u hs0 (by rw [sub_self, abs_zero]; exact ballrad_pos hw)
  set A := arc Rr u - wp w s with hA
  set B := arc Rr u - wp w s0 with hB
  have hA0 : A ≠ 0 := by intro h; rw [h, norm_zero] at hmA; linarith
  have hB0 : B ≠ 0 := by intro h; rw [h, norm_zero] at hmB; linarith
  set d : ℂ := ((s - s0 : ℝ) : ℂ) with hd
  have hfact : wphi Rr w s u - wphi Rr w s0 u - wdphi Rr w s0 u * d =
      w * w * (d * d) * (A⁻¹ * (B * B)⁻¹) * arc' Rr u := by
    rw [← rem_identity A B w d hA0 hB0 (poled_rel s s0 u)]
    simp only [wphi, wdphi, ← hA, ← hB]; ring
  have hnd : ‖d‖ = |s - s0| := by rw [hd, Complex.norm_real, Real.norm_eq_abs]
  have hQ : ‖A‖⁻¹ * (‖B‖ * ‖B‖)⁻¹ ≤ m⁻¹ * (m * m)⁻¹ := by
    gcongr
  rw [hfact, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
    norm_mul, hnd, norm_arc' hR]
  have hab := abs_nonneg (s - s0)
  have hstep : ‖w‖ * ‖w‖ * (|s - s0| * |s - s0|) * (‖A‖⁻¹ * (‖B‖ * ‖B‖)⁻¹) * Rr ≤
      Cc * |s - s0| * |s - s0| := by
    rw [hCc]
    have := mul_le_mul_of_nonneg_left hQ
      (by positivity : (0 : ℝ) ≤ ‖w‖ * ‖w‖ * (|s - s0| * |s - s0|) * Rr)
    nlinarith
  have hcd : Cc * |s - s0| ≤ eps := by
    have hpos : 0 < Cc + 1 := by linarith
    calc Cc * |s - s0| ≤ Cc * (eps / (Cc + 1)) := mul_le_mul_of_nonneg_left hde.le hCc0
      _ ≤ eps := by rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
  calc _ ≤ Cc * |s - s0| * |s - s0| := hstep
    _ ≤ eps * |s - s0| := mul_le_mul_of_nonneg_right hcd hab

/-! ## Clamping the parameter, Leibniz and the mean value theorem -/

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Cmodw_pos. -/
theorem Cmodw_pos (hw0 : w ≠ 0) : 0 < ‖w‖ := norm_pos_iff.2 hw0

variable (Rr w) in
/-- ORACLE: spectral-theory/CWindingOffCenter.v : d0. -/
noncomputable def d0 : ℝ := (Rr - ‖w‖) / (2 * ‖w‖)

/-- ORACLE: spectral-theory/CWindingOffCenter.v : d0_pos. -/
theorem d0_pos (hw : ‖w‖ < Rr) (hw0 : w ≠ 0) : 0 < d0 Rr w := by
  have := Cmodw_pos hw0
  unfold d0
  have : 0 < Rr - ‖w‖ := by linarith
  positivity

variable (Rr w) in
/-- ORACLE: spectral-theory/CWindingOffCenter.v : clamp. -/
noncomputable def clamp (r : ℝ) : ℝ := max (-d0 Rr w) (min (1 + d0 Rr w) r)

/-- ORACLE: spectral-theory/CWindingOffCenter.v : clamp_id. -/
theorem clamp_id (r : ℝ) (hr : -d0 Rr w ≤ r ∧ r ≤ 1 + d0 Rr w) : clamp Rr w r = r := by
  unfold clamp
  rw [min_eq_right hr.2, max_eq_right hr.1]

/-- ORACLE: spectral-theory/CWindingOffCenter.v : clamp_bound. -/
theorem clamp_bound (hw : ‖w‖ < Rr) (hw0 : w ≠ 0) (r : ℝ) :
    -d0 Rr w ≤ clamp Rr w r ∧ clamp Rr w r ≤ 1 + d0 Rr w := by
  have := d0_pos hw hw0
  unfold clamp
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- ORACLE: spectral-theory/CWindingOffCenter.v : clamp_pole_in. -/
theorem clamp_pole_in (hw : ‖w‖ < Rr) (hw0 : w ≠ 0) (r : ℝ) :
    ‖wp w (clamp Rr w r)‖ < Rr := by
  have hW := Cmodw_pos hw0
  have hb := clamp_bound hw hw0 r
  have hd := d0_pos hw hw0
  rw [norm_wp]
  have habs : |clamp Rr w r| ≤ 1 + d0 Rr w := abs_le.2 ⟨by linarith, hb.2⟩
  have heq : (1 + d0 Rr w) * ‖w‖ = ‖w‖ + (Rr - ‖w‖) / 2 := by
    unfold d0; field_simp
  calc |clamp Rr w r| * ‖w‖ ≤ (1 + d0 Rr w) * ‖w‖ := mul_le_mul_of_nonneg_right habs hW.le
    _ < Rr := by rw [heq]; linarith

/-- ORACLE: spectral-theory/CWindingOffCenter.v : denom_ne_in. -/
theorem denom_ne_in (hR : 0 < Rr) (s u : ℝ) (hin : ‖wp w s‖ < Rr) :
    arc Rr u - wp w s ≠ 0 := by
  intro hc
  have h1 := Cmod_rev_triangle (arc Rr u) (wp w s)
  rw [norm_arc hR, hc, norm_zero] at h1
  linarith

/-- ORACLE: spectral-theory/CWindingOffCenter.v : wphi_cont_in. -/
theorem wphi_cont_in (hR : 0 < Rr) (s : ℝ) (hin : ‖wp w s‖ < Rr) :
    Continuous fun u => wphi Rr w s u :=
  ((denom_cont s).inv₀ fun u => denom_ne_in hR s u hin).mul (continuous_arc' Rr)

variable (Rr w) in
/-- ORACLE: spectral-theory/CWindingOffCenter.v : phi_safe. -/
noncomputable def phi_safe (r u : ℝ) : ℂ := wphi Rr w (clamp Rr w r) u

/-- ORACLE: spectral-theory/CWindingOffCenter.v : phi_safe_cont. -/
theorem phi_safe_cont (hR : 0 < Rr) (hw : ‖w‖ < Rr) (hw0 : w ≠ 0) (r : ℝ) :
    Continuous fun u => phi_safe Rr w r u :=
  wphi_cont_in hR _ (clamp_pole_in hw hw0 r)

/-- ORACLE: spectral-theory/CWindingOffCenter.v : Hunif_safe. The uniform estimate for the
    clamped integrand, in the form of `CLeibniz.Unif`. -/
theorem Hunif_safe (hR : 0 < Rr) (hw : ‖w‖ < Rr) (hw0 : w ≠ 0) (s0 : ℝ)
    (hs0 : 0 ≤ s0 ∧ s0 ≤ 1) : Unif (phi_safe Rr w) (wdphi Rr w) 0 (2 * Real.pi) s0 := by
  intro eps heps
  obtain ⟨del1, hdel1, hb⟩ := wphi_hunif hR hw s0 hs0 eps heps
  have hd0 := d0_pos hw hw0
  refine ⟨min del1 (d0 Rr w), lt_min hdel1 hd0, fun r t ht0 ht1 hr => ?_⟩
  have hr1 : |r - s0| < del1 := lt_of_lt_of_le hr (min_le_left _ _)
  have hrd : |r - s0| < d0 Rr w := lt_of_lt_of_le hr (min_le_right _ _)
  rw [abs_lt] at hrd
  have hcr : clamp Rr w r = r := clamp_id r ⟨by linarith, by linarith⟩
  have hcs : clamp Rr w s0 = s0 := clamp_id s0 ⟨by linarith, by linarith⟩
  simp only [phi_safe, hcr, hcs]
  exact hb r t ⟨ht0, ht1⟩ hr1

/-- ORACLE: spectral-theory/CWindingOffCenter.v : winding_offcenter.
    For `0 < R`, `‖w‖ < R`, `w ≠ 0`: `∫₀^{2π} (arc R u − w)⁻¹ arc' R u du = 2πi`, by the Rocq
    route (Leibniz in the pole parameter, vanishing loop integral, mean value theorem).
    Rocq's continuity witness `Hf` is not needed (see the header). -/
theorem winding_offcenter (hR : 0 < Rr) (hw : ‖w‖ < Rr) (hw0 : w ≠ 0) :
    pathint (arc Rr) (arc' Rr) (fun z => (z - w)⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ := by
  set W := Ig (phi_safe Rr w) 0 (2 * Real.pi) with hWdef
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hd0 := d0_pos hw hw0
  have hD : ∀ s0 ∈ Icc (0 : ℝ) 1, HasDerivAt W 0 s0 := by
    intro s0 hs0
    have hs0' : 0 ≤ s0 ∧ s0 ≤ 1 := ⟨hs0.1, hs0.2⟩
    have hL := leibniz_hasDerivAt hpi (phi_safe_cont hR hw hw0) (wdphi_cont hR hw s0 hs0')
      (Hunif_safe hR hw hw0 s0 hs0')
    have hJ : Jg (wdphi Rr w) 0 (2 * Real.pi) s0 = 0 := by
      have hz := Jg_zero hR hw s0 hs0'
      rw [pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fder w s0)
        ((Ccont_iff _).2 (wdphi_cont hR hw s0 hs0'))] at hz
      exact hz
    rwa [hJ] at hL
  have h10 : ‖W 1 - W 0‖ ≤ 0 :=
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun _ => 0)
      (fun x hx => (hD x hx).hasDerivWithinAt) (fun _ _ => by simp)
  have hW10 : W 1 = W 0 := sub_eq_zero.1 (norm_le_zero_iff.1 h10)
  have hc0 : clamp Rr w 0 = 0 := clamp_id 0 ⟨by linarith, by linarith⟩
  have hc1 : clamp Rr w 1 = 1 := clamp_id 1 ⟨by linarith, by linarith⟩
  have hW0 : W 0 = ⟨0, 2 * Real.pi⟩ := by
    rw [← winding_dz_z Rr hR, pathint_eq ((Ccont_iff _).2 (arc_int_cont Rr hR))]
    simp only [hWdef, Ig, phi_safe, hc0, wphi, wp, Complex.ofReal_zero, zero_mul, sub_zero]
  have hW1 : W 1 = pathint (arc Rr) (arc' Rr) (fun z => (z - w)⁻¹) 0 (2 * Real.pi) := by
    have hc : Continuous fun u => (arc Rr u - w)⁻¹ * arc' Rr u := by
      have := wphi_cont hR hw 1 ⟨zero_le_one, le_rfl⟩
      simpa [wphi, wp] using this
    rw [pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fun z => (z - w)⁻¹)
      ((Ccont_iff _).2 hc)]
    simp only [hWdef, Ig, phi_safe, hc1, wphi, wp, Complex.ofReal_one, one_mul]
  rw [← hW1, hW10, hW0]

end OffCenterWinding

/-- ORACLE: spectral-theory/CWindingOffCenter.v : winding_interior.
    For every pole strictly inside the circle, `∫₀^{2π} (arc R u − w)⁻¹ arc' R u du = 2πi`. -/
theorem winding_interior (Rr : ℝ) (w : ℂ) (hR : 0 < Rr) (hw : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => (z - w)⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ := by
  by_cases hw0 : w = 0
  · subst hw0
    simpa using winding_dz_z Rr hR
  · exact winding_offcenter hR hw hw0

/-- The headline in mathlib's language: `∮ z in C(0, R), (z − w)⁻¹ = 2πi` for `‖w‖ < R`,
    proved through the Rocq route (`winding_interior`) and the bridge
    `CPathIntegral.pathint_arc_eq_circleIntegral`. -/
theorem winding_interior_circleIntegral (Rr : ℝ) (w : ℂ) (hw : ‖w‖ < Rr) :
    (∮ z in C(0, Rr), (z - w)⁻¹) = 2 * Real.pi * I := by
  have hR : 0 < Rr := lt_of_le_of_lt (norm_nonneg w) hw
  have hc : Continuous fun u => (arc Rr u - w)⁻¹ * arc' Rr u := by
    have := wphi_cont_in (w := w) hR 1 (by simpa [wp] using hw)
    simpa [wphi, wp] using this
  rw [← pathint_arc_eq_circleIntegral Rr _ hc, winding_interior Rr w hR hw]
  apply Complex.ext <;> simp

/-- Cross-check: the same value from mathlib's `circleIntegral.integral_sub_inv_of_mem_ball`. -/
theorem winding_interior_mathlib (Rr : ℝ) (w : ℂ) (hw : ‖w‖ < Rr) :
    (∮ z in C(0, Rr), (z - w)⁻¹) = 2 * Real.pi * I :=
  circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hw)

end TDLean.Spectral.CWindingOffCenter
