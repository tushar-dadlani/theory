/-
  TDLean.Spectral.ZetaTrap

  ORACLE: spectral-theory/ZetaTrap.v

  WHAT IS PROVED. A trapezoid-rule error bound for `x ↦ x^{-s}`; nothing about ζ's zeros.
  With `gC s x = x^{-s}`, its antiderivative `GC s x = x^{1-s}/(1-s)` and derivative `gderivC`
  (wave 3's `CZetaTerm`), the second derivative `gd2C s x = (−s−1) x^{−s−2} (−s)`, and the
  trapezoid defect
      `htermC s n = ½ (gC s (n+1) + gC s (n+2)) − (GC s (n+2) − GC s (n+1))`:
  * `Regd_deriv`, `Imgd_deriv`: `gd2C` is the derivative of `gderivC` (real and imaginary
    parts); `Cmod_gd2C`: `|gd2C s x| = |s| |s+1| x^{−Re s−2}`;
  * the real trapezoid estimate (`trap_d1`, `trap_d2`, `trap_bound`): if `F0' = f0`,
    `f0' = f1`, `f1' = f2` and `|f2| ≤ M` on `[a, a+1]`, then
    `|F0(a+1) − F0(a) − ½(f0(a) + f0(a+1))| ≤ M/12`, by two applications of
    `SimpsonQuad.mvt_sandwich` (Rocq's route, kept);
  * `Cmod_htermC_bound`: for `Re s ≥ 0`, `s ≠ 1`,
    `|htermC s n| ≤ (1/6) |s| |s+1| (n+1)^{−Re s−2}`;
  * the helper lemmas `d_plus'`, `d_minus'`, `d_mult'`, `d_shift'`, `d_half'`, `d_cpow`,
    `Re_scal`, `Im_scal`, `Re_Cadd'`, `Im_Cadd'`, `Rabs_Re_le`, `Rabs_Im_le`, `Cmod_le_comp`.
  All 20 Rocq results are ported with their names.

  BEYOND ROCQ.
  * Sharp constant: `‖htermC s n‖ ≤ (1/12) |s| |s+1| (n+1)^{−Re s−2}` (`norm_htermC_le`), from
    the vector-valued trapezoid estimate `trap_bound_norm` (mathlib's
    `image_norm_le_of_norm_deriv_right_le_deriv_boundary` in place of the real sandwich). The
    Rocq `1/6` is the `1/12` paid twice, once for `Re` and once for `Im`.
  * The hypothesis `Re s ≥ 0` can be weakened to `Re s ≥ −2` (`Cmod_htermC_bound'`): it is
    only used to make `x^{−Re s−2}` decreasing.
  * "The difference telescopes, so nothing is lost" (Rocq header, not a Rocq theorem) is
    proved: `htermC s n = gtermC s n + ½(gC s (n+2) − gC s (n+1))` (`htermC_eq_gtermC_add`),
    and for `Re s > 0`, `s ≠ 1`, `∑ htermC s n = ζ(s) − 1/(s−1) − 1/2` with ζ the repository's
    `TDLean.Zeta.zetaCont` (`htermC_hasSum_zetaCont`, via wave 3's `gtermC_hasSum`). This is the
    second-order Euler–Maclaurin representation `ζ(s) = 1/(s−1) + 1/2 + ∑ htermC s n`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `derivable_pt_lim = HasDerivAt`
  (`CoqReals.derivable_pt_lim_iff`); `Cpw x w = (x : ℂ)^w` for `x > 0`
  (`CexpFull.Cpw_eq_cpow`); Rocq `Rpower (INR (S n)) y` is `((n : ℝ) + 1) ^ y` (positive base,
  `CoqReals.Rpower_eq_rpow`), `INR (S (S n)) = n + 2`; `Cmod = ‖·‖`; Rocq's `/ 2` is `2⁻¹`.
  `gtermC s n = TDLean.Zeta.zetaDiff s n` (`CZetaTerm.gtermC_eq_zetaDiff`).

  FINDINGS. All true as stated; nothing vacuous. Constant `1/6` not sharp (`1/12` is);
  `Re s ≥ 0` stronger than needed (`Re s ≥ −2`); `trap_bound`'s hypothesis `0 ≤ M` is
  implied by the others (`|f2 a| ≤ M`). The header's numerical claims ("~7e6 terms", "~250
  terms suffice" at `t = 26`) are not theorems in the Rocq file and are not ported.
  Rocq: standard library reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.SimpsonQuad
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TDLean.Spectral.ZetaTrap

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CPowBase TDLean.Spectral.CZetaTerm

/-! ## The second derivative of `x ↦ x^{-s}` -/

/-- Rocq `gd2C s x = (−s − 1) · Cpw x (−s − 1 − 1) · (−s)`. -/
noncomputable def gd2C (s : ℂ) (x : ℝ) : ℂ := (-s - 1) * Cpw x (-s - 1 - 1) * -s

/-- ORACLE: spectral-theory/ZetaTrap.v : Regd_deriv. -/
theorem Regd_deriv (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (gderivC s t).re) (gd2C s x).re x := by
  have e : (fun t => (gderivC s t).re) = fun t => (Cpw t (-s - 1) * -s).re := by
    funext t; rw [gderivC, mul_comm]
  rw [e]; exact Re_Cmul_deriv (-s - 1) (-s) x hx

/-- ORACLE: spectral-theory/ZetaTrap.v : Imgd_deriv. -/
theorem Imgd_deriv (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (gderivC s t).im) (gd2C s x).im x := by
  have e : (fun t => (gderivC s t).im) = fun t => (Cpw t (-s - 1) * -s).im := by
    funext t; rw [gderivC, mul_comm]
  rw [e]; exact Im_Cmul_deriv (-s - 1) (-s) x hx

/-- ORACLE: spectral-theory/ZetaTrap.v : Cmod_gd2C. (Every real `x`, Rocq's `Rpower`.) -/
theorem Cmod_gd2C (s : ℂ) (x : ℝ) : ‖gd2C s x‖ = ‖s‖ * ‖s + 1‖ * Rpower x (-s.re - 2) := by
  rw [gd2C, norm_mul, Cmod_wCpw, norm_neg]
  have e1 : ‖-s - 1‖ = ‖s + 1‖ := by rw [← norm_neg]; ring_nf
  have e2 : (-s - 1).re - 1 = -s.re - 2 := by simp; ring
  rw [e1, e2]; ring

/-- The complex-valued derivative of `gderivC` (`gd2C`), at `x > 0`. -/
theorem gderivC_hasDerivAt (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => gderivC s t) (gd2C s x) x := by
  have h := (Cpw_hasDerivAt x (-s - 1) hx).const_mul (-s)
  refine (h.congr_deriv (by rw [gd2C]; ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => rfl

theorem gC_hasDerivAt (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => gC s t) (gderivC s x) x := by
  have h := Cpw_hasDerivAt x (-s) hx
  rw [gderivC]; exact h

theorem GC_hasDerivAt (s : ℂ) (x : ℝ) (hx : 0 < x) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun t => GC s t) (gC s x) x := by
  have h := (Cpw_hasDerivAt x (1 - s) hx).mul_const (1 - s)⁻¹
  rw [gC_eq_GC_deriv s x hs]; exact h

/-! ## Derivative wrappers -/

/-- ORACLE: spectral-theory/ZetaTrap.v : d_plus'. -/
theorem d_plus' (f g : ℝ → ℝ) (x lf lg : ℝ) (h1 : HasDerivAt f lf x) (h2 : HasDerivAt g lg x) :
    HasDerivAt (fun y => f y + g y) (lf + lg) x := h1.add h2

/-- ORACLE: spectral-theory/ZetaTrap.v : d_minus'. -/
theorem d_minus' (f g : ℝ → ℝ) (x lf lg : ℝ) (h1 : HasDerivAt f lf x)
    (h2 : HasDerivAt g lg x) : HasDerivAt (fun y => f y - g y) (lf - lg) x := h1.sub h2

/-- ORACLE: spectral-theory/ZetaTrap.v : d_mult'. -/
theorem d_mult' (f g : ℝ → ℝ) (x lf lg : ℝ) (h1 : HasDerivAt f lf x) (h2 : HasDerivAt g lg x) :
    HasDerivAt (fun y => f y * g y) (lf * g x + f x * lg) x := h1.mul h2

/-- ORACLE: spectral-theory/ZetaTrap.v : d_shift'. -/
theorem d_shift' (u : ℝ → ℝ) (l a h : ℝ) (H : HasDerivAt u l (a + h)) :
    HasDerivAt (fun v => u (a + v)) l h := H.comp_const_add a h

/-- ORACLE: spectral-theory/ZetaTrap.v : d_half'. -/
theorem d_half' (h : ℝ) : HasDerivAt (fun u : ℝ => u / 2) 2⁻¹ h := by
  simpa [one_div] using (hasDerivAt_id h).div_const 2

/-- ORACLE: spectral-theory/ZetaTrap.v : d_cpow. -/
theorem d_cpow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun h : ℝ => c * h ^ n) (c * (n * x ^ (n - 1))) x :=
  (hasDerivAt_pow n x).const_mul c

/-! ## The real trapezoid defect (Rocq section `Trap`) -/

/-- Rocq's `Fh h = F0(a+h) − F0 a − h/2 · (f0 a + f0(a+h))`. -/
noncomputable def Fh (f0 F0 : ℝ → ℝ) (a : ℝ) (h : ℝ) : ℝ :=
  F0 (a + h) - F0 a - h / 2 * (f0 a + f0 (a + h))

/-- Rocq's `Fd h = ½ (f0(a+h) − f0 a) − h/2 · f1(a+h)`. -/
noncomputable def Fd (f0 f1 : ℝ → ℝ) (a : ℝ) (h : ℝ) : ℝ :=
  2⁻¹ * (f0 (a + h) - f0 a) - h / 2 * f1 (a + h)

section Trap

variable (f0 f1 f2 F0 : ℝ → ℝ) (a M : ℝ)

/-- ORACLE: spectral-theory/ZetaTrap.v : trap_d1. -/
theorem trap_d1 (hF0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt F0 (f0 x) x)
    (hf0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f0 (f1 x) x)
    (h : ℝ) (hh : 0 ≤ h ∧ h ≤ 1) : HasDerivAt (Fh f0 F0 a) (Fd f0 f1 a h) h := by
  have hx : a ≤ a + h ∧ a + h ≤ a + 1 := ⟨by linarith, by linarith⟩
  have DA := d_shift' F0 _ a h (hF0 _ hx)
  have DC := (hasDerivAt_const h (f0 a)).add (d_shift' f0 _ a h (hf0 _ hx))
  have DP := (d_half' h).mul DC
  have D := (DA.sub (hasDerivAt_const h (F0 a))).sub DP
  unfold Fh Fd
  convert D using 1
  simp only [Pi.add_apply]; ring

/-- ORACLE: spectral-theory/ZetaTrap.v : trap_d2. -/
theorem trap_d2 (hf0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f0 (f1 x) x)
    (hf1 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f1 (f2 x) x)
    (h : ℝ) (hh : 0 ≤ h ∧ h ≤ 1) : HasDerivAt (Fd f0 f1 a) (-(h / 2 * f2 (a + h))) h := by
  have hx : a ≤ a + h ∧ a + h ≤ a + 1 := ⟨by linarith, by linarith⟩
  have DD := (d_shift' f0 _ a h (hf0 _ hx)).sub (hasDerivAt_const h (f0 a))
  have DL := DD.const_mul (2⁻¹ : ℝ)
  have DR := (d_half' h).mul (d_shift' f1 _ a h (hf1 _ hx))
  have D := DL.sub DR
  unfold Fd
  convert D using 1
  ring

/-- ORACLE: spectral-theory/ZetaTrap.v : trap_bound.
`|F0(a+1) − F0(a) − ½(f0(a) + f0(a+1))| ≤ M/12` (Rocq's route: `mvt_sandwich` twice). -/
theorem trap_bound (_hM : 0 ≤ M) (hF0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt F0 (f0 x) x)
    (hf0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f0 (f1 x) x)
    (hf1 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, a ≤ x ∧ x ≤ a + 1 → |f2 x| ≤ M) : |Fh f0 F0 a 1| ≤ M / 12 := by
  have Dq1 : ∀ y, HasDerivAt (fun h : ℝ => M * h ^ 2 / 4) (M * y / 2) y := fun y => by
    convert ((hasDerivAt_pow 2 y).const_mul M).div_const 4 using 1; push_cast; ring
  have Dq2 : ∀ y, HasDerivAt (fun h : ℝ => M * h ^ 3 / 12) (M * y ^ 2 / 4) y := fun y => by
    convert ((hasDerivAt_pow 3 y).const_mul M).div_const 12 using 1; push_cast; ring
  have S1 : ∀ x, 0 ≤ x ∧ x ≤ 1 → |Fd f0 f1 a x| ≤ M * x ^ 2 / 4 :=
    TDLean.Spectral.SimpsonQuad.mvt_sandwich (Fd f0 f1 a) (fun h => -(h / 2 * f2 (a + h)))
      (fun h => M * h ^ 2 / 4) (fun h => M * h / 2) 0 1 0 ⟨le_rfl, zero_le_one⟩
      (fun y hy => trap_d2 f0 f1 f2 a hf0 hf1 y hy) (fun y _ => Dq1 y)
      (by simp [Fd]) (by simp)
      (fun y hy => by
        rw [abs_neg, abs_mul, abs_of_nonneg (by linarith [hy.1] : (0 : ℝ) ≤ y / 2)]
        have := hf2 (a + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have : 0 ≤ y / 2 := by linarith [hy.1]
        nlinarith)
      (fun y hy => by
        have hy0 : y = 0 := le_antisymm hy.2 hy.1
        subst hy0; simp)
  have S2 : ∀ x, 0 ≤ x ∧ x ≤ 1 → |Fh f0 F0 a x| ≤ M * x ^ 3 / 12 :=
    TDLean.Spectral.SimpsonQuad.mvt_sandwich (Fh f0 F0 a) (Fd f0 f1 a)
      (fun h => M * h ^ 3 / 12) (fun h => M * h ^ 2 / 4) 0 1 0 ⟨le_rfl, zero_le_one⟩
      (fun y hy => trap_d1 f0 f1 F0 a hF0 hf0 y hy) (fun y _ => Dq2 y)
      (by simp [Fh]) (by simp)
      (fun y hy => S1 y ⟨hy.1, hy.2⟩)
      (fun y hy => by
        have hy0 : y = 0 := le_antisymm hy.2 hy.1
        subst hy0; simp [Fd])
  have := S2 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

end Trap

/-! ## The vector-valued trapezoid estimate (sharp for complex values) -/

/-- The trapezoid estimate for `E`-valued functions: if `F0' = f0`, `f0' = f1`, `f1' = f2`
and `‖f2‖ ≤ M` on `[a, a+1]`, then `‖F0(a+1) − F0(a) − ½(f0 a + f0(a+1))‖ ≤ M/12`. -/
theorem trap_bound_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f0 f1 f2 F0 : ℝ → E) (a M : ℝ)
    (hF0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt F0 (f0 x) x)
    (hf0 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f0 (f1 x) x)
    (hf1 : ∀ x, a ≤ x ∧ x ≤ a + 1 → HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x, a ≤ x ∧ x ≤ a + 1 → ‖f2 x‖ ≤ M) :
    ‖F0 (a + 1) - F0 a - (2⁻¹ : ℝ) • (f0 a + f0 (a + 1))‖ ≤ M / 12 := by
  set Gd : ℝ → E := fun h => (2⁻¹ : ℝ) • (f0 (a + h) - f0 a) - (h / 2) • f1 (a + h) with hGd
  set Gh : ℝ → E := fun h => F0 (a + h) - F0 a - (h / 2) • (f0 a + f0 (a + h)) with hGh
  have hin : ∀ h ∈ Set.Icc (0 : ℝ) 1, a ≤ a + h ∧ a + h ≤ a + 1 := fun h hh =>
    ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have D2 : ∀ h ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Gd (-((h / 2) • f2 (a + h))) h := by
    intro h hh
    have e0 := (hf0 _ (hin h hh)).comp_const_add a h
    have e1 := (hf1 _ (hin h hh)).comp_const_add a h
    have D := ((e0.sub_const (f0 a)).const_smul (2⁻¹ : ℝ)).sub ((d_half' h).smul e1)
    convert D using 1
    module
  have D1 : ∀ h ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Gh (Gd h) h := by
    intro h hh
    have eF := (hF0 _ (hin h hh)).comp_const_add a h
    have e0 := (hf0 _ (hin h hh)).comp_const_add a h
    have D := (eF.sub_const (F0 a)).sub ((d_half' h).smul (e0.const_add (f0 a)))
    convert D using 1
    simp only [hGd, smul_add, smul_sub]; module
  have hIco : ∀ x ∈ Set.Ico (0 : ℝ) 1, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.le⟩
  have S1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖Gd x‖ ≤ M * x ^ 2 / 4 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x hx => (D2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (D2 x (hIco x hx)).hasDerivWithinAt) (B' := fun x => M * x / 2)
      (by simp [hGd]) (fun x => ?_) (fun x hx => ?_)
    · convert ((hasDerivAt_pow 2 x).const_mul M).div_const 4 using 1; push_cast; ring
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      have := hf2 _ (hin x (hIco x hx))
      have : 0 ≤ x / 2 := by linarith [hx.1]
      nlinarith
  have S2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖Gh x‖ ≤ M * x ^ 3 / 12 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x hx => (D1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (D1 x (hIco x hx)).hasDerivWithinAt) (B' := fun x => M * x ^ 2 / 4)
      (by simp [hGh]) (fun x => ?_) (fun x hx => S1 x (hIco x hx))
    convert ((hasDerivAt_pow 3 x).const_mul M).div_const 12 using 1; push_cast; ring
  have := S2 1 ⟨zero_le_one, le_rfl⟩
  simp only [hGh, one_pow, mul_one, one_div] at this
  exact this

/-! ## The complex trapezoid defect for `x^{-s}` -/

/-- Rocq `htermC s n = ½ (gC s (n+1) + gC s (n+2)) − (GC s (n+2) − GC s (n+1))`. -/
noncomputable def htermC (s : ℂ) (n : ℕ) : ℂ :=
  ((2⁻¹ : ℝ) : ℂ) * (gC s ((n : ℝ) + 1) + gC s ((n : ℝ) + 2))
    - (GC s ((n : ℝ) + 2) - GC s ((n : ℝ) + 1))

/-- ORACLE: spectral-theory/ZetaTrap.v : Re_scal. -/
theorem Re_scal (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by simp

/-- ORACLE: spectral-theory/ZetaTrap.v : Im_scal. -/
theorem Im_scal (r : ℝ) (w : ℂ) : ((r : ℂ) * w).im = r * w.im := by simp

/-- ORACLE: spectral-theory/ZetaTrap.v : Re_Cadd'. -/
theorem Re_Cadd' (a b : ℂ) : (a + b).re = a.re + b.re := add_re a b

/-- ORACLE: spectral-theory/ZetaTrap.v : Im_Cadd'. -/
theorem Im_Cadd' (a b : ℂ) : (a + b).im = a.im + b.im := add_im a b

/-- ORACLE: spectral-theory/ZetaTrap.v : Rabs_Re_le. -/
theorem Rabs_Re_le (c : ℂ) : |c.re| ≤ ‖c‖ := abs_re_le_norm c

/-- ORACLE: spectral-theory/ZetaTrap.v : Rabs_Im_le. -/
theorem Rabs_Im_le (c : ℂ) : |c.im| ≤ ‖c‖ := abs_im_le_norm c

/-- ORACLE: spectral-theory/ZetaTrap.v : Cmod_le_comp. -/
theorem Cmod_le_comp (c : ℂ) : ‖c‖ ≤ |c.re| + |c.im| := norm_le_abs_re_add_abs_im c

/-- `|gd2C s x| ≤ |s||s+1| a^{−Re s−2}` for `0 < a ≤ x`, when `Re s ≥ −2`. -/
theorem norm_gd2C_le (s : ℂ) (hs : -2 ≤ s.re) (a x : ℝ) (ha : 0 < a) (hax : a ≤ x) :
    ‖gd2C s x‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
  rw [Cmod_gd2C, Rpower_eq_rpow (ha.trans_le hax)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show -s.re - 2 = -(s.re + 2) by ring]
  exact Rpow_negexp_anti a x _ ha hax (by linarith)

/-- `Cmod_htermC_bound` under the weaker hypothesis `Re s ≥ −2` (Rocq's proof). -/
theorem Cmod_htermC_bound' (s : ℂ) (n : ℕ) (hs : -2 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖htermC s n‖ ≤ 6⁻¹ * (‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2)) := by
  set a : ℝ := (n : ℝ) + 1 with ha_def
  have ha : 0 < a := by positivity
  set M0 := ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2)
  have hb : (n : ℝ) + 2 = a + 1 := by rw [ha_def]; ring
  have Hmax : ∀ x, a ≤ x ∧ x ≤ a + 1 → ‖gd2C s x‖ ≤ M0 := fun x hx =>
    norm_gd2C_le s hs a x ha hx.1
  have hpos : ∀ x, a ≤ x ∧ x ≤ a + 1 → 0 < x := fun x hx => ha.trans_le hx.1
  have HR := trap_bound (fun x => (gC s x).re) (fun x => (gderivC s x).re)
    (fun x => (gd2C s x).re) (fun x => (GC s x).re) a M0 (by positivity)
    (fun x hx => ReGC_deriv s x (hpos x hx) hs1) (fun x hx => RegC_deriv s x (hpos x hx))
    (fun x hx => Regd_deriv s x (hpos x hx)) (fun x hx => (Rabs_Re_le _).trans (Hmax x hx))
  have HI := trap_bound (fun x => (gC s x).im) (fun x => (gderivC s x).im)
    (fun x => (gd2C s x).im) (fun x => (GC s x).im) a M0 (by positivity)
    (fun x hx => ImGC_deriv s x (hpos x hx) hs1) (fun x hx => ImgC_deriv s x (hpos x hx))
    (fun x hx => Imgd_deriv s x (hpos x hx)) (fun x hx => (Rabs_Im_le _).trans (Hmax x hx))
  have ER : (htermC s n).re = -Fh (fun x => (gC s x).re) (fun x => (GC s x).re) a 1 := by
    simp only [htermC, hb, Fh, sub_re, Re_scal, add_re]; ring
  have EI : (htermC s n).im = -Fh (fun x => (gC s x).im) (fun x => (GC s x).im) a 1 := by
    simp only [htermC, hb, Fh, sub_im, Im_scal, add_im]; ring
  refine (Cmod_le_comp _).trans ?_
  rw [ER, EI, abs_neg, abs_neg]
  linarith

/-- ORACLE: spectral-theory/ZetaTrap.v : Cmod_htermC_bound.
`|htermC s n| ≤ (1/6)|s||s+1|(n+1)^{−Re s−2}` for `Re s ≥ 0`, `s ≠ 1`. -/
theorem Cmod_htermC_bound (s : ℂ) (n : ℕ) (hs : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖htermC s n‖ ≤ 6⁻¹ * (‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2)) :=
  Cmod_htermC_bound' s n (by linarith) hs1

/-- The sharp constant: `‖htermC s n‖ ≤ (1/12)|s||s+1|(n+1)^{−Re s−2}` (`Re s ≥ −2`, `s ≠ 1`). -/
theorem norm_htermC_le (s : ℂ) (n : ℕ) (hs : -2 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖htermC s n‖ ≤ 12⁻¹ * (‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2)) := by
  set a : ℝ := (n : ℝ) + 1 with ha_def
  have ha : 0 < a := by positivity
  have hb : (n : ℝ) + 2 = a + 1 := by rw [ha_def]; ring
  have hpos : ∀ x, a ≤ x ∧ x ≤ a + 1 → 0 < x := fun x hx => ha.trans_le hx.1
  have H := trap_bound_norm (fun x => gC s x) (fun x => gderivC s x) (fun x => gd2C s x)
    (fun x => GC s x) a _ (fun x hx => GC_hasDerivAt s x (hpos x hx) hs1)
    (fun x hx => gC_hasDerivAt s x (hpos x hx)) (fun x hx => gderivC_hasDerivAt s x (hpos x hx))
    (fun x hx => norm_gd2C_le s hs a x ha hx.1)
  beta_reduce at H
  have E : htermC s n = -(GC s (a + 1) - GC s a - (2⁻¹ : ℝ) • (gC s a + gC s (a + 1))) := by
    rw [htermC, hb, Complex.real_smul]; ring
  rw [E, norm_neg]
  exact H.trans (le_of_eq (by ring))

/-! ## "Nothing is lost": the series of trapezoid defects, and ζ -/

/-- `htermC = gtermC + ½(gC(n+2) − gC(n+1))`: the trapezoid and left-endpoint defects differ
by a telescoping term. -/
theorem htermC_eq_gtermC_add (s : ℂ) (n : ℕ) :
    htermC s n = gtermC s n + 2⁻¹ * (gC s ((n : ℝ) + 2) - gC s ((n : ℝ) + 1)) := by
  rw [htermC, gtermC]; push_cast; ring

theorem summable_htermC (s : ℂ) (hs : -1 < s.re) (hs1 : 1 - s ≠ 0) : Summable (htermC s) := by
  refine Summable.of_norm_bounded
    ((summable_pseries (s.re + 2) (by linarith)).mul_left
      (12⁻¹ * (‖s‖ * ‖s + 1‖))) fun n => ?_
  refine (norm_htermC_le s n (by linarith) hs1).trans (le_of_eq ?_)
  rw [show -s.re - 2 = -(s.re + 2) by ring]; ring

theorem norm_gC (s : ℂ) (x : ℝ) (hx : 0 < x) : ‖gC s x‖ = x ^ (-s.re) := by
  rw [gC, Cpw_mod, Rpower_eq_rpow hx, neg_re]

theorem tendsto_gC (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun N : ℕ => gC s ((N : ℝ) + 1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ((tendsto_rpow_neg_atTop hs).comp h1).congr fun N => ?_
  simp only [Function.comp]
  rw [norm_gC s _ (by positivity)]

/-- For `Re s > 0`, `s ≠ 1`: `∑ htermC s n = ζ(s) − 1/(s−1) − 1/2`, with ζ the repository's
`TDLean.Zeta.zetaCont`. Equivalently `ζ(s) = 1/(s−1) + 1/2 + ∑ htermC s n`. -/
theorem htermC_hasSum_zetaCont (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) :
    HasSum (htermC s) (TDLean.Zeta.zetaCont s - 1 / (s - 1) - 1 / 2) := by
  have hg := gtermC_hasSum s hs0 hs1
  have hZ : TDLean.Zeta.zetaCont s - 1 / (s - 1) = TDLean.Zeta.zetaDiffSum s := by
    rw [TDLean.Zeta.zetaCont]; ring
  rw [hZ]
  set d : ℕ → ℂ := fun n => 2⁻¹ * (gC s ((n : ℝ) + 2) - gC s ((n : ℝ) + 1)) with hd
  have hsum_d : Summable d := by
    have := (summable_htermC s (by linarith) hs1).sub hg.summable
    refine this.congr fun n => ?_
    simp only [hd, htermC_eq_gtermC_add]; ring
  have hpart : ∀ N, ∑ n ∈ range N, d n = 2⁻¹ * (gC s ((N : ℝ) + 1) - gC s 1) := by
    intro N
    have := Finset.sum_range_sub (fun n : ℕ => gC s ((n : ℝ) + 1)) N
    simp only [hd, ← mul_sum]
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by simp] at this
    rw [← this]
    congr 1; refine sum_congr rfl fun n _ => ?_
    push_cast; ring_nf
  have hg1 : gC s 1 = 1 := by rw [gC, Cpw, Cexpf_eq, ln_of_pos one_pos, Real.log_one]; simp
  have hlim : Tendsto (fun N => ∑ n ∈ range N, d n) atTop (𝓝 (-(1 / 2 : ℂ))) := by
    have := ((tendsto_gC s hs0).sub_const (gC s 1)).const_mul (2⁻¹ : ℂ)
    have h2 : (2⁻¹ : ℂ) * (0 - gC s 1) = -(1 / 2) := by rw [hg1]; norm_num
    rw [h2] at this
    exact this.congr fun N => (hpart N).symm
  have hdsum : HasSum d (-(1 / 2 : ℂ)) := by
    have h := hsum_d.hasSum
    rw [tendsto_nhds_unique h.tendsto_sum_nat hlim] at h
    exact h
  have := hg.add hdsum
  convert this using 1
  · funext n; simp only [hd, htermC_eq_gtermC_add]

end TDLean.Spectral.ZetaTrap
