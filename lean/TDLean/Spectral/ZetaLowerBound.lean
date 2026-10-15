/-
  TDLean.Spectral.ZetaLowerBound

  ORACLE: spectral-theory/ZetaLowerBound.v

  WHAT IS PROVED. A quantitative LOWER bound for `|ζ(a + ib)|` on `1 < a ≤ 2`, `|b| ≥ 1`,
  stated multiplicatively (no fourth roots), with `zF` the total ζ of `ZetaFn`:
  * `zF_upper_real`: `|ζ(a)| ≤ 7/(a−1)` (the pole), from `ZetaStripBound.zetaC_bound`;
  * `zF_upper_double`: `|ζ(a + 2ib)| ≤ 17|b|` (the linear strip bound);
  * `zeta_lower`: `(a−1)³ ≤ 5831·|b|·|ζ(a+ib)|⁴` (3-4-1 + the two upper bounds,
    `5831 = 7³·17`);
  * `zeta_lower_gen`: the same with the constants as parameters: `|ζ(a)| ≤ C₁/(a−1)` and
    `|ζ(a+2ib)| ≤ C₂` give `(a−1)³ ≤ C₁³·C₂·|ζ(a+ib)|⁴`;
  * `zeta_lower_log`: `(a−1)³ ≤ 343·(log(2|b|) + 10)·|ζ(a+ib)|⁴`, splicing in
    `ZetaLogBound.zeta_log_bound` at `a + 2ib`.
  Helpers `Cmod_mk`, `Cmod_mk_real`, `Cmod_mk_im_le`, `Cmod_mk_le`, `ne1_gen`, `sub_C1_mk`,
  `zF_bound`. All 12 Rocq results are ported with their names.

  TRANSCRIPTION. `mkC x y` is `(⟨x, y⟩ : ℂ)`, `Cmod` is `‖·‖`, `Cminus C1 s ≠ C0` is
  `1 − s ≠ 0`, `ln` (positive argument) is `Real.log`, `/ x` is `x⁻¹`.

  IDENTIFICATIONS (beyond Rocq). On the domain `zF = TDLean.Zeta.zetaCont`
  (`ZetaFn.zF_eq_zetaCont`); `zeta_lower_zetaCont`, `zeta_lower_log_zetaCont` restate the two
  headline bounds for the repository's ζ, and `zeta_lower_gen'` drops the unused hypotheses.

  FINDINGS. All true as stated; nothing vacuous (e.g. `a = 2`, `b = 1`). In `zeta_lower_gen`
  the hypotheses `a ≤ 2`, `1 ≤ |b|` and `0 ≤ C₂` are not needed (the last follows from
  `|ζ(a+2ib)| ≤ C₂`; only 3-4-1 and the two assumed bounds are used), see `zeta_lower_gen'`.
  These are bounds on `Re s > 1`, where ζ is already known to be
  non-zero (`ThreeFourOne.zetaSeries_ne_zero`); as the Rocq header says, no zero-free region
  to the left of `Re s = 1` is proved here. Axioms: Rocq closed; Lean the standard three.
-/
import TDLean.Spectral.ThreeFourOne
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.ZetaStripBound
import TDLean.Spectral.ZetaLogBound

namespace TDLean.Spectral.ZetaLowerBound

open Complex TDLean.Spectral.CZeta TDLean.Spectral.ZetaFn

/-! ## A. modulus of an explicit complex number -/

/-- ORACLE: spectral-theory/ZetaLowerBound.v : Cmod_mk. -/
theorem Cmod_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x * x + y * y) := by
  rw [Complex.norm_def, Complex.normSq_mk]

/-- ORACLE: spectral-theory/ZetaLowerBound.v : Cmod_mk_real. -/
theorem Cmod_mk_real (x : ℝ) : ‖(⟨x, 0⟩ : ℂ)‖ = |x| := by
  rw [Cmod_mk, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]

/-- ORACLE: spectral-theory/ZetaLowerBound.v : Cmod_mk_im_le. -/
theorem Cmod_mk_im_le (x y : ℝ) : |y| ≤ ‖(⟨x, y⟩ : ℂ)‖ := abs_im_le_norm ⟨x, y⟩

/-- ORACLE: spectral-theory/ZetaLowerBound.v : Cmod_mk_le. -/
theorem Cmod_mk_le (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| :=
  Complex.norm_le_abs_re_add_abs_im ⟨x, y⟩

/-- ORACLE: spectral-theory/ZetaLowerBound.v : ne1_gen. -/
theorem ne1_gen (a b : ℝ) (Ha : 1 < a) : 1 - (⟨a, b⟩ : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- ORACLE: spectral-theory/ZetaLowerBound.v : sub_C1_mk. -/
theorem sub_C1_mk (a b : ℝ) : (⟨a, b⟩ : ℂ) - 1 = ⟨a - 1, b⟩ := by
  apply Complex.ext <;> simp

/-- ORACLE: spectral-theory/ZetaLowerBound.v : zF_bound.
The strip bound `ZetaStripBound.zetaC_bound` for the total `zF`. -/
theorem zF_bound (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    ‖zF s‖ ≤ ‖s - 1‖⁻¹ + 2 * ‖s‖ * (1 + (s.re)⁻¹) := by
  rw [zF_eq s H0 H1]; exact ZetaStripBound.zetaC_bound s H0 H1

/-! ## B. the two upper bounds -/

/-- ORACLE: spectral-theory/ZetaLowerBound.v : zF_upper_real.
The pole: `|ζ(a)| ≤ 7/(a−1)` for `1 < a ≤ 2`. -/
theorem zF_upper_real (a : ℝ) (Ha : 1 < a) (Ha2 : a ≤ 2) :
    ‖zF ⟨a, 0⟩‖ ≤ 7 / (a - 1) := by
  have H0 : 0 < (⟨a, 0⟩ : ℂ).re := by simp; linarith
  have HB := zF_bound ⟨a, 0⟩ H0 (ne1_gen a 0 Ha)
  rw [sub_C1_mk, Cmod_mk_real, Cmod_mk_real, abs_of_pos (by linarith : (0 : ℝ) < a - 1),
    abs_of_pos (by linarith : (0 : ℝ) < a)] at HB
  simp only at HB
  have ha0 : 0 < a - 1 := by linarith
  have e : 2 * a * (1 + a⁻¹) = 2 * a + 2 := by field_simp
  rw [e] at HB
  have hi1 : 1 ≤ (a - 1)⁻¹ := one_le_inv₀ ha0 |>.2 (by linarith)
  rw [div_eq_mul_inv]
  nlinarith

/-- ORACLE: spectral-theory/ZetaLowerBound.v : zF_upper_double.
`|ζ(a + 2ib)| ≤ 17|b|` for `1 < a ≤ 2`, `|b| ≥ 1`. -/
theorem zF_upper_double (a b : ℝ) (Ha : 1 < a) (Ha2 : a ≤ 2) (Hb : 1 ≤ |b|) :
    ‖zF ⟨a, 2 * b⟩‖ ≤ 17 * |b| := by
  have H0 : 0 < (⟨a, 2 * b⟩ : ℂ).re := by simp; linarith
  have HB := zF_bound ⟨a, 2 * b⟩ H0 (ne1_gen a (2 * b) Ha)
  rw [sub_C1_mk] at HB
  simp only at HB
  have Hlow : 2 * |b| ≤ ‖(⟨a - 1, 2 * b⟩ : ℂ)‖ := by
    have h := Cmod_mk_im_le (a - 1) (2 * b)
    rwa [abs_mul, abs_two] at h
  have Hinv : ‖(⟨a - 1, 2 * b⟩ : ℂ)‖⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have Hup : ‖(⟨a, 2 * b⟩ : ℂ)‖ ≤ 4 * |b| := by
    have h := Cmod_mk_le a (2 * b)
    rw [abs_mul, abs_two, abs_of_pos (by linarith : (0 : ℝ) < a)] at h
    linarith
  have Hia : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Ha.le
  have Hia0 : 0 < a⁻¹ := inv_pos.2 (by linarith)
  have hn := norm_nonneg (⟨a, 2 * b⟩ : ℂ)
  nlinarith

/-! ## C. the lower bound -/

/-- 3-4-1 for the total `zF` on `Re > 1`. -/
theorem tfo_zF (a b : ℝ) (Ha : 1 < a) :
    1 ≤ ‖zF ⟨a, 0⟩‖ ^ 3 * ‖zF ⟨a, b⟩‖ ^ 4 * ‖zF ⟨a, 2 * b⟩‖ := by
  have H0 : ∀ y : ℝ, 0 < (⟨a, y⟩ : ℂ).re := fun y => by simp; linarith
  have h := ThreeFourOne.tfo_zeta a b Ha (H0 0) (ne1_gen a 0 Ha) (H0 b) (ne1_gen a b Ha)
    (H0 (2 * b)) (ne1_gen a (2 * b) Ha)
  rwa [← zF_eq _ (H0 0) (ne1_gen a 0 Ha), ← zF_eq _ (H0 b) (ne1_gen a b Ha),
    ← zF_eq _ (H0 (2 * b)) (ne1_gen a (2 * b) Ha)] at h

/-- `zeta_lower_gen` without the unused hypotheses `a ≤ 2`, `1 ≤ |b|`, `0 ≤ C₂`. -/
theorem zeta_lower_gen' (a b C1 C2 : ℝ) (Ha : 1 < a)
    (Hu : ‖zF ⟨a, 0⟩‖ ≤ C1 / (a - 1)) (Hw : ‖zF ⟨a, 2 * b⟩‖ ≤ C2) :
    (a - 1) ^ 3 ≤ C1 ^ 3 * C2 * ‖zF ⟨a, b⟩‖ ^ 4 := by
  have Htfo := tfo_zF a b Ha
  set u := ‖zF ⟨a, 0⟩‖
  set v := ‖zF ⟨a, b⟩‖
  set w := ‖zF ⟨a, 2 * b⟩‖
  have Hu0 : 0 ≤ u := norm_nonneg _
  have Hv4 : 0 ≤ v ^ 4 := by positivity
  have Hw0 : 0 ≤ w := norm_nonneg _
  have HA : 0 < a - 1 := by linarith
  have HA3 : 0 < (a - 1) ^ 3 := by positivity
  have Hu' : u * (a - 1) ≤ C1 := by rwa [le_div_iff₀ HA] at Hu
  have HC1 : 0 ≤ C1 := le_trans (by positivity) Hu'
  have Hu3 : (u * (a - 1)) ^ 3 ≤ C1 ^ 3 := pow_le_pow_left₀ (by positivity) Hu' 3
  have h1 : (a - 1) ^ 3 ≤ (a - 1) ^ 3 * (u ^ 3 * v ^ 4 * w) := by nlinarith
  have h2 : (a - 1) ^ 3 * (u ^ 3 * v ^ 4 * w) = (u * (a - 1)) ^ 3 * v ^ 4 * w := by ring
  have h3 : (u * (a - 1)) ^ 3 * v ^ 4 * w ≤ C1 ^ 3 * v ^ 4 * C2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right Hu3 Hv4) Hw Hw0 (by positivity)
  nlinarith

/-- ORACLE: spectral-theory/ZetaLowerBound.v : zeta_lower_gen.
`|ζ(a)| ≤ C₁/(a−1)` and `|ζ(a+2ib)| ≤ C₂` give `(a−1)³ ≤ C₁³·C₂·|ζ(a+ib)|⁴`. -/
theorem zeta_lower_gen (a b C1 C2 : ℝ) (Ha : 1 < a) (_Ha2 : a ≤ 2) (_Hb : 1 ≤ |b|)
    (_HC2 : 0 ≤ C2) (Hu : ‖zF ⟨a, 0⟩‖ ≤ C1 / (a - 1)) (Hw : ‖zF ⟨a, 2 * b⟩‖ ≤ C2) :
    (a - 1) ^ 3 ≤ C1 ^ 3 * C2 * ‖zF ⟨a, b⟩‖ ^ 4 :=
  zeta_lower_gen' a b C1 C2 Ha Hu Hw

/-- ORACLE: spectral-theory/ZetaLowerBound.v : zeta_lower.
**`(a−1)³ ≤ 5831·|b|·|ζ(a+ib)|⁴`** for `1 < a ≤ 2`, `|b| ≥ 1`. -/
theorem zeta_lower (a b : ℝ) (Ha : 1 < a) (Ha2 : a ≤ 2) (Hb : 1 ≤ |b|) :
    (a - 1) ^ 3 ≤ 5831 * |b| * ‖zF ⟨a, b⟩‖ ^ 4 := by
  have h := zeta_lower_gen' a b 7 (17 * |b|) Ha (zF_upper_real a Ha Ha2)
    (zF_upper_double a b Ha Ha2 Hb)
  linarith

/-- ORACLE: spectral-theory/ZetaLowerBound.v : zeta_lower_log.
**`(a−1)³ ≤ 343·(log(2|b|) + 10)·|ζ(a+ib)|⁴`** for `1 < a ≤ 2`, `|b| ≥ 1`. -/
theorem zeta_lower_log (a b : ℝ) (Ha : 1 < a) (Ha2 : a ≤ 2) (Hb : 1 ≤ |b|) :
    (a - 1) ^ 3 ≤ 343 * (Real.log (2 * |b|) + 10) * ‖zF ⟨a, b⟩‖ ^ 4 := by
  have Habs : |2 * b| = 2 * |b| := by rw [abs_mul, abs_two]
  have Hln : 0 ≤ Real.log (2 * |b|) := Real.log_nonneg (by linarith)
  have Hlog : ‖zF ⟨a, 2 * b⟩‖ ≤ Real.log (2 * |b|) + 10 := by
    have h := ZetaLogBound.zeta_log_bound ⟨a, 2 * b⟩ (by simp; linarith) (by simpa using Ha2)
      (by simp only; rw [Habs]; linarith)
    simpa only [Habs] using h
  have h := zeta_lower_gen' a b 7 (Real.log (2 * |b|) + 10) Ha
    (zF_upper_real a Ha Ha2) Hlog
  linarith

/-! ## Beyond Rocq: the repository's ζ -/

theorem zF_mk_eq_zetaCont (a b : ℝ) (Ha : 1 < a) : zF ⟨a, b⟩ = TDLean.Zeta.zetaCont ⟨a, b⟩ :=
  zF_eq_zetaCont ⟨by simp; linarith, ne1_gen a b Ha⟩

/-- `zeta_lower` for `TDLean.Zeta.zetaCont`: `(σ−1)³ ≤ 5831|t|·|ζ(σ+it)|⁴`. -/
theorem zeta_lower_zetaCont (a b : ℝ) (Ha : 1 < a) (Ha2 : a ≤ 2) (Hb : 1 ≤ |b|) :
    (a - 1) ^ 3 ≤ 5831 * |b| * ‖TDLean.Zeta.zetaCont ⟨a, b⟩‖ ^ 4 := by
  rw [← zF_mk_eq_zetaCont a b Ha]; exact zeta_lower a b Ha Ha2 Hb

/-- `zeta_lower_log` for `TDLean.Zeta.zetaCont`. -/
theorem zeta_lower_log_zetaCont (a b : ℝ) (Ha : 1 < a) (Ha2 : a ≤ 2) (Hb : 1 ≤ |b|) :
    (a - 1) ^ 3 ≤ 343 * (Real.log (2 * |b|) + 10) * ‖TDLean.Zeta.zetaCont ⟨a, b⟩‖ ^ 4 := by
  rw [← zF_mk_eq_zetaCont a b Ha]; exact zeta_lower_log a b Ha Ha2 Hb

end TDLean.Spectral.ZetaLowerBound
