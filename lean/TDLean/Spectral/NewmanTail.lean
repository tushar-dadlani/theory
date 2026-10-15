/-
  TDLean.Spectral.NewmanTail

  ORACLE: spectral-theory/NewmanTail.v

  WHAT THE ROCQ FILE PROVES. For Newman's truncated transform
  `LTN z a b = ∫ₐᵇ nf(t) e^{−zt} dt` (`NewmanTransform.LTN`, `nf = ψ(eᵗ)e⁻ᵗ − 1`), `x = Re z > 0`:
  * `LTN_tail`: `|LTN z a b| ≤ 2 (Kup + 1)(e^{−xa} − e^{−xb})/x`, `0 ≤ a ≤ b`;
  * `LTN_tail_le`: `|LTN z a b| ≤ 2 (Kup + 1) e^{−xa}/x`;
  * `Cmod_min_sym`: `|a − b| = |b − a|`;
  * in a section with `z`, `Re z > 0`: `LTNn n = LTN z 0 n`, the majorant
    `tailN n = 2 (Kup + 1) e^{−xn}/x` (`tailN_nonneg`, `tailN_dec`, `tailN_cv0`),
    `LTNn_close` (`|LTNn n − LTNn m| ≤ tailN m`, `m ≤ n`), `LTNn_close_sym`, the Cauchy
    property of `Re`, `Im` (`LTNn_Re_cauchy`, `LTNn_Im_cauchy`), the limit `gN` and
    `gN_Re_cv`, `gN_Im_cv`.
  All 12 results and the definitions `LTNn`, `tailN`, `gN` are ported with the same statements
  (`Cauchy_crit` is `CauchySeq`, `Un_cv` is `Tendsto`, the section hypothesis `Hz` is an
  argument). Rocq's `gN` is `R_complete`'s limit of `Re`, `Im`; here `gN z` is
  `limUnder atTop (LTNn z)`, and `gN_Re_cv`/`gN_Im_cv` prove it is that limit.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `gN_eq_gNewman`: for `Re z > 0`, `gN z = TDLean.PNT.gNewman z`, the Laplace transform
    `∫₀^∞ f(t) e^{−zt} dt = (Φ⁻(z + 1) − 1)/(z + 1)` of the repository's Newman proof.
  * `LTN_tail_sharp`, `LTN_tail_le_sharp`: constant `1` instead of `2` (mathlib's
    `intervalIntegral.norm_integral_le_of_norm_le`).
  * `gN_tail_sharp`: `‖gNewman z − LTN z 0 T‖ ≤ (Kup + 1) e^{−xT}/x` for every real `T ≥ 0`.

  FINDINGS. All true, none vacuous (the only hypotheses, `Re z > 0` and `0 ≤ a ≤ b`, are
  satisfiable). The factor `2` is the Re/Im-splitting artifact, as in `LaplaceFull`; the
  file's route (bounding components against a continuous majorant) is not needed with the
  Lebesgue integral. `gN` is not new: `NewmanTransform.LTN_tendsto_gNewman` already gives
  the limit. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPsiR
import TDLean.Spectral.PsiRIntegrable
import TDLean.Spectral.TintCoV
import TDLean.Spectral.CIntegralD
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.NewmanTransform

namespace TDLean.Spectral.NewmanTail

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.ChebyshevPsiR (Kup_pos)
open TDLean.Spectral.NewmanTransform (LTN LTN_eq LTN_split nf_bound Cmod_lintN lintN_eq
  LTN_tendsto_gNewman)

/-- The integrand is dominated by `(Kup + 1) e^{−xt}` for `t ≥ 0`. -/
theorem norm_integrand_le (z : ℂ) (t : ℝ) (Ht : 0 ≤ t) :
    ‖TDLean.PNT.fNewmanC t * Complex.exp (-z * (t : ℂ))‖
      ≤ (Kup + 1) * Real.exp (-(z.re * t)) := by
  rw [← lintN_eq, Cmod_lintN, neg_mul]
  exact mul_le_mul_of_nonneg_right (nf_bound t Ht) (Real.exp_pos _).le

/-- **Sharp tail bound**: `‖LTN z a b‖ ≤ (Kup + 1)(e^{−xa} − e^{−xb})/x`, `x = Re z > 0`. -/
theorem LTN_tail_sharp (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hz : 0 < z.re) :
    ‖LTN z a b Ha Hab‖
      ≤ (Kup + 1) * (Real.exp (-(z.re * a)) - Real.exp (-(z.re * b))) / z.re := by
  rw [LTN_eq, ← LaplaceFull.integral_Bexp _ _ _ _ Hz.ne']
  refine intervalIntegral.norm_integral_le_of_norm_le Hab
    (Eventually.of_forall fun t ht => norm_integrand_le z t (by linarith [ht.1])) ?_
  exact (continuous_const.mul (LaplaceFull.continuous_exp_neg_scaled _)).intervalIntegrable _ _

/-- ORACLE: spectral-theory/NewmanTail.v : LTN_tail.
`‖LTN z a b‖ ≤ 2 ((Kup + 1)(e^{−xa} − e^{−xb})/x)`, `x = Re z > 0` (sharp: `LTN_tail_sharp`). -/
theorem LTN_tail (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hz : 0 < z.re) :
    ‖LTN z a b Ha Hab‖
      ≤ 2 * ((Kup + 1) * (Real.exp (-(z.re * a)) - Real.exp (-(z.re * b))) / z.re) := by
  have h := LTN_tail_sharp z a b Ha Hab Hz
  have h0 := (norm_nonneg _).trans h
  linarith

/-- Sharp form of `LTN_tail_le`: `‖LTN z a b‖ ≤ (Kup + 1) e^{−xa}/x`. -/
theorem LTN_tail_le_sharp (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hz : 0 < z.re) :
    ‖LTN z a b Ha Hab‖ ≤ (Kup + 1) * Real.exp (-(z.re * a)) / z.re := by
  refine (LTN_tail_sharp z a b Ha Hab Hz).trans ?_
  have := Real.exp_pos (-(z.re * b))
  have := Kup_pos
  gcongr
  linarith

/-- ORACLE: spectral-theory/NewmanTail.v : LTN_tail_le.
`‖LTN z a b‖ ≤ 2 (Kup + 1) e^{−xa}/x`, `x = Re z > 0`. -/
theorem LTN_tail_le (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hz : 0 < z.re) :
    ‖LTN z a b Ha Hab‖ ≤ 2 * (Kup + 1) * Real.exp (-(z.re * a)) / z.re := by
  have h := LTN_tail_le_sharp z a b Ha Hab Hz
  have h0 := (norm_nonneg _).trans h
  rw [show 2 * (Kup + 1) * Real.exp (-(z.re * a)) / z.re
      = 2 * ((Kup + 1) * Real.exp (-(z.re * a)) / z.re) by ring]
  linarith

/-! ## The full transform `gN`, as the `T → ∞` limit -/

/-- ORACLE: spectral-theory/NewmanTail.v : Cmod_min_sym. `‖a − b‖ = ‖b − a‖`. -/
theorem Cmod_min_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-- ORACLE (definition): spectral-theory/NewmanTail.v : LTNn. `LTN z 0 n`. -/
noncomputable def LTNn (z : ℂ) (n : ℕ) : ℂ := LTN z 0 n le_rfl n.cast_nonneg

/-- ORACLE (definition): spectral-theory/NewmanTail.v : tailN. `2 (Kup + 1) e^{−xn}/x`. -/
noncomputable def tailN (z : ℂ) (n : ℕ) : ℝ := 2 * (Kup + 1) * Real.exp (-(z.re * n)) / z.re

/-- ORACLE: spectral-theory/NewmanTail.v : tailN_nonneg. -/
theorem tailN_nonneg (z : ℂ) (Hz : 0 < z.re) (n : ℕ) : 0 ≤ tailN z n := by
  have := Kup_pos
  unfold tailN; positivity

/-- ORACLE: spectral-theory/NewmanTail.v : tailN_dec. -/
theorem tailN_dec (z : ℂ) (Hz : 0 < z.re) (m n : ℕ) (Hmn : m ≤ n) : tailN z n ≤ tailN z m := by
  have := Kup_pos
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.2 Hmn
  unfold tailN
  gcongr

/-- ORACLE: spectral-theory/NewmanTail.v : tailN_cv0. -/
theorem tailN_cv0 (z : ℂ) (Hz : 0 < z.re) : Tendsto (tailN z) atTop (𝓝 0) := by
  have h := LaplaceFull.exp_neg_cv0 _
    (LaplaceFull.cv_infty_scal_pos z.re Hz _ LaplaceFull.cv_infty_INR_loc)
  have h2 := (h.const_mul (2 * (Kup + 1))).div_const z.re
  simpa [tailN] using h2

/-- ORACLE: spectral-theory/NewmanTail.v : LTNn_close.
`‖LTNn n − LTNn m‖ ≤ tailN m` for `m ≤ n`. -/
theorem LTNn_close (z : ℂ) (Hz : 0 < z.re) (m n : ℕ) (Hmn : m ≤ n) :
    ‖LTNn z n - LTNn z m‖ ≤ tailN z m := by
  have Hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 Hmn
  have Hsplit := LTN_split z 0 m n le_rfl m.cast_nonneg m.cast_nonneg Hmn' n.cast_nonneg
  have Heq : LTNn z n - LTNn z m = LTN z m n m.cast_nonneg Hmn' := by
    unfold LTNn; rw [← Hsplit]; ring
  rw [Heq]
  exact LTN_tail_le z m n _ _ Hz

/-- ORACLE: spectral-theory/NewmanTail.v : LTNn_close_sym. -/
theorem LTNn_close_sym (z : ℂ) (Hz : 0 < z.re) (m n : ℕ) :
    ‖LTNn z m - LTNn z n‖ ≤ tailN z (min m n) := by
  rcases le_total m n with h | h
  · rw [Cmod_min_sym, min_eq_left h]; exact LTNn_close z Hz m n h
  · rw [min_eq_right h]; exact LTNn_close z Hz n m h

/-- `LTNn z n → gNewman z` (`NewmanTransform.LTN_tendsto_gNewman`). -/
theorem LTNn_tendsto (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (LTNn z) atTop (𝓝 (TDLean.PNT.gNewman z)) :=
  LTN_tendsto_gNewman z Hz

/-- ORACLE: spectral-theory/NewmanTail.v : LTNn_Re_cauchy. -/
theorem LTNn_Re_cauchy (z : ℂ) (Hz : 0 < z.re) : CauchySeq fun n => (LTNn z n).re :=
  ((Complex.continuous_re.tendsto _).comp (LTNn_tendsto z Hz)).cauchySeq

/-- ORACLE: spectral-theory/NewmanTail.v : LTNn_Im_cauchy. -/
theorem LTNn_Im_cauchy (z : ℂ) (Hz : 0 < z.re) : CauchySeq fun n => (LTNn z n).im :=
  ((Complex.continuous_im.tendsto _).comp (LTNn_tendsto z Hz)).cauchySeq

/-- ORACLE (definition): spectral-theory/NewmanTail.v : gN.
The limit of `LTNn z` (Rocq: `R_complete` limits of `Re`, `Im`); `gN_eq_gNewman`. -/
noncomputable def gN (z : ℂ) : ℂ := limUnder atTop (LTNn z)

/-- **`gN` is Newman's `g`**: `gN z = TDLean.PNT.gNewman z` for `Re z > 0`. -/
theorem gN_eq_gNewman (z : ℂ) (Hz : 0 < z.re) : gN z = TDLean.PNT.gNewman z :=
  (LTNn_tendsto z Hz).limUnder_eq

/-- `LTNn z → gN z` for `Re z > 0`. -/
theorem gN_cv (z : ℂ) (Hz : 0 < z.re) : Tendsto (LTNn z) atTop (𝓝 (gN z)) := by
  rw [gN_eq_gNewman z Hz]; exact LTNn_tendsto z Hz

/-- ORACLE: spectral-theory/NewmanTail.v : gN_Re_cv. -/
theorem gN_Re_cv (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (fun n => (LTNn z n).re) atTop (𝓝 (gN z).re) :=
  (Complex.continuous_re.tendsto _).comp (gN_cv z Hz)

/-- ORACLE: spectral-theory/NewmanTail.v : gN_Im_cv. -/
theorem gN_Im_cv (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (fun n => (LTNn z n).im) atTop (𝓝 (gN z).im) :=
  (Complex.continuous_im.tendsto _).comp (gN_cv z Hz)

/-- **Sharp tail of the full transform**: `‖gNewman z − LTN z 0 T‖ ≤ (Kup + 1) e^{−xT}/x`
for `x = Re z > 0`, every real `T ≥ 0`. -/
theorem gN_tail_sharp (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (HT : 0 ≤ T) :
    ‖TDLean.PNT.gNewman z - LTN z 0 T le_rfl HT‖
      ≤ (Kup + 1) * Real.exp (-(z.re * T)) / z.re := by
  have hlim : Tendsto (fun n => ‖LTNn z n - LTN z 0 T le_rfl HT‖) atTop
      (𝓝 ‖TDLean.PNT.gNewman z - LTN z 0 T le_rfl HT‖) :=
    ((LTNn_tendsto z Hz).sub_const _).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
  have hTn : T ≤ n := (Nat.le_ceil T).trans (Nat.cast_le.2 hn)
  have Hsplit := LTN_split z 0 T n le_rfl HT HT hTn n.cast_nonneg
  have Heq : LTNn z n - LTN z 0 T le_rfl HT = LTN z T n HT hTn := by
    unfold LTNn; rw [← Hsplit]; ring
  rw [Heq]
  exact LTN_tail_le_sharp z T n HT hTn Hz

end TDLean.Spectral.NewmanTail
