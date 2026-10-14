/-
  TDLean.Spectral.FourierHadamard

  ORACLE: spectral-theory/FourierHadamard.v

  WHAT IS PROVED. For the `2π`-periodic representative `ftil t u = Θ_t(u/2π)` (`t > 0`,
  `GaussPeriodDeriv2.ftil`, with derivatives `ftil1`, `ftil2`), the Hadamard factor
  `had y = ∫₀¹ ftil'(s·y) ds` (`had`, through the Riemann witness `pr_had`) satisfies
  `had y · y = ftil y − ftil 0` (`had_id`, FTC), is differentiable with
  `had' y = ∫₀¹ s·ftil''(s·y) ds` (`had_deriv`, local Leibniz rule with the Taylor remainder
  `|ftil'(a+k) − ftil'(a) − k ftil''(a)| ≤ L k²` from `ftil''` Lipschitz, `taylor2`), and
  `had'` is continuous (`had'_cont`); packaged as a `C¹` function (`hadC1`, `hadC1_val`).
  Helpers: `abs_le_interval`, `loclip_cont` (locally Lipschitz at `u` ⇒ continuous at `u`),
  `dlin`, `ftil2_cont`, continuity of the integrands (`cont_ftil1_lin`, `cont_ftil2_lin`,
  `cont_hd`, `cont_scal`, `cont_sq2`), the witnesses `pr_had`, `pr_hd`, `pr_scal`, and
  `had_cont`. All 18 Rocq results (incl. the 3 witness lemmas) and the definitions
  `had`, `had'`, `hadC1` are ported.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is `ContinuousAt`,
  `continuity` is `Continuous` (`CoqReals`); Rocq `Riemann_integrable` witnesses (a `Type`)
  are `noncomputable def`s built by `GaussDerivValue.riemann_integrable_of_continuous`, and
  `RiemannInt` of any witness is the interval integral (`RiemannInt.RiemannInt_eq`;
  `had_eq`, `had'_eq`). The section variable `t` is explicit; Rocq's `Ht` arguments of `ftil`
  disappear (wave 10 convention), `0 < t` is assumed where used. `C1_fun` is
  `FourierRL.C1_fun` (`= ContDiff ℝ 1`).

  MATHLIB IDENTIFICATIONS.
  * `had_eq_dslope`: `had y = dslope (ftil t) 0 y` — mathlib's slope function with its
    removable singularity filled by the derivative (`(ftil y − ftil 0)/y` for `y ≠ 0`,
    `ftil' 0` at `0`). So `had` is exactly the removable-singularity factor the Rocq header
    describes.
  * `contDiff_had : ContDiff ℝ 1 had` (`FourierRL.C1_fun.contDiff` of `hadC1`).
  * `taylor2` is `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` (the mean value
    inequality) applied to `x ↦ ftil1 x − x·ftil2 a`; `had'_cont` is
    `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`; `had_deriv` is
    `LeibnizInterval.leibniz_interval_local`.

  FINDINGS. All true as stated; nothing vacuous. The Rocq proof of `had'_cont` (Lipschitz
  under the integral) is replaced by joint continuity of the integrand. Rocq "no new axioms
  (classical Reals only)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussPeriodDeriv2
import TDLean.Spectral.GaussPeriodLip
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.GaussFull
import TDLean.Spectral.GaussPiValue
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.LeibnizInterval
import TDLean.Spectral.GaussDerivValue
import TDLean.Spectral.FourierRL
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace TDLean.Spectral.FourierHadamard

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.GaussPeriodDeriv2 (ftil ftil1 ftil2 ftil_C1 ftil_C2 ftil1_cont)
open TDLean.Spectral.GaussPeriodLip (ftil2_lip)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)

/-! ## Generic helpers -/

/-- ORACLE: spectral-theory/FourierHadamard.v : abs_le_interval. -/
theorem abs_le_interval (a b : ℝ) (h : |a| ≤ b) : -b ≤ a ∧ a ≤ b := abs_le.1 h

/-- ORACLE: spectral-theory/FourierHadamard.v : loclip_cont.
Locally Lipschitz at `u` ⇒ continuous at `u`. -/
theorem loclip_cont (f : ℝ → ℝ) (u L d : ℝ) (_hL : 0 ≤ L) (hd : 0 < d)
    (hlip : ∀ x, |x - u| < d → |f x - f u| ≤ L * |x - u|) : ContinuousAt f u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min d (ε / (|L| + 1)), lt_min hd (by positivity), fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h1 : |x - u| < d := hx.trans_le (min_le_left _ _)
  have h2 : |x - u| < ε / (|L| + 1) := hx.trans_le (min_le_right _ _)
  calc |f x - f u| ≤ L * |x - u| := hlip x h1
    _ ≤ (|L| + 1) * |x - u| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); linarith [le_abs_self L]
    _ < (|L| + 1) * (ε / (|L| + 1)) := by
        apply mul_lt_mul_of_pos_left h2; positivity
    _ = ε := by field_simp

section Had

variable (t : ℝ)

/-- ORACLE: spectral-theory/FourierHadamard.v : dlin. `d/ds (s·y) = y`. -/
theorem dlin (y s : ℝ) : HasDerivAt (fun s => s * y) y s := by
  simpa using (hasDerivAt_id s).mul_const y

/-- ORACLE: spectral-theory/FourierHadamard.v : ftil2_cont.
`ftil''` is continuous (it is locally Lipschitz). -/
theorem ftil2_cont (Ht : 0 < t) : Continuous (ftil2 t) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  obtain ⟨L, hL0, hLip⟩ := ftil2_lip t Ht (|u| + 1) (by positivity)
  refine loclip_cont (ftil2 t) u L 1 hL0 one_pos fun x hx => hLip x u ?_ ?_
  · have := abs_sub_abs_le_abs_sub x u
    exact abs_le.1 (by linarith)
  · exact abs_le.1 (by linarith)

/-- ORACLE: spectral-theory/FourierHadamard.v : cont_ftil1_lin. -/
theorem cont_ftil1_lin (Ht : 0 < t) (y : ℝ) : Continuous fun s => ftil1 t (s * y) :=
  (ftil1_cont t Ht).comp (continuous_id.mul continuous_const)

/-- ORACLE: spectral-theory/FourierHadamard.v : cont_ftil2_lin. -/
theorem cont_ftil2_lin (Ht : 0 < t) (y : ℝ) : Continuous fun s => ftil2 t (s * y) :=
  (ftil2_cont t Ht).comp (continuous_id.mul continuous_const)

/-- ORACLE: spectral-theory/FourierHadamard.v : cont_hd. -/
theorem cont_hd (Ht : 0 < t) (y : ℝ) : Continuous fun s => s * ftil2 t (s * y) :=
  continuous_id.mul (cont_ftil2_lin t Ht y)

/-- ORACLE: spectral-theory/FourierHadamard.v : cont_scal. -/
theorem cont_scal (Ht : 0 < t) (y : ℝ) : Continuous fun s => y * ftil1 t (s * y) :=
  continuous_const.mul (cont_ftil1_lin t Ht y)

omit t in
/-- ORACLE: spectral-theory/FourierHadamard.v : cont_sq2. -/
theorem cont_sq2 : Continuous fun s : ℝ => s ^ 2 := continuous_pow 2

variable (Ht : 0 < t)

/-- ORACLE: spectral-theory/FourierHadamard.v : pr_had. (Riemann witness, a `Type`.) -/
noncomputable def pr_had (y : ℝ) : Riemann_integrable (fun s => ftil1 t (s * y)) 0 1 :=
  GaussDerivValue.riemann_integrable_of_continuous (cont_ftil1_lin t Ht y) 0 1

/-- ORACLE: spectral-theory/FourierHadamard.v : pr_hd. (Riemann witness, a `Type`.) -/
noncomputable def pr_hd (y : ℝ) : Riemann_integrable (fun s => s * ftil2 t (s * y)) 0 1 :=
  GaussDerivValue.riemann_integrable_of_continuous (cont_hd t Ht y) 0 1

/-- ORACLE: spectral-theory/FourierHadamard.v : pr_scal. (Riemann witness, a `Type`.) -/
noncomputable def pr_scal (y : ℝ) : Riemann_integrable (fun s => y * ftil1 t (s * y)) 0 1 :=
  GaussDerivValue.riemann_integrable_of_continuous (cont_scal t Ht y) 0 1

/-- ORACLE (definition): spectral-theory/FourierHadamard.v : had. `∫₀¹ ftil'(s y) ds`. -/
noncomputable def had (y : ℝ) : ℝ := RiemannInt (pr_had t Ht y)

/-- ORACLE (definition): spectral-theory/FourierHadamard.v : had'. `∫₀¹ s·ftil''(s y) ds`. -/
noncomputable def had' (y : ℝ) : ℝ := RiemannInt (pr_hd t Ht y)

theorem had_eq (y : ℝ) : had t Ht y = ∫ s in (0 : ℝ)..1, ftil1 t (s * y) := RiemannInt_eq _

theorem had'_eq (y : ℝ) : had' t Ht y = ∫ s in (0 : ℝ)..1, s * ftil2 t (s * y) :=
  RiemannInt_eq _

/-- ORACLE: spectral-theory/FourierHadamard.v : had_id. `had y · y = ftil y − ftil 0`. -/
theorem had_id (y : ℝ) : had t Ht y * y = ftil t y - ftil t 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => ftil t (s * y)) (y * ftil1 t (s * y)) s := fun s _ => by
    have := (ftil_C1 t Ht (s * y)).comp s (dlin y s)
    rwa [mul_comm] at this
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cont_scal t Ht y).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [one_mul, zero_mul] at hftc
  rw [had_eq, mul_comm, hftc]

include Ht in
/-- ORACLE: spectral-theory/FourierHadamard.v : taylor2.
`|ftil'(a+k) − ftil'(a) − k·ftil''(a)| ≤ L k²` when `ftil''` is `L`-Lipschitz on `[lo, hi]`
(mean value inequality). -/
theorem taylor2 (L a k lo hi : ℝ) (_hL : 0 ≤ L) (ha : lo ≤ a ∧ a ≤ hi)
    (hak : lo ≤ a + k ∧ a + k ≤ hi)
    (hLip : ∀ p q, lo ≤ p ∧ p ≤ hi → lo ≤ q ∧ q ≤ hi →
      |ftil2 t p - ftil2 t q| ≤ L * |p - q|) :
    |ftil1 t (a + k) - ftil1 t a - k * ftil2 t a| ≤ L * k ^ 2 := by
  set g : ℝ → ℝ := fun x => ftil1 t x - x * ftil2 t a
  have hsub : uIcc a (a + k) ⊆ Icc lo hi := uIcc_subset_Icc ⟨ha.1, ha.2⟩ ⟨hak.1, hak.2⟩
  have hg : ∀ x ∈ uIcc a (a + k),
      HasDerivWithinAt g (ftil2 t x - ftil2 t a) (uIcc a (a + k)) x := fun x _ => by
    have := (ftil_C2 t Ht x).sub ((hasDerivAt_id x).mul_const (ftil2 t a))
    simpa [g] using this.hasDerivWithinAt
  have hbd : ∀ x ∈ uIcc a (a + k), ‖ftil2 t x - ftil2 t a‖ ≤ L * |k| := fun x hx => by
    rw [Real.norm_eq_abs]
    have hx' := hsub hx
    refine (hLip x a ⟨hx'.1, hx'.2⟩ ha).trans (mul_le_mul_of_nonneg_left ?_ _hL)
    simpa using abs_sub_left_of_mem_uIcc hx
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbd (convex_uIcc a (a + k))
    left_mem_uIcc right_mem_uIcc
  simp only [g, Real.norm_eq_abs, add_sub_cancel_left] at this
  calc |ftil1 t (a + k) - ftil1 t a - k * ftil2 t a|
      = |ftil1 t (a + k) - (a + k) * ftil2 t a - (ftil1 t a - a * ftil2 t a)| := by ring_nf
    _ ≤ L * |k| * |k| := this
    _ = L * k ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- ORACLE: spectral-theory/FourierHadamard.v : had_deriv. `had' y` is the derivative of
`had` at `y` (local Leibniz rule). -/
theorem had_deriv (y : ℝ) : HasDerivAt (had t Ht) (had' t Ht y) y := by
  obtain ⟨L, hL0, hLip⟩ := ftil2_lip t Ht (|y| + 1) (by positivity)
  refine LeibnizInterval.leibniz_interval_local (fun v s => ftil1 t (s * v))
    (fun w s => s * ftil2 t (s * w)) (fun s => L * s ^ 2) 0 1 y 1 one_pos zero_le_one
    (fun v => cont_ftil1_lin t Ht v) (cont_hd t Ht y) (continuous_const.mul cont_sq2)
    (fun _ _ => by positivity) (fun h s hh hs => ?_) (pr_had t Ht) (pr_hd t Ht y)
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsy : |s * y| ≤ |y| + 1 := by
    rw [abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg y]
  have hsyh : |s * y + s * h| ≤ |y| + 1 := by
    rw [← mul_add, abs_mul, abs_of_nonneg hs0]
    have : |y + h| ≤ |y| + 1 := (abs_add_le y h).trans (by linarith)
    nlinarith [abs_nonneg (y + h)]
  have key := taylor2 t Ht L (s * y) (s * h) (-(|y| + 1)) (|y| + 1) hL0
    (abs_le.1 hsy) (abs_le.1 hsyh)
    (fun p q hp hq => hLip p q ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩)
  calc |ftil1 t (s * (y + h)) - ftil1 t (s * y) - h * (s * ftil2 t (s * y))|
      = |ftil1 t (s * y + s * h) - ftil1 t (s * y) - s * h * ftil2 t (s * y)| := by ring_nf
    _ ≤ L * (s * h) ^ 2 := key
    _ = h ^ 2 * (L * s ^ 2) := by ring

/-- ORACLE: spectral-theory/FourierHadamard.v : had_cont. -/
theorem had_cont : Continuous (had t Ht) :=
  continuous_iff_continuousAt.2 fun y => (had_deriv t Ht y).continuousAt

/-- ORACLE: spectral-theory/FourierHadamard.v : had'_cont. -/
theorem had'_cont : Continuous (had' t Ht) := by
  have : had' t Ht = fun y => ∫ s in (0 : ℝ)..1, s * ftil2 t (s * y) := funext (had'_eq t Ht)
  rw [this]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y s => s * ftil2 t (s * y)) ?_ 0 1
  exact continuous_snd.mul ((ftil2_cont t Ht).comp (continuous_snd.mul continuous_fst))

/-- ORACLE (definition): spectral-theory/FourierHadamard.v : hadC1.
`had` as a `C¹` function (`FourierRL.C1_fun`, the Rocq stdlib record). -/
noncomputable def hadC1 : FourierRL.C1_fun where
  c1 := had t Ht
  diff0 := fun y => (had_deriv t Ht y).differentiableAt
  cont1 := by
    have : deriv (had t Ht) = had' t Ht := funext fun y => (had_deriv t Ht y).deriv
    rw [this]; exact had'_cont t Ht

/-- ORACLE: spectral-theory/FourierHadamard.v : hadC1_val. -/
theorem hadC1_val (y : ℝ) : (hadC1 t Ht).c1 y = had t Ht y := rfl

/-- `had` is `ContDiff ℝ 1`. -/
theorem contDiff_had : ContDiff ℝ 1 (had t Ht) := (hadC1 t Ht).contDiff

/-- **`had` is mathlib's `dslope (ftil t) 0`**: `(ftil y − ftil 0)/y` off `0`, `ftil' 0` at
`0` — the removable-singularity factor. -/
theorem had_eq_dslope (y : ℝ) : had t Ht y = dslope (ftil t) 0 y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [dslope_same, (ftil_C1 t Ht 0).deriv, had_eq]; simp
  · rw [dslope_of_ne _ hy, slope_def_field, sub_zero, eq_div_iff hy, had_id]

end Had

end TDLean.Spectral.FourierHadamard
