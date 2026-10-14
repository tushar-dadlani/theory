/-
  TDLean.Spectral.FourierLocalizeGauss

  ORACLE: spectral-theory/FourierLocalizeGauss.v

  WHAT IS PROVED. The concrete `C¹` localiser at `x = 0` for the periodised Gaussian
  `ftil t u = Θ_t(u/2π)` (`GaussPeriodDeriv2.ftil`, `t > 0`):
  * glue helpers: `derivable_pt_lim_loceq` (derivatives transfer along functions agreeing on a
    ball), `deriv_0_of_quad` (`|f(a+h) − f a| ≤ C h²` near `0` ⇒ `f'(a) = 0`), `abs_cos1`
    (`|cos u − 1| ≤ u²`), `PI4`;
  * the one-sided `C¹` ramp `q` (`1` on `(−∞, π/2]`, `0` on `[3π/4, ∞)`,
    `(1 + cos(4(w − π/2)))/2` between), its derivative `q'` (`q_lo`, `q_hi`, `q_mid`,
    `q_deriv`, `q_cont`, `q_range`), bundled as `qC1`;
  * `C1_fun` combinators `const_C1`, `scal_C1`, `plus_C1`, `minus_C1`, `mult_C1`, `recip_C1`
    (for a positive function; `recip_dl`, `recip_ct`), `idC1`, `negC1`, `halfC1`, with their
    value lemmas, and `C1d`, `C1dl`, `C1c`;
  * the even cutoff `χ(w) = q(w) q(−w)` (`chi2C1`: `1` on `[−π/2, π/2]`, `0` for
    `|w| ≥ 3π/4`, values in `[0,1]`), the globally positive modification
    `sincmod = sinc·χ + (1 − χ)` (`sinc_mod_pos`; `= sinc` on `[−π/2, π/2]`, `recsinc_eq`), its
    reciprocal `recsincC1`;
  * the localiser `gloc = −2 · had · recsinc(·/2)` (`FourierHadamard.had`) and
    `gloc_identity`: `gloc y · sin((0 − y)/2) = ftil y − ftil 0` for `y ∈ [−π, π]`.
  All 32 Rocq lemmas/theorems and 16 definitions are ported; none pending.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is `ContinuousAt`,
  `continuity` is `Continuous` (`CoqReals`). Rocq's `C1_fun` is `FourierRL.C1_fun`
  (`= ContDiff ℝ 1`, `C1_fun.contDiff`); Rocq `derive (c1 F) (diff0 F)` is `deriv F.c1`
  (`C1d`). The combinators are built with `C1_fun.ofContDiff` from mathlib's `ContDiff`
  closure lemmas, so every value lemma is definitional, as in Rocq. Rocq's `comp_C1`
  (`ChangeOfVariables.v`, a `Definition`; the Lean `ChangeOfVariables.comp_C1` is the
  `ContDiff` fact) is the bundled `compC1` here. `posreal` radii are `0 < d` hypotheses;
  `Rsqr x` is `x ^ 2`. The section variables `t`, `Ht` are explicit arguments.

  MATHLIB IDENTIFICATIONS.
  * `contDiff_gloc`: `ContDiff ℝ 1 (gloc t Ht).c1`; `contDiff_q`: the ramp is `C¹`.
  * `gloc_eq_div` (beyond Rocq): for `y ∈ [−π, π]`, `y ≠ 0`,
    `gloc y = (ftil y − ftil 0) / sin(−y/2)`; with `FourierHadamard.had_eq_dslope`, `gloc` is
    the `C¹` extension of that quotient through `0`.
  * `sinc` is `Real.sinc` (`FourierSincCore.sinc_eq_real_sinc`).
  * `q_cont` is proved with mathlib's `Continuous.if_le` (the Rocq proof is a local Lipschitz
    argument); `abs_cos1` is also `Real.one_sub_sq_div_two_le_cos` with a better constant.

  FINDINGS. All true as stated; nothing vacuous. The Rocq header's localiser factor here is
  the reciprocal `−2/sinc(y/2)` (consistent with the wave-1 finding on `FourierSincCore`).
  Rocq "no new axioms (classical Reals only)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierSincCore
import TDLean.Spectral.FourierSincC1
import TDLean.Spectral.GaussTaylor
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.ChangeOfVariables
import TDLean.Spectral.GaussPeriodDeriv2
import TDLean.Spectral.GaussPeriodLip
import TDLean.Spectral.FourierHadamard

namespace TDLean.Spectral.FourierLocalizeGauss

open Real Filter Topology
open TDLean.Spectral.FourierRL (C1_fun)
open TDLean.Spectral.FourierSincCore (sinc_id sinc_pos)
open TDLean.Spectral.FourierSincC1 (sincC1)
open TDLean.Spectral.FourierHadamard (had hadC1 had_id)
open TDLean.Spectral.GaussPeriodDeriv2 (ftil)

/-! ## Two glue helpers -/

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : derivable_pt_lim_loceq.
If `f = g` on the open ball of radius `d > 0` about `x` and `g` has derivative `l` at `x`, so
does `f`. -/
theorem derivable_pt_lim_loceq (f g : ℝ → ℝ) (x l d : ℝ) (hd : 0 < d)
    (heq : ∀ y, |y - x| < d → f y = g y) (hg : HasDerivAt g l x) : HasDerivAt f l x := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x hd] with y hy
  exact heq y (by simpa [Real.dist_eq] using hy)

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : deriv_0_of_quad.
A quadratic bound `|f(a+h) − f a| ≤ C h²` for `|h| < d` forces `f'(a) = 0`. -/
theorem deriv_0_of_quad (f : ℝ → ℝ) (a C d : ℝ) (hd : 0 < d) (_hC : 0 ≤ C)
    (hb : ∀ h, |h| < d → |f (a + h) - f a| ≤ C * h ^ 2) : HasDerivAt f 0 a := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [smul_zero, sub_zero]
  have hO : (fun h : ℝ => f (a + h) - f a) =O[𝓝 0] (fun h : ℝ => h ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with h hh
    have hh' : |h| < d := by simpa [Real.dist_eq] using hh
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] using hb h hh'
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : abs_cos1. `|cos u − 1| ≤ u²`. -/
theorem abs_cos1 (u : ℝ) : |cos u - 1| ≤ u ^ 2 := by
  have h := TDLean.Spectral.GaussTaylor.cos_taylor_bound 0 u
  simpa using h

/-! ## The one-sided `C¹` ramp `q` -/

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : q.
`1` on `(−∞, π/2]`, `0` on `[3π/4, ∞)`, `(1 + cos(4(w − π/2)))/2` between. -/
noncomputable def q (w : ℝ) : ℝ :=
  if w ≤ π / 2 then 1 else if 3 * π / 4 ≤ w then 0 else (1 + cos (4 * (w - π / 2))) / 2

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : q'. -/
noncomputable def q' (w : ℝ) : ℝ :=
  if w ≤ π / 2 then 0 else if 3 * π / 4 ≤ w then 0 else -2 * sin (4 * (w - π / 2))

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : PI4. -/
theorem PI4 : 0 < π / 4 := by positivity

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : q_lo. -/
theorem q_lo (w : ℝ) (h : w ≤ π / 2) : q w = 1 := by simp [q, h]

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : q_hi. -/
theorem q_hi (w : ℝ) (h : 3 * π / 4 ≤ w) : q w = 0 := by
  have : ¬ w ≤ π / 2 := by linarith [pi_pos]
  simp [q, h, this]

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : q_mid. -/
theorem q_mid (w : ℝ) (h1 : π / 2 < w) (h2 : w < 3 * π / 4) :
    q w = (1 + cos (4 * (w - π / 2))) / 2 := by
  simp [q, not_le.2 h1, not_le.2 h2]

theorem q'_lo (w : ℝ) (h : w ≤ π / 2) : q' w = 0 := by simp [q', h]

theorem q'_hi (w : ℝ) (h : 3 * π / 4 ≤ w) : q' w = 0 := by simp [q', h]

theorem q'_mid (w : ℝ) (h1 : π / 2 < w) (h2 : w < 3 * π / 4) :
    q' w = -2 * sin (4 * (w - π / 2)) := by
  simp [q', not_le.2 h1, not_le.2 h2]

/-- The ramp's middle piece has derivative `−2 sin(4(w − π/2))`. -/
theorem hasDerivAt_mid (w : ℝ) :
    HasDerivAt (fun w => (1 + cos (4 * (w - π / 2))) / 2) (-2 * sin (4 * (w - π / 2))) w := by
  have hin : HasDerivAt (fun w : ℝ => 4 * (w - π / 2)) 4 w := by
    simpa using ((hasDerivAt_id w).sub_const (π / 2)).const_mul 4
  have := ((hin.cos).const_add 1).div_const 2
  convert this using 1; ring

/-- `(1 − cos(4h))/2 ≤ 8h²`. -/
theorem half_one_sub_cos_le (h : ℝ) : (1 - cos (4 * h)) / 2 ≤ 8 * h ^ 2 := by
  have hc := abs_cos1 (4 * h)
  have := neg_abs_le (cos (4 * h) - 1)
  nlinarith

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : q_deriv. -/
theorem q_deriv (w : ℝ) : HasDerivAt q (q' w) w := by
  have hpi := pi_pos
  rcases lt_trichotomy w (π / 2) with hlt | rfl | hgt
  · rw [q'_lo w hlt.le]
    refine derivable_pt_lim_loceq q (fun _ => 1) w 0 (π / 2 - w) (by linarith)
      (fun y hy => q_lo y (by linarith [(abs_lt.1 hy).2])) (hasDerivAt_const w 1)
  · rw [q'_lo _ le_rfl]
    refine deriv_0_of_quad q (π / 2) 8 (π / 4) PI4 (by norm_num) (fun h hh => ?_)
    rw [q_lo (π / 2) le_rfl]
    rcases le_or_gt h 0 with h0 | h0
    · rw [q_lo _ (by linarith)]; simp only [sub_self, abs_zero]; positivity
    · have hh' := (abs_lt.1 hh).2
      rw [q_mid _ (by linarith) (by linarith)]
      have e : 4 * (π / 2 + h - π / 2) = 4 * h := by ring
      rw [e, show (1 + cos (4 * h)) / 2 - 1 = -((1 - cos (4 * h)) / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith [cos_le_one (4 * h)])]
      exact half_one_sub_cos_le h
  · rcases lt_trichotomy w (3 * π / 4) with hlt2 | rfl | hgt3
    · rw [q'_mid w hgt hlt2]
      refine derivable_pt_lim_loceq q _ w _ (min (w - π / 2) (3 * π / 4 - w))
        (lt_min (by linarith) (by linarith)) (fun y hy => ?_) (hasDerivAt_mid w)
      have h1 := min_le_left (w - π / 2) (3 * π / 4 - w)
      have h2 := min_le_right (w - π / 2) (3 * π / 4 - w)
      have := abs_lt.1 hy
      exact q_mid y (by linarith) (by linarith)
    · rw [q'_hi _ le_rfl]
      refine deriv_0_of_quad q (3 * π / 4) 8 (π / 4) PI4 (by norm_num) (fun h hh => ?_)
      rw [q_hi (3 * π / 4) le_rfl]
      rcases le_or_gt 0 h with h0 | h0
      · rw [q_hi _ (by linarith)]; simp only [sub_self, abs_zero]; positivity
      · have hh' := (abs_lt.1 hh).1
        rw [q_mid _ (by linarith) (by linarith)]
        have e : 4 * (3 * π / 4 + h - π / 2) = 4 * h + π := by ring
        rw [e, cos_add_pi, show (1 + -cos (4 * h)) / 2 - 0 = (1 - cos (4 * h)) / 2 by ring,
          abs_of_nonneg (by linarith [cos_le_one (4 * h)])]
        exact half_one_sub_cos_le h
    · rw [q'_hi w hgt3.le]
      exact derivable_pt_lim_loceq q (fun _ => 0) w 0 (w - 3 * π / 4) (by linarith)
        (fun y hy => q_hi y (by linarith [(abs_lt.1 hy).1])) (hasDerivAt_const w 0)

/-! ## `C1_fun` combinators -/

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : C1d.
Rocq `derive (c1 F) (diff0 F) t` is `deriv F.c1 t`. -/
noncomputable def C1d (F : C1_fun) (t : ℝ) : ℝ := deriv F.c1 t

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : C1dl. -/
theorem C1dl (F : C1_fun) (t : ℝ) : HasDerivAt F.c1 (C1d F t) t :=
  (F.diff0 t).hasDerivAt

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : C1c. -/
theorem C1c (F : C1_fun) : Continuous F.c1 := F.diff0.continuous

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : const_C1. -/
noncomputable def const_C1 (c : ℝ) : C1_fun := C1_fun.ofContDiff (fun _ => c) contDiff_const

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : scal_C1. -/
noncomputable def scal_C1 (c : ℝ) (F : C1_fun) : C1_fun :=
  C1_fun.ofContDiff (fun t => c * F.c1 t) (contDiff_const.mul F.contDiff)

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : plus_C1. -/
noncomputable def plus_C1 (F G : C1_fun) : C1_fun :=
  C1_fun.ofContDiff (fun t => F.c1 t + G.c1 t) (F.contDiff.add G.contDiff)

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : minus_C1. -/
noncomputable def minus_C1 (F G : C1_fun) : C1_fun :=
  C1_fun.ofContDiff (fun t => F.c1 t - G.c1 t) (F.contDiff.sub G.contDiff)

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : mult_C1. -/
noncomputable def mult_C1 (F G : C1_fun) : C1_fun :=
  C1_fun.ofContDiff (fun t => F.c1 t * G.c1 t) (F.contDiff.mul G.contDiff)

/-- Rocq's `ChangeOfVariables.comp_C1` (a `Definition` there), bundled: `t ↦ F (g t)`. -/
noncomputable def compC1 (F g : C1_fun) : C1_fun :=
  C1_fun.ofContDiff (fun t => F.c1 (g.c1 t)) (F.contDiff.comp g.contDiff)

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : const_C1_val. -/
theorem const_C1_val (c t : ℝ) : (const_C1 c).c1 t = c := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : scal_C1_val. -/
theorem scal_C1_val (c : ℝ) (F : C1_fun) (t : ℝ) : (scal_C1 c F).c1 t = c * F.c1 t := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : plus_C1_val. -/
theorem plus_C1_val (F G : C1_fun) (t : ℝ) : (plus_C1 F G).c1 t = F.c1 t + G.c1 t := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : minus_C1_val. -/
theorem minus_C1_val (F G : C1_fun) (t : ℝ) : (minus_C1 F G).c1 t = F.c1 t - G.c1 t := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : mult_C1_val. -/
theorem mult_C1_val (F G : C1_fun) (t : ℝ) : (mult_C1 F G).c1 t = F.c1 t * G.c1 t := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : recip_dl. -/
theorem recip_dl (F : C1_fun) (Hpos : ∀ t, 0 < F.c1 t) (t : ℝ) :
    HasDerivAt (fun t => 1 / F.c1 t) ((0 * F.c1 t - C1d F t * 1) / F.c1 t ^ 2) t := by
  have := (hasDerivAt_const t (1 : ℝ)).div (C1dl F t) (Hpos t).ne'
  convert this using 1; ring

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : recip_ct. -/
theorem recip_ct (F : C1_fun) (Hpos : ∀ t, 0 < F.c1 t) :
    Continuous fun t => (0 * F.c1 t - C1d F t * 1) / F.c1 t ^ 2 := by
  have hd : Continuous (C1d F) := F.cont1
  exact ((continuous_const.mul (C1c F)).sub (hd.mul continuous_const)).div
    ((C1c F).pow 2) (fun t => pow_ne_zero 2 (Hpos t).ne')

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : recip_C1. -/
noncomputable def recip_C1 (F : C1_fun) (Hpos : ∀ t, 0 < F.c1 t) : C1_fun :=
  C1_fun.ofContDiff (fun t => 1 / F.c1 t)
    (contDiff_const.div F.contDiff (fun t => (Hpos t).ne'))

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : recip_C1_val. -/
theorem recip_C1_val (F : C1_fun) (Hpos : ∀ t, 0 < F.c1 t) (t : ℝ) :
    (recip_C1 F Hpos).c1 t = 1 / F.c1 t := rfl

/-- The derivative of the bundled reciprocal is the one Rocq's record carries. -/
theorem recip_C1_deriv (F : C1_fun) (Hpos : ∀ t, 0 < F.c1 t) (t : ℝ) :
    C1d (recip_C1 F Hpos) t = (0 * F.c1 t - C1d F t * 1) / F.c1 t ^ 2 :=
  (recip_dl F Hpos t).deriv

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : idC1. -/
noncomputable def idC1 : C1_fun := C1_fun.ofContDiff (fun t => t) contDiff_id

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : negC1. -/
noncomputable def negC1 : C1_fun := C1_fun.ofContDiff (fun t => -t) contDiff_id.neg

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : negC1_val. -/
theorem negC1_val (t : ℝ) : negC1.c1 t = -t := rfl

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : halfC1. -/
noncomputable def halfC1 : C1_fun := scal_C1 (2⁻¹) idC1

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : halfC1_val. -/
theorem halfC1_val (t : ℝ) : halfC1.c1 t = 2⁻¹ * t := rfl

/-! ## `q` is `C¹` -/

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : q_cont. `q'` is continuous
(via `Continuous.if_le`: the pieces agree at `π/2` and `3π/4`). -/
theorem q_cont : Continuous q' := by
  have hpi := pi_pos
  have hin : Continuous fun w : ℝ =>
      if 3 * π / 4 ≤ w then (0 : ℝ) else -2 * sin (4 * (w - π / 2)) := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id ?_
    intro x hx
    rw [← hx, show 4 * (3 * π / 4 - π / 2) = π by ring, sin_pi]; ring
  have : q' = fun w => if w ≤ π / 2 then (0 : ℝ) else
      (if 3 * π / 4 ≤ w then (0 : ℝ) else -2 * sin (4 * (w - π / 2))) := rfl
  rw [this]
  refine Continuous.if_le continuous_const hin continuous_id continuous_const ?_
  intro x hx
  have : ¬ 3 * π / 4 ≤ x := by rw [hx]; linarith
  simp [hx]

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : q_range. -/
theorem q_range (w : ℝ) : 0 ≤ q w ∧ q w ≤ 1 := by
  unfold q
  split_ifs
  · norm_num
  · norm_num
  · constructor <;> linarith [neg_one_le_cos (4 * (w - π / 2)), cos_le_one (4 * (w - π / 2))]

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : qC1. -/
noncomputable def qC1 : C1_fun where
  c1 := q
  diff0 := fun w => (q_deriv w).differentiableAt
  cont1 := by
    have : deriv q = q' := funext fun w => (q_deriv w).deriv
    rw [this]; exact q_cont

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : qC1_val. -/
theorem qC1_val (w : ℝ) : qC1.c1 w = q w := rfl

/-- The ramp is `C¹` (mathlib form). -/
theorem contDiff_q : ContDiff ℝ 1 q := qC1.contDiff

/-! ## The even cutoff `χ` and the positive `sinc` modification -/

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : chi2C1. -/
noncomputable def chi2C1 : C1_fun := mult_C1 qC1 (compC1 qC1 negC1)

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : chi2_val. -/
theorem chi2_val (w : ℝ) : chi2C1.c1 w = q w * q (-w) := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : chi2_1. -/
theorem chi2_1 (w : ℝ) (hw : -(π / 2) ≤ w ∧ w ≤ π / 2) : chi2C1.c1 w = 1 := by
  rw [chi2_val, q_lo w hw.2, q_lo (-w) (by linarith [hw.1])]; ring

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : chi2_0. -/
theorem chi2_0 (w : ℝ) (hw : 3 * π / 4 ≤ w ∨ w ≤ -(3 * π / 4)) : chi2C1.c1 w = 0 := by
  rcases hw with h | h
  · rw [chi2_val, q_hi w h]; ring
  · rw [chi2_val, q_hi (-w) (by linarith)]; ring

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : chi2_range. -/
theorem chi2_range (w : ℝ) : 0 ≤ chi2C1.c1 w ∧ chi2C1.c1 w ≤ 1 := by
  rw [chi2_val]
  obtain ⟨a0, a1⟩ := q_range w
  obtain ⟨b0, b1⟩ := q_range (-w)
  exact ⟨mul_nonneg a0 b0, by nlinarith⟩

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : sincmodC1. -/
noncomputable def sincmodC1 : C1_fun :=
  plus_C1 (mult_C1 sincC1 chi2C1) (minus_C1 (const_C1 1) chi2C1)

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : sincmod_val. -/
theorem sincmod_val (w : ℝ) :
    sincmodC1.c1 w = FourierSincCore.sinc w * chi2C1.c1 w + (1 - chi2C1.c1 w) := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : sinc_mod_pos. -/
theorem sinc_mod_pos (w : ℝ) : 0 < sincmodC1.c1 w := by
  rw [sincmod_val]
  have hpi := pi_pos
  obtain ⟨r0, r1⟩ := chi2_range w
  rcases le_or_gt (3 * π / 4) |w| with hge | hlt
  · have hc : chi2C1.c1 w = 0 := by
      apply chi2_0
      rcases le_or_gt 0 w with h | h
      · left; rwa [abs_of_nonneg h] at hge
      · right; rw [abs_of_neg h] at hge; linarith
    rw [hc]; norm_num
  · have hs : 0 < FourierSincCore.sinc w := by
      have := abs_lt.1 hlt
      exact sinc_pos w (by linarith) (by linarith)
    rcases eq_or_lt_of_le r0 with h | h
    · rw [← h]; norm_num
    · nlinarith

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : recsincC1. -/
noncomputable def recsincC1 : C1_fun := recip_C1 sincmodC1 sinc_mod_pos

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : recsinc_eq. -/
theorem recsinc_eq (w : ℝ) (hw : -(π / 2) ≤ w ∧ w ≤ π / 2) :
    sincmodC1.c1 w = FourierSincCore.sinc w := by
  rw [sincmod_val, chi2_1 w hw]; ring

/-! ## The localiser -/

section Loc

variable (t : ℝ) (Ht : 0 < t)

/-- ORACLE (definition): spectral-theory/FourierLocalizeGauss.v : gloc.
`gloc = −2 · had · recsinc(·/2)`. -/
noncomputable def gloc : C1_fun :=
  scal_C1 (-2) (mult_C1 (hadC1 t Ht) (compC1 recsincC1 halfC1))

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : gloc_val. -/
theorem gloc_val (y : ℝ) :
    (gloc t Ht).c1 y = -2 * (had t Ht y * (1 / sincmodC1.c1 (2⁻¹ * y))) := rfl

/-- ORACLE: spectral-theory/FourierLocalizeGauss.v : gloc_identity.
`gloc y · sin((0 − y)/2) = ftil y − ftil 0` on `[−π, π]`. -/
theorem gloc_identity (y : ℝ) (hy : -π ≤ y ∧ y ≤ π) :
    (gloc t Ht).c1 y * sin ((0 - y) / 2) = ftil t y - ftil t 0 := by
  have hpi := pi_pos
  have hhalf : -(π / 2) ≤ 2⁻¹ * y ∧ 2⁻¹ * y ≤ π / 2 := ⟨by linarith, by linarith⟩
  have hs : 0 < FourierSincCore.sinc (2⁻¹ * y) := sinc_pos _ (by linarith) (by linarith)
  rw [gloc_val, recsinc_eq _ hhalf, ← had_id t Ht y,
    show (0 - y) / 2 = -(2⁻¹ * y) by ring, sin_neg, ← sinc_id (2⁻¹ * y)]
  generalize FourierSincCore.sinc (2⁻¹ * y) = s at hs ⊢
  field_simp

/-- The localiser is `C¹` (mathlib form). -/
theorem contDiff_gloc : ContDiff ℝ 1 (gloc t Ht).c1 := (gloc t Ht).contDiff

/-- Beyond Rocq: off `0` on `[−π, π]`, `gloc` is the quotient `(ftil y − ftil 0)/sin(−y/2)`. -/
theorem gloc_eq_div (y : ℝ) (hy : -π ≤ y ∧ y ≤ π) (hy0 : y ≠ 0) :
    (gloc t Ht).c1 y = (ftil t y - ftil t 0) / sin (-y / 2) := by
  have hpi := pi_pos
  have hsin : sin (-y / 2) ≠ 0 := by
    rw [show -y / 2 = -(2⁻¹ * y) by ring, sin_neg, neg_ne_zero, ← sinc_id]
    have hs : 0 < FourierSincCore.sinc (2⁻¹ * y) :=
      sinc_pos _ (by linarith [hy.1]) (by linarith [hy.2])
    exact mul_ne_zero hs.ne' (by simpa using hy0)
  rw [eq_div_iff hsin, ← gloc_identity t Ht y hy, show (0 - y) / 2 = -y / 2 by ring]

end Loc

end TDLean.Spectral.FourierLocalizeGauss
