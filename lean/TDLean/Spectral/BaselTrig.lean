/-
  TDLean.Spectral.BaselTrig

  ORACLE: spectral-theory/BaselTrig.v

  What the Rocq file proves (over the classical `Reals`). Four results:
  * `gtan_deriv`: `g(x) = sin x − x cos x` has derivative `x sin x` everywhere;
  * `tan_lb`: `x < tan x` on `(0, π/2)` (MVT on `g`);
  * `cot_sq_bounds`: `cot² x < 1/x² < 1 + cot² x` on `(0, π/2)`;
  * `Un_cv_squeeze`: the sandwich theorem for `Un_cv` (sequential limits).

  Transcription. `Rcot x := cos x / sin x` is mathlib's `Real.cot` (`Rcot_eq_cot`);
  `derivable_pt_lim` is `HasDerivAt`; `Un_cv a L` is `Tendsto a atTop (𝓝 L)`.

  mathlib identifications. `tan_lb` is `Real.lt_tan`; it is reproved here by the Coq route
  (strict monotonicity of `g` from its positive derivative) as `tan_lb`, and the agreement
  with `Real.lt_tan` is immediate. `Un_cv_squeeze` is `tendsto_of_tendsto_of_tendsto_of_le_of_le`.
  `1 + cot² x = 1 / sin² x` (`one_add_cot_sq`).

  Findings. All four statements are correct as stated. The header's claim that these bounds,
  "with Σcot² = m(2m−1)/3", squeeze `Σ 1/k²` to `π²/6` is not carried out in this file
  (neither the cotangent sum nor any Basel limit appears). No `Admitted`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic

namespace TDLean.Spectral.BaselTrig

open Real Filter Topology

/-- Coq `Rcot x = cos x / sin x`. -/
noncomputable def Rcot (x : ℝ) : ℝ := cos x / sin x

theorem Rcot_eq_cot (x : ℝ) : Rcot x = Real.cot x := (Real.cot_eq_cos_div_sin x).symm

/-- Coq `gtan x = sin x − x cos x`. -/
noncomputable def gtan (x : ℝ) : ℝ := sin x - x * cos x

/-- ORACLE: spectral-theory/BaselTrig.v : gtan_deriv.
    `d/dx (sin x − x cos x) = x sin x`. -/
theorem gtan_deriv (x : ℝ) : HasDerivAt gtan (x * sin x) x := by
  have h := (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))
  convert h using 1
  simp only [id, one_mul]
  ring

/-- ORACLE: spectral-theory/BaselTrig.v : tan_lb.
    `x < tan x` on `(0, π/2)`, proved as in Coq: `g = sin − id·cos` is strictly increasing on
    `[0, π/2]` because `g' = x sin x > 0` inside, so `x cos x < sin x`. -/
theorem tan_lb (x : ℝ) (hx : 0 < x) (hx2 : x < π / 2) : x < tan x := by
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx2⟩
  have hmono : StrictMonoOn gtan (Set.Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) ?_ ?_
    · exact fun y _ => (gtan_deriv y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(gtan_deriv y).deriv]
      exact mul_pos hy.1 (sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, pi_pos]))
  have hg := hmono ⟨le_refl 0, by linarith [pi_pos]⟩ ⟨hx.le, hx2.le⟩ hx
  simp only [gtan, sin_zero, zero_mul, sub_zero] at hg
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos]
  linarith

/-- Agreement with mathlib: `tan_lb` is `Real.lt_tan`. -/
theorem tan_lb_eq_mathlib (x : ℝ) (hx : 0 < x) (hx2 : x < π / 2) : x < tan x :=
  Real.lt_tan hx hx2

theorem one_add_cot_sq {x : ℝ} (hs : sin x ≠ 0) : 1 + Rcot x ^ 2 = 1 / sin x ^ 2 := by
  unfold Rcot
  field_simp
  linarith [sin_sq_add_cos_sq x]

/-- ORACLE: spectral-theory/BaselTrig.v : cot_sq_bounds.
    `cot² x < 1/x² < 1 + cot² x` for `0 < x < π/2`. -/
theorem cot_sq_bounds (x : ℝ) (hx : 0 < x) (hx2 : x < π / 2) :
    Rcot x ^ 2 < 1 / x ^ 2 ∧ 1 / x ^ 2 < 1 + Rcot x ^ 2 := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx2⟩
  have hsx : sin x < x := sin_lt hx
  have htx := tan_lb x hx hx2
  have hxc : x * cos x < sin x := by
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htx; exact htx
  refine ⟨?_, ?_⟩
  · unfold Rcot
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have h0 : 0 ≤ x * cos x := by positivity
    nlinarith
  · rw [one_add_cot_sq hsin.ne']
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith

/-- ORACLE: spectral-theory/BaselTrig.v : Un_cv_squeeze.
    The sandwich theorem for real sequences. -/
theorem Un_cv_squeeze (a b c : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (hc : Tendsto c atTop (𝓝 L)) (hbnd : ∀ n, a n ≤ b n ∧ b n ≤ c n) :
    Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc (fun n => (hbnd n).1) (fun n => (hbnd n).2)

end TDLean.Spectral.BaselTrig
