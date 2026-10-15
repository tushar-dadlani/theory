/-
  TDLean.Spectral.CWalk

  ORACLE: spectral-theory/CWalk.v

  WHAT THE ROCQ FILE PROVES. For `F` pointwise continuous and holomorphic on `{Re > 0}`:
  * `walk_step`: if `F = 0` on the disc `|z − (a + i y₀)| < a/7` and `|y₁ − y₀| < a/14`, then
    `F = 0` on `|z − (a + i y₁)| < a/7` (one application of `CScaledDisk.scaled_disk_zero`);
  * `walk_to`: iterating, `F = 0` on the disc of radius `a/7` around every interpolation point
    `a + i (i/N) y` of the vertical segment `[a, a + i y]`, when `|y| < N a/14`;
  * `reach`: if `F(s) = 0` for every real `s > 0`, then `F w = 0` for every `Re w > 0`
    (seed disc from `CRealDisk.real_disk_zero`, then walk up to `w`).
  All three are ported with the same statements (Rocq's section variables become arguments).

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv F z d` is `HasDerivAt F d z`, `Cmod` the norm,
  `mkC a y` is `⟨a, y⟩ : ℂ`, `INR` the cast `ℕ → ℝ`, `Rabs` is `|·|`. The ε–δ continuity
  hypothesis is kept literally; it is never needed (holomorphy implies it).

  MATHLIB IDENTIFICATION. `reach` is the identity theorem on the convex half-plane:
  `reach_of_real_interval` derives it (and more) from `CRealDisk.real_halfplane_zero`, i.e.
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`.

  FINDINGS. All three true, none vacuous. `reach` is weaker than the truth: vanishing on *any*
  real interval `(a − δ, a + δ)`, `a > 0`, `δ > 0`, already forces `F = 0` on `{Re > 0}`
  (`reach_of_real_interval`); the finite walk, the radii `a/7`, `a/14` and the continuity
  hypothesis are artifacts of the clamped-tower method. `walk_step`, `walk_to` hold with the
  conclusion "`F = 0` on all of `{Re > 0}`" as well (via `CScaledDisk.halfplane_zero`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CScaledDisk
import TDLean.Spectral.CRealDisk

namespace TDLean.Spectral.CWalk

open Complex

/-- `‖⟨a, y₁⟩ − ⟨a, y₀⟩‖ = |y₁ − y₀|`. -/
theorem norm_vertical (a y0 y1 : ℝ) : ‖(⟨a, y1⟩ : ℂ) - ⟨a, y0⟩‖ = |y1 - y0| := by
  have : (⟨a, y1⟩ : ℂ) - ⟨a, y0⟩ = ((y1 - y0 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- ORACLE: spectral-theory/CWalk.v : walk_step.
One vertical step: the zero-disc of radius `a/7` at `a + i y₀` spreads to `a + i y₁` when
`|y₁ − y₀| < a/14`. -/
theorem walk_step (F : ℂ → ℂ)
    (HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z) (a : ℝ) (Ha : 0 < a) (y0 y1 : ℝ)
    (H0 : ∀ z, ‖z - ⟨a, y0⟩‖ < a / 7 → F z = 0) (Hstep : |y1 - y0| < a / 14) :
    ∀ z, ‖z - ⟨a, y1⟩‖ < a / 7 → F z = 0 := by
  intro z Hz
  refine CScaledDisk.scaled_disk_zero F HFptc HFhol ⟨a, y1⟩ (a / 7) (a / 14) (by linarith)
    (by simp only; linarith) (by linarith) (fun z' hz' => H0 z' ?_) z Hz
  have htri : ‖z' - ⟨a, y0⟩‖ ≤ ‖z' - ⟨a, y1⟩‖ + ‖(⟨a, y1⟩ : ℂ) - ⟨a, y0⟩‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub z' (⟨a, y1⟩ : ℂ) ⟨a, y0⟩
  rw [norm_vertical] at htri
  linarith

/-- ORACLE: spectral-theory/CWalk.v : walk_to.
The walk to the `i`-th interpolation point `a + i (i/N) y` of the segment `[a, a + i y]`. -/
theorem walk_to (F : ℂ → ℂ)
    (HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z) (a : ℝ) (Ha : 0 < a)
    (Hbase : ∀ z, ‖z - ⟨a, 0⟩‖ < a / 7 → F z = 0) (N : ℕ) (HN : 0 < N) (ytarget : ℝ)
    (Hyt : |ytarget| < N * (a / 14)) :
    ∀ i : ℕ, i ≤ N → ∀ z, ‖z - ⟨a, (i : ℝ) / N * ytarget⟩‖ < a / 7 → F z = 0 := by
  have HNr : (0 : ℝ) < N := by exact_mod_cast HN
  intro i
  induction i with
  | zero => intro _ z hz; exact Hbase z (by simpa using hz)
  | succ i ih =>
    intro hi
    refine walk_step F HFptc HFhol a Ha _ _ (ih (by omega)) ?_
    have : ((i + 1 : ℕ) : ℝ) / N * ytarget - (i : ℝ) / N * ytarget = ytarget / N := by
      push_cast; field_simp; ring
    rw [this, abs_div, abs_of_pos HNr, div_lt_iff₀ HNr]
    linarith

/-- ORACLE: spectral-theory/CWalk.v : reach.
If `F` vanishes on the positive real ray, it vanishes on the whole half-plane `{Re > 0}`. -/
theorem reach (F : ℂ → ℂ)
    (HFptc : ∀ z, 0 < z.re → ∀ e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < e)
    (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (Hray : ∀ s : ℝ, 0 < s → F ⟨s, 0⟩ = 0) : ∀ w : ℂ, 0 < w.re → F w = 0 := by
  intro w Hw
  set a := w.re with ha
  have Hbase : ∀ z, ‖z - ⟨a, 0⟩‖ < a / 7 → F z = 0 := by
    intro z hz
    have hz' : ‖z - (a : ℂ)‖ < a / 7 := by
      have : (⟨a, 0⟩ : ℂ) = (a : ℂ) := by apply Complex.ext <;> simp
      rwa [this] at hz
    refine CRealDisk.real_disk_zero F HFptc HFhol a Hw (fun s hs => ?_) z hz'
    have h1 := (abs_lt.1 hs).1
    have : ((s : ℝ) : ℂ) = ⟨s, 0⟩ := by apply Complex.ext <;> simp
    rw [this]; exact Hray s (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (|w.im| / (a / 14))
  have ha14 : 0 < a / 14 := by linarith
  have hbound : |w.im| < ((N + 1 : ℕ) : ℝ) * (a / 14) := by
    rw [div_lt_iff₀ ha14] at hN
    push_cast; nlinarith
  have hNr : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine walk_to F HFptc HFhol a Hw Hbase (N + 1) (by omega) w.im hbound (N + 1) le_rfl w ?_
  rw [div_self hNr, one_mul]
  have : (⟨a, w.im⟩ : ℂ) = w := by apply Complex.ext <;> simp [ha]
  rw [this, sub_self, norm_zero]; linarith

/-- **Honest form.** Vanishing on any real interval `|s − a| < δ` (`a, δ > 0`) already forces
`F = 0` on `{Re > 0}` (identity theorem; no continuity hypothesis, no walk). -/
theorem reach_of_real_interval (F : ℂ → ℂ) (HFhol : ∀ z, 0 < z.re → ∃ d, HasDerivAt F d z)
    (a δ : ℝ) (Ha : 0 < a) (Hδ : 0 < δ) (Hreal : ∀ s : ℝ, |s - a| < δ → F s = 0) :
    ∀ w : ℂ, 0 < w.re → F w = 0 :=
  CRealDisk.real_halfplane_zero F HFhol a δ Ha Hδ Hreal

end TDLean.Spectral.CWalk
