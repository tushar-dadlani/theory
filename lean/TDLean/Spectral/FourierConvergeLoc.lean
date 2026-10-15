/-
  TDLean.Spectral.FourierConvergeLoc

  ORACLE: spectral-theory/FourierConvergeLoc.v

  WHAT IS PROVED. The interval-restricted pointwise Fourier convergence: for continuous
  `f : ℝ → ℝ`, a point `x` and a `C1_fun` `g` with `g(y) · sin((x − y)/2) = f(y) − f(x)`
  only for `y ∈ [−π, π]`, the Fourier partial sums satisfy `S_N f(x) → f(x)`
  (`fourier_pointwise_loc`). All 3 Rocq results are ported: `prdg_loc` (integrability of
  `|g'|`, a witness), `integral_expand_loc` (the localised integral as a Riemann–Lebesgue
  combination) and `fourier_pointwise_loc`.

  RELATION TO THE REPOSITORY. This is exactly the strengthening already recorded beyond Rocq in
  `FourierConverge` (`integral_expand_on`, `fourier_pointwise_on`); the Rocq file duplicates
  ~40 lines of `FourierConverge.v`, the port reuses those two theorems. `Un_cv` is
  `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`; the Rocq-shaped `fourier_pointwise_loc_Un_cv`
  is also given); `RiemannInt (ri_gcos …)` is a mathlib interval integral.

  BEYOND ROCQ. `fourier_pointwise_loc_integral`: the conclusion with the Fourier coefficients
  written as mathlib interval integrals. `Hg_loc_of_global`: the global hypothesis of
  `FourierConverge.fourier_pointwise` implies the local one. `loc_strictly_weaker`: the local
  hypothesis is strictly weaker — for `f(y) = y sin(−y/2) + max(0, y − π)`, `x = 0`, the
  local identity holds with `g(y) = y`, but no `C1_fun` satisfies the global one (at `y = 2π`
  the sine vanishes while `f(2π) − f(0) = π`).

  FINDINGS. True as stated, not vacuous (`fourier_pointwise_loc_cos`: the hypothesis holds for
  `f = cos`). The section hypothesis `Cf` is only needed to form `S_N f` (the Rocq
  integrability witnesses); `integral_expand_loc` holds without it (`integral_expand_on`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierConverge

namespace TDLean.Spectral.FourierConvergeLoc

open Real Filter Topology
open TDLean.Spectral.FourierRL (C1_fun)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt)
open TDLean.Spectral.FourierKernelRep (SN)
open TDLean.Spectral.FourierLocalize (ri_diffD)
open TDLean.Spectral.FourierConverge (HabPI integral_expand_on fourier_pointwise_on)

/-- ORACLE: spectral-theory/FourierConvergeLoc.v : prdg_loc.
`|g'|` is Riemann integrable on `[−π, π]` (automatic: `g'` is continuous). -/
noncomputable def prdg_loc (g : C1_fun) :
    Riemann_integrable (fun t => |deriv g.c1 t|) (-π) π :=
  FourierConverge.prdg g

/-- ORACLE: spectral-theory/FourierConvergeLoc.v : integral_expand_loc.
With `g(y) sin((x−y)/2) = f(y) − f(x)` on `[−π, π]` only:
`∫_{−π}^{π} (f(y) − f(x)) D_N(x−y) dy
  = sin((N+½)x) ∫ g cos((N+½)·) − cos((N+½)x) ∫ g sin((N+½)·)`. -/
theorem integral_expand_loc (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg_loc : ∀ y, -π ≤ y ∧ y ≤ π → g.c1 y * sin ((x - y) / 2) = f y - f x) (N : ℕ) :
    RiemannInt (ri_diffD f Cf N x)
      = sin (((N : ℝ) + 2⁻¹) * x) * (∫ y in -π..π, g.c1 y * cos (((N : ℝ) + 2⁻¹) * y))
        + (-cos (((N : ℝ) + 2⁻¹) * x))
          * ∫ y in -π..π, g.c1 y * sin (((N : ℝ) + 2⁻¹) * y) := by
  rw [RiemannInt.RiemannInt_eq, integral_expand_on f x g (fun y hy => Hg_loc y hy) N]

/-- ORACLE: spectral-theory/FourierConvergeLoc.v : fourier_pointwise_loc.
**`S_N f(x) → f(x)`** for continuous `f` and a C¹ `g` with
`g(y) · sin((x−y)/2) = f(y) − f(x)` for `y ∈ [−π, π]`. -/
theorem fourier_pointwise_loc (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg_loc : ∀ y, -π ≤ y ∧ y ≤ π → g.c1 y * sin ((x - y) / 2) = f y - f x) :
    Tendsto (fun N => SN f Cf N x) atTop (𝓝 (f x)) :=
  fourier_pointwise_on f Cf x g fun y hy => Hg_loc y hy

/-- `fourier_pointwise_loc` in the Rocq `Un_cv` form. -/
theorem fourier_pointwise_loc_Un_cv (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg_loc : ∀ y, -π ≤ y ∧ y ≤ π → g.c1 y * sin ((x - y) / 2) = f y - f x) :
    CoqReals.Un_cv (fun N => SN f Cf N x) (f x) :=
  (CoqReals.Un_cv_iff _ _).mpr (fourier_pointwise_loc f Cf x g Hg_loc)

/-- `fourier_pointwise_loc` over mathlib's integrals: the partial sums with coefficients
`π⁻¹ ∫_{−π}^{π} f(y) cos(ky) dy`, `π⁻¹ ∫_{−π}^{π} f(y) sin(ky) dy` tend to `f(x)`. -/
theorem fourier_pointwise_loc_integral (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg_loc : ∀ y, -π ≤ y ∧ y ≤ π → g.c1 y * sin ((x - y) / 2) = f y - f x) :
    Tendsto (fun N : ℕ => (π⁻¹ * ∫ y in -π..π, f y) / 2 + ∑ k ∈ Finset.Icc 1 N,
        ((π⁻¹ * ∫ y in -π..π, f y * cos (k * y)) * cos (k * x)
          + (π⁻¹ * ∫ y in -π..π, f y * sin (k * y)) * sin (k * x))) atTop (𝓝 (f x)) :=
  FourierConverge.fourier_pointwise_integral f Cf x g fun y hy => Hg_loc y hy

/-- The global localiser identity of `FourierConverge.fourier_pointwise` implies the local one,
so `fourier_pointwise_loc` contains `fourier_pointwise`. -/
theorem Hg_loc_of_global (f : ℝ → ℝ) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y, g.c1 y * sin ((x - y) / 2) = f y - f x) :
    ∀ y, -π ≤ y ∧ y ≤ π → g.c1 y * sin ((x - y) / 2) = f y - f x :=
  fun y _ => Hg y

/-- The local hypothesis is strictly weaker than the global one: an explicit continuous `f`
admits a local C¹ localiser at `x = 0` but no global one. -/
theorem loc_strictly_weaker : ∃ f : ℝ → ℝ, Continuous f ∧ ∃ g : C1_fun,
    (∀ y, -π ≤ y ∧ y ≤ π → g.c1 y * sin ((0 - y) / 2) = f y - f 0) ∧
    ∀ g' : C1_fun, ¬ ∀ y, g'.c1 y * sin ((0 - y) / 2) = f y - f 0 := by
  refine ⟨fun y => y * sin ((0 - y) / 2) + max 0 (y - π), by fun_prop,
    C1_fun.ofContDiff (fun y => y) contDiff_id, fun y hy => ?_, fun g' h => ?_⟩
  · change y * sin ((0 - y) / 2) = _
    have h1 : max 0 (y - π) = 0 := max_eq_left (by linarith [hy.2])
    have h2 : max (0 : ℝ) (0 - π) = 0 := max_eq_left (by linarith [pi_pos])
    simp only [h1, h2]; simp
  · have e := h (2 * π)
    have hs : sin ((0 - 2 * π) / 2) = 0 := by
      rw [show (0 - 2 * π) / 2 = -π by ring, sin_neg, sin_pi, neg_zero]
    have h1 : max (0 : ℝ) (2 * π - π) = π := by
      rw [max_eq_right (by linarith [pi_pos])]; ring
    have h2 : max (0 : ℝ) (0 - π) = 0 := max_eq_left (by linarith [pi_pos])
    simp only [hs, h1, h2, mul_zero, zero_add] at e
    simp at e
    exact pi_pos.ne' e.symm

/-- Non-vacuity: the local hypothesis holds for `f = cos`, so `S_N cos(x) → cos x`. -/
theorem fourier_pointwise_loc_cos (x : ℝ) :
    Tendsto (fun N => SN cos continuous_cos N x) atTop (𝓝 (cos x)) :=
  fourier_pointwise_loc cos continuous_cos x (FourierConverge.cosLocaliser x)
    (Hg_loc_of_global _ _ _ (FourierConverge.cosLocaliser_spec x))

end TDLean.Spectral.FourierConvergeLoc
