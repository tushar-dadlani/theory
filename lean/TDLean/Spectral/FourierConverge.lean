/-
  TDLean.Spectral.FourierConverge

  ORACLE: spectral-theory/FourierConverge.v

  WHAT IS PROVED. Pointwise convergence of the Fourier series under a C¹ Dini localiser:
  for continuous `f : ℝ → ℝ`, a point `x` and a `C1_fun` `g` with
  `g(y) · sin((x − y)/2) = f(y) − f(x)` for all `y`, `S_N f(x) → f(x)` (`fourier_pointwise`).
  The route is the Rocq one: the localisation identity (`FourierLocalize`), the Dirichlet
  closed form `D_N(t) sin(t/2) = sin((N+½)t)` (`DirichletKernel.dirichlet_kernel`), the
  rewrite of the localised integral as a bounded combination of the two C¹ Riemann–Lebesgue
  integrals (`integral_expand`), and `RL_cv`, `RL_cos_cv`. All 7 Rocq results are ported.

  TRANSCRIPTION. `Un_cv` is `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`; the Rocq-shaped
  `fourier_pointwise_Un_cv` is also given), `RiemannInt (ri_gcos …)`/`(ri_gsin …)` are
  mathlib interval integrals (in `FourierRL`/`FourierRLcos` `ri_g*` are integrability facts),
  `INR N + /2` is `(N : ℝ) + 2⁻¹`; the section variables are explicit arguments.

  BEYOND ROCQ.
  * `fourier_pointwise_on`: the localiser identity is only needed for `y ∈ [−π, π]`.
  * `fourier_pointwise_integral`: the conclusion with the Fourier coefficients written as
    mathlib interval integrals.
  * `fourier_pointwise_cos`: non-vacuity — for `f = cos` the localiser exists,
    `g(y) = 2 sin((x+y)/2)`, so the hypothesis is satisfiable for a non-constant `f`.

  FINDINGS. All results true as stated, none vacuous. The Rocq hypothesis `Hg` for *all* real
  `y` silently forces `f(x + 2πk) = f(x)` for every integer `k` (at `y = x + 2πk` the sine
  vanishes); only `y ∈ [−π, π]` is used (`fourier_pointwise_on`). `prdg` (integrability of
  `|g'|`) is automatic, as in `FourierRL`. The construction of `g` from a smooth `f` (the
  removable singularity) remains, as the Rocq trailer says, not done.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierLocalize
import TDLean.Spectral.FourierRLcos
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.FourierConverge

open Real Filter Topology
open TDLean.Spectral.FourierRL (C1_fun RL_cv)
open TDLean.Spectral.FourierRLcos (RL_cos_cv)
open TDLean.Spectral.DirichletKernel (Dsum dirichlet_kernel)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)
open TDLean.Spectral.FourierKernelRep (SN)
open TDLean.Spectral.FourierLocalize (ri_diffD localization_identity)

/-- ORACLE: spectral-theory/FourierConverge.v : RIc.
A continuous function is Riemann integrable on `[−π, π]` (the witness). -/
noncomputable def RIc (g : ℝ → ℝ) (Cg : Continuous g) : Riemann_integrable g (-π) π :=
  FourierLocalize.RIc g Cg

/-- ORACLE: spectral-theory/FourierConverge.v : HabPI. -/
theorem HabPI : -π ≤ π := by linarith [pi_pos]

/-! ## Two convergence atoms -/

/-- ORACLE: spectral-theory/FourierConverge.v : Un_cv_bnd_null.
A sequence bounded by `1` times a null sequence is null. -/
theorem Un_cv_bnd_null (c A : ℕ → ℝ) (Hc : ∀ n, |c n| ≤ 1)
    (HA : Tendsto A atTop (𝓝 0)) : Tendsto (fun n => c n * A n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => ‖A n‖) (fun n => ?_) (by simpa using HA.norm)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Hc n)

/-- ORACLE: spectral-theory/FourierConverge.v : Un_cv_scal0.
A constant times a null sequence is null. -/
theorem Un_cv_scal0 (A : ℕ → ℝ) (k : ℝ) (HA : Tendsto A atTop (𝓝 0)) :
    Tendsto (fun n => k * A n) atTop (𝓝 0) := by
  simpa using HA.const_mul k

/-! ## The localised integral as a Riemann–Lebesgue combination -/

/-- ORACLE: spectral-theory/FourierConverge.v : prdg.
`|g'|` is Riemann integrable on `[−π, π]` (automatic: `g'` is continuous). -/
noncomputable def prdg (g : C1_fun) :
    Riemann_integrable (fun t => |deriv g.c1 t|) (-π) π :=
  riemann_integrable_of_continuousOn HabPI g.cont1.abs.continuousOn

/-- The localised integral as the RL combination, with the localiser identity only on
`[−π, π]` and no continuity of `f`. -/
theorem integral_expand_on (f : ℝ → ℝ) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y ∈ Set.Icc (-π) π, g.c1 y * sin ((x - y) / 2) = f y - f x) (N : ℕ) :
    ∫ y in -π..π, (f y - f x) * Dsum N (x - y)
      = sin (((N : ℝ) + 2⁻¹) * x) * (∫ y in -π..π, g.c1 y * cos (((N : ℝ) + 2⁻¹) * y))
        + (-cos (((N : ℝ) + 2⁻¹) * x))
          * ∫ y in -π..π, g.c1 y * sin (((N : ℝ) + 2⁻¹) * y) := by
  set a : ℝ := (N : ℝ) + 2⁻¹
  have hg := g.diff0.continuous
  have Cu : Continuous fun y => g.c1 y * cos (a * y) := by fun_prop
  have Cv : Continuous fun y => g.c1 y * sin (a * y) := by fun_prop
  have E : ∫ y in -π..π, (f y - f x) * Dsum N (x - y)
      = ∫ y in -π..π, (sin (a * x) * (g.c1 y * cos (a * y))
          + (-cos (a * x)) * (g.c1 y * sin (a * y))) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le HabPI] at hy
    rw [← Hg y hy, mul_assoc, mul_comm (sin _) (Dsum N (x - y)), dirichlet_kernel,
      show a * (x - y) = a * x - a * y by ring, sin_sub]
    ring
  rw [E, intervalIntegral.integral_add ((Cu.const_mul _).intervalIntegrable _ _)
    ((Cv.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/FourierConverge.v : integral_expand.
`∫_{−π}^{π} (f(y) − f(x)) D_N(x−y) dy
  = sin((N+½)x) ∫ g cos((N+½)·) − cos((N+½)x) ∫ g sin((N+½)·)`. -/
theorem integral_expand (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y, g.c1 y * sin ((x - y) / 2) = f y - f x) (N : ℕ) :
    RiemannInt (ri_diffD f Cf N x)
      = sin (((N : ℝ) + 2⁻¹) * x) * (∫ y in -π..π, g.c1 y * cos (((N : ℝ) + 2⁻¹) * y))
        + (-cos (((N : ℝ) + 2⁻¹) * x))
          * ∫ y in -π..π, g.c1 y * sin (((N : ℝ) + 2⁻¹) * y) := by
  rw [RiemannInt_eq, integral_expand_on f x g (fun y _ => Hg y) N]

/-! ## Pointwise convergence -/

/-- **Pointwise convergence**, with the localiser identity only on `[−π, π]`. -/
theorem fourier_pointwise_on (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y ∈ Set.Icc (-π) π, g.c1 y * sin ((x - y) / 2) = f y - f x) :
    Tendsto (fun N => SN f Cf N x) atTop (𝓝 (f x)) := by
  have P := Un_cv_bnd_null (fun n : ℕ => sin (((n : ℝ) + 2⁻¹) * x)) _
    (fun n => abs_sin_le_one _) (RL_cos_cv g (-π) π HabPI)
  have Q := Un_cv_bnd_null (fun n : ℕ => -cos (((n : ℝ) + 2⁻¹) * x)) _
    (fun n => by rw [abs_neg]; exact abs_cos_le_one _) (RL_cv g (-π) π HabPI)
  have D := Un_cv_scal0 _ (2 * π)⁻¹ (by simpa using P.add Q)
  have e : ∀ N : ℕ, SN f Cf N x = f x + (2 * π)⁻¹ *
      (sin (((N : ℝ) + 2⁻¹) * x) * (∫ y in -π..π, g.c1 y * cos (((N : ℝ) + 2⁻¹) * y))
        + (-cos (((N : ℝ) + 2⁻¹) * x))
          * ∫ y in -π..π, g.c1 y * sin (((N : ℝ) + 2⁻¹) * y)) := by
    intro N
    rw [← integral_expand_on f x g Hg N, ← RiemannInt_eq (ri_diffD f Cf N x),
      localization_identity]
    ring
  simp_rw [e]
  simpa using D.const_add (f x)

/-- ORACLE: spectral-theory/FourierConverge.v : fourier_pointwise.
**`S_N f(x) → f(x)`** for continuous `f` with a C¹ localiser `g`,
`g(y) · sin((x−y)/2) = f(y) − f(x)` for all `y`. -/
theorem fourier_pointwise (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y, g.c1 y * sin ((x - y) / 2) = f y - f x) :
    Tendsto (fun N => SN f Cf N x) atTop (𝓝 (f x)) :=
  fourier_pointwise_on f Cf x g fun y _ => Hg y

/-- `fourier_pointwise` in the Rocq `Un_cv` form. -/
theorem fourier_pointwise_Un_cv (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y, g.c1 y * sin ((x - y) / 2) = f y - f x) :
    CoqReals.Un_cv (fun N => SN f Cf N x) (f x) :=
  (CoqReals.Un_cv_iff _ _).mpr (fourier_pointwise f Cf x g Hg)

/-- **Pointwise convergence over mathlib's integrals**: the Fourier partial sums with
coefficients `π⁻¹ ∫_{−π}^{π} f(y) cos(ky) dy`, `π⁻¹ ∫_{−π}^{π} f(y) sin(ky) dy` tend to `f(x)`. -/
theorem fourier_pointwise_integral (f : ℝ → ℝ) (Cf : Continuous f) (x : ℝ) (g : C1_fun)
    (Hg : ∀ y ∈ Set.Icc (-π) π, g.c1 y * sin ((x - y) / 2) = f y - f x) :
    Tendsto (fun N : ℕ => (π⁻¹ * ∫ y in -π..π, f y) / 2 + ∑ k ∈ Finset.Icc 1 N,
        ((π⁻¹ * ∫ y in -π..π, f y * cos (k * y)) * cos (k * x)
          + (π⁻¹ * ∫ y in -π..π, f y * sin (k * y)) * sin (k * x))) atTop (𝓝 (f x)) := by
  have e : ∀ N : ℕ, (π⁻¹ * ∫ y in -π..π, f y) / 2 + ∑ k ∈ Finset.Icc 1 N,
        ((π⁻¹ * ∫ y in -π..π, f y * cos (k * y)) * cos (k * x)
          + (π⁻¹ * ∫ y in -π..π, f y * sin (k * y)) * sin (k * x)) = SN f Cf N x := by
    intro N
    rw [FourierKernelRep.kernel_representation_integral f Cf, ← FourierKernelRep.KN_eq f Cf,
      ← FourierKernelRep.kernel_representation]
  simp_rw [e]
  exact fourier_pointwise_on f Cf x g Hg

/-! ## Non-vacuity: the cosine -/

/-- The localiser of `cos` at `x`: `g(y) = 2 sin((x+y)/2)`. -/
noncomputable def cosLocaliser (x : ℝ) : C1_fun :=
  C1_fun.ofContDiff (fun y => 2 * sin ((x + y) / 2)) (by fun_prop)

theorem cosLocaliser_spec (x y : ℝ) :
    (cosLocaliser x).c1 y * sin ((x - y) / 2) = cos y - cos x := by
  change 2 * sin ((x + y) / 2) * sin ((x - y) / 2) = cos y - cos x
  have h1 : cos y = cos ((x + y) / 2 - (x - y) / 2) := by congr 1; ring
  have h2 : cos x = cos ((x + y) / 2 + (x - y) / 2) := by congr 1; ring
  rw [h1, h2, cos_sub, cos_add]
  ring

/-- Non-vacuity of `fourier_pointwise`: the Fourier partial sums of `cos` converge to `cos`
at every point, through the localiser `cosLocaliser`. -/
theorem fourier_pointwise_cos (x : ℝ) :
    Tendsto (fun N => SN cos continuous_cos N x) atTop (𝓝 (cos x)) :=
  fourier_pointwise cos continuous_cos x (cosLocaliser x) (cosLocaliser_spec x)

end TDLean.Spectral.FourierConverge
