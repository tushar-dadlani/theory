/-
  TDLean.Spectral.FourierCosSin

  ORACLE: spectral-theory/FourierCosSin.v

  WHAT IS PROVED. The Fourier partial sums of `cos` and of `sin` converge pointwise:
  `S_N cos(x) → cos x` (`fourier_cos`) and `S_N sin(x) → sin x` (`fourier_sin`), as instances
  of `FourierConverge.fourier_pointwise` with the explicit global C¹ localisers
  `g(y) = 2 sin((y+x)/2)` (`gcos`, identity `Hg_cos`) and `g(y) = −2 cos((y+x)/2)` (`gsin`,
  `Hg_sin`), from the product-to-sum formulas `two_sin_sin`, `two_cos_sin`. All 16 Rocq
  results (14 lemmas/theorems and the definitions `gcos`, `gsin`) are ported.

  TRANSCRIPTION. `derivable_pt_lim f y l` is `HasDerivAt f l y` and `continuity f` is
  `Continuous f` (`CoqReals.derivable_pt_lim_iff`, `continuity_iff`); `Un_cv` is
  `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`); `mkC1` is `C1_fun.ofContDiff`; `/ 2` is `2⁻¹`.

  BEYOND ROCQ (mathlib integrals). The trigonometric orthogonality relations on `[−π, π]`
  (`integral_cos_mul_cos`, `integral_cos_mul_sin`, `integral_sin_mul_sin`) and from them the
  exact partial sums: `SN_cos : S_N cos = cos` and `SN_sin : S_N sin = sin` for every `N ≥ 1`.

  FINDINGS. True as stated and not vacuous, but the convergence is trivial: the Fourier
  series of `cos` and `sin` are the functions themselves, so the partial-sum sequence is
  eventually constant (`SN_cos`, `SN_sin`); the Rocq file proves it through the full
  Riemann–Lebesgue machinery. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierConverge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TDLean.Spectral.FourierCosSin

open Real Filter Topology
open TDLean.Spectral.FourierRL (C1_fun)
open TDLean.Spectral.FourierKernelRep (SN acoef bcoef acoef_eq bcoef_eq)
open TDLean.Spectral.DirichletKernel (Rsum Rsum_eq)
open TDLean.Spectral.FourierConverge (fourier_pointwise)

/-! ## Affine scaffolding -/

/-- ORACLE: spectral-theory/FourierCosSin.v : half_shift_deriv. `d/dt (½(t+x)) = ½`. -/
theorem half_shift_deriv (x y : ℝ) : HasDerivAt (fun t => 2⁻¹ * (t + x)) 2⁻¹ y := by
  simpa using ((hasDerivAt_id y).add_const x).const_mul (2⁻¹ : ℝ)

/-- ORACLE: spectral-theory/FourierCosSin.v : cont_half_shift. -/
theorem cont_half_shift (x : ℝ) : Continuous fun t : ℝ => 2⁻¹ * (t + x) := by fun_prop

/-- ORACLE: spectral-theory/FourierCosSin.v : cont_cos_half. -/
theorem cont_cos_half (x : ℝ) : Continuous fun t : ℝ => cos (2⁻¹ * (t + x)) := by fun_prop

/-- ORACLE: spectral-theory/FourierCosSin.v : cont_sin_half. -/
theorem cont_sin_half (x : ℝ) : Continuous fun t : ℝ => sin (2⁻¹ * (t + x)) := by fun_prop

/-- ORACLE: spectral-theory/FourierCosSin.v : two_sin_sin.
`2 sin A sin B = cos(A − B) − cos(A + B)`. -/
theorem two_sin_sin (A B : ℝ) : 2 * sin A * sin B = cos (A - B) - cos (A + B) := by
  rw [cos_sub, cos_add]; ring

/-- ORACLE: spectral-theory/FourierCosSin.v : two_cos_sin.
`2 cos A sin B = sin(A + B) − sin(A − B)`. -/
theorem two_cos_sin (A B : ℝ) : 2 * cos A * sin B = sin (A + B) - sin (A - B) := by
  rw [sin_add, sin_sub]; ring

/-! ## 1. `f = cos`, `g(y) = 2 sin((y+x)/2)` -/

/-- ORACLE: spectral-theory/FourierCosSin.v : g_cos_deriv. -/
theorem g_cos_deriv (x y : ℝ) :
    HasDerivAt (fun t => 2 * sin (2⁻¹ * (t + x))) (cos (2⁻¹ * (y + x))) y := by
  have h := ((half_shift_deriv x y).sin).const_mul (2 : ℝ)
  convert h using 1; ring

/-- ORACLE (definition): spectral-theory/FourierCosSin.v : gcos.
The C¹ localiser `t ↦ 2 sin(½(t+x))` of `cos` at `x`. -/
noncomputable def gcos (x : ℝ) : C1_fun :=
  C1_fun.ofContDiff (fun t => 2 * sin (2⁻¹ * (t + x))) (by fun_prop)

/-- ORACLE: spectral-theory/FourierCosSin.v : gcos_val. -/
theorem gcos_val (x y : ℝ) : (gcos x).c1 y = 2 * sin (2⁻¹ * (y + x)) := rfl

/-- ORACLE: spectral-theory/FourierCosSin.v : Hg_cos.
The localiser identity for `cos`, for all `y`. -/
theorem Hg_cos (x y : ℝ) : (gcos x).c1 y * sin ((x - y) / 2) = cos y - cos x := by
  rw [gcos_val, show 2⁻¹ * (y + x) = (y + x) / 2 by ring, two_sin_sin]
  congr 1 <;> congr 1 <;> ring

/-- ORACLE: spectral-theory/FourierCosSin.v : fourier_cos. **`S_N cos(x) → cos x`.** -/
theorem fourier_cos (x : ℝ) : Tendsto (fun N => SN cos continuous_cos N x) atTop (𝓝 (cos x)) :=
  fourier_pointwise cos continuous_cos x (gcos x) (Hg_cos x)

/-! ## 2. `f = sin`, `g(y) = −2 cos((y+x)/2)` -/

/-- ORACLE: spectral-theory/FourierCosSin.v : g_sin_deriv. -/
theorem g_sin_deriv (x y : ℝ) :
    HasDerivAt (fun t => -2 * cos (2⁻¹ * (t + x))) (sin (2⁻¹ * (y + x))) y := by
  have h := ((half_shift_deriv x y).cos).const_mul (-2 : ℝ)
  convert h using 1; ring

/-- ORACLE (definition): spectral-theory/FourierCosSin.v : gsin.
The C¹ localiser `t ↦ −2 cos(½(t+x))` of `sin` at `x`. -/
noncomputable def gsin (x : ℝ) : C1_fun :=
  C1_fun.ofContDiff (fun t => -2 * cos (2⁻¹ * (t + x))) (by fun_prop)

/-- ORACLE: spectral-theory/FourierCosSin.v : gsin_val. -/
theorem gsin_val (x y : ℝ) : (gsin x).c1 y = -2 * cos (2⁻¹ * (y + x)) := rfl

/-- ORACLE: spectral-theory/FourierCosSin.v : Hg_sin.
The localiser identity for `sin`, for all `y`. -/
theorem Hg_sin (x y : ℝ) : (gsin x).c1 y * sin ((x - y) / 2) = sin y - sin x := by
  rw [gsin_val, show 2⁻¹ * (y + x) = (y + x) / 2 by ring,
    show -2 * cos ((y + x) / 2) * sin ((x - y) / 2)
      = -(2 * cos ((y + x) / 2) * sin ((x - y) / 2)) by ring, two_cos_sin,
    show (y + x) / 2 + (x - y) / 2 = x by ring, show (y + x) / 2 - (x - y) / 2 = y by ring]
  ring

/-- ORACLE: spectral-theory/FourierCosSin.v : fourier_sin. **`S_N sin(x) → sin x`.** -/
theorem fourier_sin (x : ℝ) : Tendsto (fun N => SN sin continuous_sin N x) atTop (𝓝 (sin x)) :=
  fourier_pointwise sin continuous_sin x (gsin x) (Hg_sin x)

/-! ## Beyond Rocq: orthogonality and the exact partial sums -/

theorem integral_cos_int (n : ℤ) :
    ∫ y in -π..π, cos ((n : ℝ) * y) = if n = 0 then 2 * π else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun y => cos y) hn, integral_cos, mul_neg,
      sin_neg, sin_int_mul_pi]
    simp

theorem integral_sin_int (n : ℤ) : ∫ y in -π..π, sin ((n : ℝ) * y) = 0 := by
  rcases eq_or_ne n 0 with h | h
  · subst h; simp
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun y => sin y) hn, integral_sin, mul_neg,
      cos_neg]
    simp

/-- `∫_{−π}^{π} cos(ay) cos(by) dy = 2π [a = b = 0] + π [a = b ≠ 0]`. -/
theorem integral_cos_mul_cos (a b : ℕ) :
    ∫ y in -π..π, cos ((a : ℝ) * y) * cos ((b : ℝ) * y)
      = if a = b then (if a = 0 then 2 * π else π) else 0 := by
  have e : ∀ y : ℝ, cos ((a : ℝ) * y) * cos ((b : ℝ) * y)
      = (cos ((((a : ℤ) - b : ℤ) : ℝ) * y) + cos ((((a : ℤ) + b : ℤ) : ℝ) * y)) / 2 := by
    intro y; push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int, integral_cos_int]
  by_cases hab : a = b
  · subst hab; by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  · have h1 : ((a : ℤ) - b) ≠ 0 := by omega
    have h2 : ((a : ℤ) + b) ≠ 0 := by omega
    simp [h1, h2, hab]

/-- `∫_{−π}^{π} cos(ay) sin(by) dy = 0`. -/
theorem integral_cos_mul_sin (a b : ℕ) :
    ∫ y in -π..π, cos ((a : ℝ) * y) * sin ((b : ℝ) * y) = 0 := by
  have e : ∀ y : ℝ, cos ((a : ℝ) * y) * sin ((b : ℝ) * y)
      = (sin ((((b : ℤ) + a : ℤ) : ℝ) * y) + sin ((((b : ℤ) - a : ℤ) : ℝ) * y)) / 2 := by
    intro y; push_cast
    rw [sub_mul, add_mul, sin_sub, sin_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_int, integral_sin_int]
  simp

/-- `∫_{−π}^{π} sin(ay) sin(by) dy = π [a = b ≠ 0]`. -/
theorem integral_sin_mul_sin (a b : ℕ) :
    ∫ y in -π..π, sin ((a : ℝ) * y) * sin ((b : ℝ) * y)
      = if a = b ∧ a ≠ 0 then π else 0 := by
  have e : ∀ y : ℝ, sin ((a : ℝ) * y) * sin ((b : ℝ) * y)
      = (cos ((((a : ℤ) - b : ℤ) : ℝ) * y) - cos ((((a : ℤ) + b : ℤ) : ℝ) * y)) / 2 := by
    intro y; push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int, integral_cos_int]
  by_cases hab : a = b
  · subst hab; by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  · have h1 : ((a : ℤ) - b) ≠ 0 := by omega
    have h2 : ((a : ℤ) + b) ≠ 0 := by omega
    simp [h1, h2, hab]

/-- `S_N` depends only on the function (the continuity witness is a proof). -/
theorem SN_congr {f f' : ℝ → ℝ} (h : f = f') (Cf : Continuous f) (Cf' : Continuous f')
    (N : ℕ) (x : ℝ) : SN f Cf N x = SN f' Cf' N x := by
  subst h; rfl

/-- **The Fourier series of `cos` is `cos`**: `S_N cos = cos` for every `N ≥ 1`. -/
theorem SN_cos (N : ℕ) (hN : 1 ≤ N) (x : ℝ) : SN cos continuous_cos N x = cos x := by
  have ha : ∀ k : ℕ, acoef cos continuous_cos k = if k = 1 then 1 else 0 := by
    intro k
    rw [acoef_eq]
    have := integral_cos_mul_cos 1 k
    simp only [Nat.cast_one, one_mul] at this
    rw [this]
    by_cases hk : k = 1
    · subst hk; simp [pi_pos.ne']
    · simp [hk, Ne.symm hk]
  have hb : ∀ k : ℕ, bcoef cos continuous_cos k = 0 := by
    intro k
    rw [bcoef_eq]
    have := integral_cos_mul_sin 1 k
    simp only [Nat.cast_one, one_mul] at this
    rw [this, mul_zero]
  simp only [SN, ha, hb, Rsum_eq, zero_mul, add_zero, ite_mul, one_mul]
  rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun k => cos ((k : ℝ) * x))]
  simp [hN]

/-- **The Fourier series of `sin` is `sin`**: `S_N sin = sin` for every `N ≥ 1`. -/
theorem SN_sin (N : ℕ) (hN : 1 ≤ N) (x : ℝ) : SN sin continuous_sin N x = sin x := by
  have ha : ∀ k : ℕ, acoef sin continuous_sin k = 0 := by
    intro k
    rw [acoef_eq]
    have := integral_cos_mul_sin k 1
    simp only [Nat.cast_one, one_mul] at this
    simp_rw [mul_comm (sin _)]
    rw [this, mul_zero]
  have hb : ∀ k : ℕ, bcoef sin continuous_sin k = if k = 1 then 1 else 0 := by
    intro k
    rw [bcoef_eq]
    have := integral_sin_mul_sin 1 k
    simp only [Nat.cast_one, one_mul] at this
    rw [this]
    by_cases hk : k = 1
    · subst hk; simp [pi_pos.ne']
    · simp [hk, Ne.symm hk]
  simp only [SN, ha, hb, Rsum_eq, zero_mul, zero_add, zero_div, ite_mul, one_mul]
  rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun k => sin ((k : ℝ) * x))]
  simp [hN]

/-- `fourier_cos` is eventual equality. -/
theorem fourier_cos_eventually (x : ℝ) :
    ∀ᶠ N in atTop, SN cos continuous_cos N x = cos x :=
  eventually_atTop.2 ⟨1, fun N hN => SN_cos N hN x⟩

/-- `fourier_sin` is eventual equality. -/
theorem fourier_sin_eventually (x : ℝ) :
    ∀ᶠ N in atTop, SN sin continuous_sin N x = sin x :=
  eventually_atTop.2 ⟨1, fun N hN => SN_sin N hN x⟩

end TDLean.Spectral.FourierCosSin
