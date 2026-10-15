/-
  TDLean.Spectral.PrimorialCircleFourier
  ORACLE: spectral-theory/PrimorialCircleFourier.v

  WHAT IS PROVED. All 30 Rocq results and the definitions `grid_angle`, `csample`, `Fcos`,
  `Fsin`, `angstep`.
  * Grid angles `grid_angle N j = 2π j/N` (`grid_angle_0/_full/_step/_index`); the sample
    `csample N j = e^{2πij/N}` is `w_N^j` (`csample_root`), `χ_1(j)` (`csample_chi`),
    additive in `j` (`csample_add`), `1` at `j = N` (`csample_fullturn`).
  * Derivatives of the modes `cos (2πm t)`, `sin (2πm t)` as a phase advance by `π/2`
    (`deriv_cos_mode`, `deriv_sin_mode`); continuity of the modal integrands `Fcos f m`,
    `Fsin f m` (`cont_Fcos`, `cont_Fsin`).
  * The left Riemann sum of `Fcos f m` (resp. `Fsin`) is the real (imaginary) part of the
    `χ_m`-weighted sum over `ℤ/N` (`sample_dft_cos`, `sample_dft_sin`).
  * For a grid sequence `nprimorial Q k = ∏_{i<k} Q i`, `Q i ≥ 2`: `angstep k = 2π/nprimorial k`
    is positive, divides by `Q k` at each step and tends to `0`; `w_{N_{k+1}}^{Q k} = w_{N_k}`
    (`wprim_rotate`); the Riemann sums of `Fcos f m`, `Fsin f m` tend to `∫₀¹`
    (`primorial_fourier_cos/_sin`, from `RiemannSumGeneral.riemann_grid_cv`), bundled in
    `primorial_circle_fourier`.

  TRANSCRIPTION. `Cexp`, `w`, `Cpow`, `chi` are `EulerFormula.Cexp` (`= exp (t i)`),
  `RootsOfUnity.w`, `^`, `CharactersModN.chi`; `ComplexField.Re/Im` are `.re/.im`,
  `Cmul` is `*`. `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is `CoqReals.continuity_pt`
  (`= ContinuousAt`), `Un_cv` is `CoqReals.Un_cv` (`angstep_cv0` as a `Tendsto`), `Rsum` is
  `PrimorialRiemann.Rsum`, `iv g Hc 0 1` is `RiemannSumGeneral.iv g 0 1` (`= ∫₀¹ g`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `csample_eq_stdAddChar`: `csample N j = ZMod.stdAddChar (j : ZMod N)`.
  * `primorial_dft_tendsto_fourierCoeffOn`: the complex grid DFT
    `N⁻¹ Σ_{j<N} f(j/N) · conj χ_m(j)` along `N = nprimorial Q k` tends to mathlib's Fourier
    coefficient `fourierCoeffOn zero_lt_one f m` of `f` on `[0, 1]`; the Rocq file only treats
    the real and imaginary parts separately. `primorial_fourier_cos_tendsto`: the cosine limit
    is `∫₀¹ f(x) cos(2πmx) dx`.

  FINDINGS. All true as stated, none vacuous. The hypothesis `0 < N` is unnecessary in
  `grid_angle_step`, `grid_angle_index`, `csample_root`, `csample_fullturn`, `csample_chi`,
  `csample_add`, `Re_chi`, `Im_chi`, `sample_dft_cos/_sin` (both systems have `x / 0 = 0` and
  `w 0 = 1`); it is needed only in `grid_angle_full`. Nothing uses primes: `Q` is any sequence
  with `Q i ≥ 2`, and the "primorial grid" is any grid size tending to infinity. The
  convergence theorems are `riemann_grid_cv` applied to `Fcos f m`, `Fsin f m`.
  `PrimeInfinities` is used for `ones`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannSumGeneral
import TDLean.Spectral.PrimorialRiemann
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.CharactersModN
import TDLean.Spectral.PrimeInfinities
import Mathlib.Analysis.Fourier.AddCircle

namespace TDLean.Spectral.PrimorialCircleFourier

open Real Filter Topology Finset
open TDLean.Spectral.CoqReals (Un_cv Un_cv_iff continuity_pt continuity_pt_iff sum_f_R0
  sum_f_R0_eq)
open TDLean.Spectral.RootsOfUnity (w w_pow_N)
open TDLean.Spectral.EulerFormula (Cexp Cexp_eq w_is_Cexp Cpow_Cexp)
open TDLean.Spectral.CharactersModN (chi chi_add)
open TDLean.Spectral.PrimeInfinities (ones ones_eq)
open TDLean.Spectral.PrimorialRiemann (Rsum Rsum_eq nprimorial nprimorial_ge_pow2
  nprimorial_cv_infty)
open TDLean.Spectral.RiemannSumGeneral (iv riemann_grid_cv)

/-! ## Elementary phase / derivative facts -/

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : lin_deriv. -/
theorem lin_deriv (c x : ℝ) : HasDerivAt (fun t => c * t) c x := by
  simpa using (hasDerivAt_id x).const_mul c

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : cos_shift_pi2. -/
theorem cos_shift_pi2 (t : ℝ) : cos (t + π / 2) = -sin t := cos_add_pi_div_two t

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : sin_shift_pi2. -/
theorem sin_shift_pi2 (t : ℝ) : sin (t + π / 2) = cos t := sin_add_pi_div_two t

/-! ## A. The grid angle and the circle sample point -/

/-- ORACLE (definition): spectral-theory/PrimorialCircleFourier.v : grid_angle. -/
noncomputable def grid_angle (N j : ℕ) : ℝ := 2 * π * ((j : ℝ) / N)

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : grid_angle_0. -/
theorem grid_angle_0 (N : ℕ) : grid_angle N 0 = 0 := by simp [grid_angle]

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : grid_angle_full. -/
theorem grid_angle_full (N : ℕ) (hN : 0 < N) : grid_angle N N = 2 * π := by
  rw [grid_angle, div_self (by exact_mod_cast hN.ne'), mul_one]

/-- `grid_angle_step` without `0 < N`. -/
theorem grid_angle_step' (N j : ℕ) : grid_angle N (j + 1) - grid_angle N j = 2 * π / N := by
  rw [grid_angle, grid_angle]; push_cast; ring

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : grid_angle_step.
(The hypothesis `0 < N` is unused: `grid_angle_step'`.) -/
theorem grid_angle_step (N j : ℕ) (_hN : 0 < N) :
    grid_angle N (j + 1) - grid_angle N j = 2 * π / N := grid_angle_step' N j

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : grid_angle_index.
`grid_angle N j = (1 + ⋯ + 1) · 2π/N` (`0 < N` unused). -/
theorem grid_angle_index (N j : ℕ) (_hN : 0 < N) : grid_angle N j = ones j * (2 * π / N) := by
  rw [ones_eq, grid_angle]; ring

/-- ORACLE (definition): spectral-theory/PrimorialCircleFourier.v : csample.
`Cexp (grid_angle N j) = e^{2πij/N}`. -/
noncomputable def csample (N j : ℕ) : ℂ := Cexp (grid_angle N j)

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : Re_csample. -/
theorem Re_csample (N j : ℕ) : (csample N j).re = cos (grid_angle N j) := rfl

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : Im_csample. -/
theorem Im_csample (N j : ℕ) : (csample N j).im = sin (grid_angle N j) := rfl

/-- `csample N j = w_N ^ j` for every `N` (at `N = 0` both are `1`). -/
theorem csample_root' (N j : ℕ) : csample N j = w N ^ j := by
  rw [csample, Cexp_eq, w_is_Cexp, Cpow_Cexp, grid_angle]
  congr 3; ring

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : csample_root.
The grid points are the `N`-th roots of unity: `csample N j = w_N ^ j`. -/
theorem csample_root (N j : ℕ) (_hN : 0 < N) : csample N j = w N ^ j := csample_root' N j

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : csample_fullturn. -/
theorem csample_fullturn (N : ℕ) (hN : 0 < N) : csample N N = 1 := by
  rw [csample_root' N N]; exact w_pow_N N hN

/-- `csample N j = χ_1(j)` for every `N`. -/
theorem csample_chi' (N j : ℕ) : csample N j = chi N 1 j := by
  rw [csample_root', chi, one_mul]

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : csample_chi. -/
theorem csample_chi (N j : ℕ) (_hN : 0 < N) : csample N j = chi N 1 j := csample_chi' N j

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : csample_add.
Additive index on the line = rotation on the circle (`0 < N` unused). -/
theorem csample_add (N i j : ℕ) (_hN : 0 < N) :
    csample N (i + j) = csample N i * csample N j := by
  rw [csample_chi', csample_chi', csample_chi', chi_add]

/-- **mathlib**: the sample is the standard additive character of `ZMod N`. -/
theorem csample_eq_stdAddChar (N : ℕ) [NeZero N] (j : ℕ) :
    csample N j = ZMod.stdAddChar (j : ZMod N) := by
  rw [csample_chi', CharactersModN.chi_eq_mulShift, CharactersModN.chiChar,
    AddChar.mulShift_apply]
  push_cast; rw [one_mul]

/-! ## D. Differentiation of a grid mode = phase advance by `π/2` -/

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : deriv_cos_mode. -/
theorem deriv_cos_mode (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cos (2 * π * m * t))
      (2 * π * m * cos (2 * π * m * x + π / 2)) x := by
  have h := (lin_deriv (2 * π * m) x).cos
  rw [cos_shift_pi2]
  convert h using 1; ring

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : deriv_sin_mode. -/
theorem deriv_sin_mode (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sin (2 * π * m * t))
      (2 * π * m * sin (2 * π * m * x + π / 2)) x := by
  have h := (lin_deriv (2 * π * m) x).sin
  rw [sin_shift_pi2]
  convert h using 1; ring

/-! ## E. The modal integrands and their continuity -/

/-- ORACLE (definition): spectral-theory/PrimorialCircleFourier.v : Fcos. -/
noncomputable def Fcos (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ := f x * cos (2 * π * m * x)

/-- ORACLE (definition): spectral-theory/PrimorialCircleFourier.v : Fsin. -/
noncomputable def Fsin (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ := f x * sin (2 * π * m * x)

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : cont_cos_mode. -/
theorem cont_cos_mode (m : ℕ) (x : ℝ) : ContinuousAt (fun t => cos (2 * π * m * t)) x := by
  fun_prop

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : cont_sin_mode. -/
theorem cont_sin_mode (m : ℕ) (x : ℝ) : ContinuousAt (fun t => sin (2 * π * m * t)) x := by
  fun_prop

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : cont_Fcos. -/
theorem cont_Fcos (f : ℝ → ℝ) (m : ℕ) (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x) :
    ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt (Fcos f m) x := by
  intro x hx
  rw [continuity_pt_iff] at *
  exact ((continuity_pt_iff f x).1 (Hf x hx)).mul (cont_cos_mode m x)

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : cont_Fsin. -/
theorem cont_Fsin (f : ℝ → ℝ) (m : ℕ) (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x) :
    ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt (Fsin f m) x := by
  intro x hx
  rw [continuity_pt_iff] at *
  exact ((continuity_pt_iff f x).1 (Hf x hx)).mul (cont_sin_mode m x)

/-! ## The sample sum is the additive-character DFT -/

/-- `χ_m(j) = e^{2πi m j/N}` for every `N`. -/
theorem chi_eq_exp (N m j : ℕ) :
    chi N m j = Complex.exp (((2 * π * m * ((j : ℝ) / N) : ℝ) : ℂ) * Complex.I) := by
  rw [chi, w_is_Cexp, Cpow_Cexp]
  congr 3; push_cast; ring

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : Re_chi. (`0 < N` unused.) -/
theorem Re_chi (N m j : ℕ) (_hN : 0 < N) :
    (chi N m j).re = cos (2 * π * m * ((j : ℝ) / N)) := by
  rw [chi_eq_exp, Complex.exp_ofReal_mul_I_re]

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : Im_chi. (`0 < N` unused.) -/
theorem Im_chi (N m j : ℕ) (_hN : 0 < N) :
    (chi N m j).im = sin (2 * π * m * ((j : ℝ) / N)) := by
  rw [chi_eq_exp, Complex.exp_ofReal_mul_I_im]

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : sample_dft_cos.
The grid cosine sum is the real part of the `χ_m` sum over `ℤ/N` (`0 < N` unused). -/
theorem sample_dft_cos (f : ℝ → ℝ) (N m : ℕ) (_hN : 0 < N) :
    Rsum (Fcos f m) N
      = (N : ℝ)⁻¹ * sum_f_R0 (fun j => f ((j : ℝ) / N) * (chi N m j).re) (N - 1) := by
  simp only [Rsum, Fcos, chi_eq_exp, Complex.exp_ofReal_mul_I_re]

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : sample_dft_sin. (`0 < N` unused.) -/
theorem sample_dft_sin (f : ℝ → ℝ) (N m : ℕ) (_hN : 0 < N) :
    Rsum (Fsin f m) N
      = (N : ℝ)⁻¹ * sum_f_R0 (fun j => f ((j : ℝ) / N) * (chi N m j).im) (N - 1) := by
  simp only [Rsum, Fsin, chi_eq_exp, Complex.exp_ofReal_mul_I_im]

/-! ## Section Circle: the `k`-indexed primorial grid -/

section Circle

variable (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i)

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : nprim_pos. -/
theorem nprim_pos (k : ℕ) : 0 < nprimorial Q k :=
  lt_of_lt_of_le ((Nat.two_pow_pos k)) (nprimorial_ge_pow2 Q HQ k)

/-- ORACLE (definition): spectral-theory/PrimorialCircleFourier.v : angstep.
`2π / nprimorial k`. -/
noncomputable def angstep (k : ℕ) : ℝ := 2 * π / nprimorial Q k

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : angstep_pos. -/
theorem angstep_pos (k : ℕ) : 0 < angstep Q k := by
  have := nprim_pos Q HQ k
  unfold angstep; positivity

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : angstep_subdiv. -/
theorem angstep_subdiv (k : ℕ) : angstep Q (k + 1) = angstep Q k / Q k := by
  have h1 : (nprimorial Q k : ℝ) ≠ 0 := by exact_mod_cast (nprim_pos Q HQ k).ne'
  have h2 : (Q k : ℝ) ≠ 0 := by exact_mod_cast (by linarith [HQ k] : Q k ≠ 0)
  rw [angstep, angstep, nprimorial]; push_cast; field_simp

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : angstep_cv0.
The angular step tends to `0`. -/
theorem angstep_cv0 : Tendsto (angstep Q) atTop (𝓝 0) := by
  have := (nprimorial_cv_infty Q HQ).inv_tendsto_atTop.const_mul (2 * π)
  simpa [angstep, div_eq_mul_inv] using this

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : wprim_rotate.
`w_{N_{k+1}} ^ Q k = w_{N_k}`. -/
theorem wprim_rotate (k : ℕ) : w (nprimorial Q (k + 1)) ^ Q k = w (nprimorial Q k) := by
  have h1 : (nprimorial Q k : ℝ) ≠ 0 := by exact_mod_cast (nprim_pos Q HQ k).ne'
  have h2 : (Q k : ℝ) ≠ 0 := by exact_mod_cast (by linarith [HQ k] : Q k ≠ 0)
  rw [w_is_Cexp, Cpow_Cexp, w_is_Cexp, nprimorial]
  congr 3; push_cast; field_simp

/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : grid_angle_prim. -/
theorem grid_angle_prim (k j : ℕ) : grid_angle (nprimorial Q k) j = ones j * angstep Q k := by
  rw [ones_eq, grid_angle, angstep]; ring

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : primorial_fourier_cos. -/
theorem primorial_fourier_cos (f : ℝ → ℝ) (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x)
    (m : ℕ) : Un_cv (fun k => Rsum (Fcos f m) (nprimorial Q k)) (iv (Fcos f m) 0 1) :=
  riemann_grid_cv (Fcos f m) (cont_Fcos f m Hf) Q HQ

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : primorial_fourier_sin. -/
theorem primorial_fourier_sin (f : ℝ → ℝ) (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x)
    (m : ℕ) : Un_cv (fun k => Rsum (Fsin f m) (nprimorial Q k)) (iv (Fsin f m) 0 1) :=
  riemann_grid_cv (Fsin f m) (cont_Fsin f m Hf) Q HQ

include HQ in
/-- ORACLE: spectral-theory/PrimorialCircleFourier.v : primorial_circle_fourier.
The bundle: step `→ 0`, prime rotation, samples = characters, additivity, the cosine sum as a
character sum, and its convergence to `∫₀¹ f(x) cos(2πmx) dx`. -/
theorem primorial_circle_fourier (f : ℝ → ℝ)
    (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x) (m : ℕ) :
    Un_cv (angstep Q) 0
    ∧ (∀ k, w (nprimorial Q (k + 1)) ^ Q k = w (nprimorial Q k))
    ∧ (∀ k j, csample (nprimorial Q k) j = chi (nprimorial Q k) 1 j)
    ∧ (∀ k i j, csample (nprimorial Q k) (i + j)
        = csample (nprimorial Q k) i * csample (nprimorial Q k) j)
    ∧ (∀ k, Rsum (Fcos f m) (nprimorial Q k)
        = (nprimorial Q k : ℝ)⁻¹ * sum_f_R0 (fun j => f ((j : ℝ) / nprimorial Q k)
            * (chi (nprimorial Q k) m j).re) (nprimorial Q k - 1))
    ∧ Un_cv (fun k => Rsum (Fcos f m) (nprimorial Q k)) (iv (Fcos f m) 0 1) :=
  ⟨(Un_cv_iff _ _).2 (angstep_cv0 Q HQ), wprim_rotate Q HQ,
    fun k j => csample_chi _ j (nprim_pos Q HQ k),
    fun k i j => csample_add _ i j (nprim_pos Q HQ k),
    fun k => sample_dft_cos f _ m (nprim_pos Q HQ k), primorial_fourier_cos Q HQ f Hf m⟩

/-! ### Beyond Rocq: the limits as integrals and as mathlib's Fourier coefficient -/

include HQ in
/-- The cosine limit over mathlib: `→ ∫₀¹ f(x) cos(2πmx) dx`. -/
theorem primorial_fourier_cos_tendsto (f : ℝ → ℝ)
    (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x) (m : ℕ) :
    Tendsto (fun k => Rsum (Fcos f m) (nprimorial Q k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x * cos (2 * π * m * x))) := by
  have h := (Un_cv_iff _ _).1 (primorial_fourier_cos Q HQ f Hf m)
  rwa [iv, if_pos ⟨le_rfl, zero_le_one, le_rfl⟩] at h

include HQ in
/-- The sine limit over mathlib: `→ ∫₀¹ f(x) sin(2πmx) dx`. -/
theorem primorial_fourier_sin_tendsto (f : ℝ → ℝ)
    (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x) (m : ℕ) :
    Tendsto (fun k => Rsum (Fsin f m) (nprimorial Q k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x * sin (2 * π * m * x))) := by
  have h := (Un_cv_iff _ _).1 (primorial_fourier_sin Q HQ f Hf m)
  rwa [iv, if_pos ⟨le_rfl, zero_le_one, le_rfl⟩] at h

end Circle

/-- `y e^{−iθ} = y cos θ − i y sin θ`. -/
theorem mode_split (y θ : ℝ) :
    (y : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
      = ((y * cos θ : ℝ) : ℂ) - Complex.I * ((y * sin θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast; ring

/-- The complex grid DFT `N⁻¹ Σ_{j<N} f(j/N) · conj χ_m(j)` is `Rsum Fcos − i Rsum Fsin`. -/
theorem dft_eq_Rsum (f : ℝ → ℝ) (N m : ℕ) :
    (N : ℂ)⁻¹ * ∑ j ∈ range N, (f ((j : ℝ) / N) : ℂ) * starRingEnd ℂ (chi N m j)
      = (Rsum (Fcos f m) N : ℂ) - Complex.I * (Rsum (Fsin f m) N : ℂ) := by
  have hc : ∀ j, starRingEnd ℂ (chi N m j)
      = Complex.exp (((-(2 * π * m * ((j : ℝ) / N)) : ℝ) : ℂ) * Complex.I) := by
    intro j
    rw [chi_eq_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  simp_rw [hc, mode_split, Rsum_eq, Fcos, Fsin]
  push_cast
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- `∫₀¹ f(x) e^{−2πimx} dx = ∫₀¹ f cos − i ∫₀¹ f sin`, for `f` continuous on `[0, 1]`. -/
theorem integral_mode_split (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, (f x : ℂ) * Complex.exp (((-(2 * π * m * x)) : ℝ) * Complex.I)
      = ((∫ x in (0 : ℝ)..1, f x * cos (2 * π * m * x) : ℝ) : ℂ)
        - Complex.I * ((∫ x in (0 : ℝ)..1, f x * sin (2 * π * m * x) : ℝ) : ℂ) := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have ic : IntervalIntegrable (fun x => ((f x * cos (2 * π * m * x) : ℝ) : ℂ))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hu]; fun_prop)
  have is : IntervalIntegrable (fun x => Complex.I * ((f x * sin (2 * π * m * x) : ℝ) : ℂ))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hu]; fun_prop)
  simp_rw [mode_split]
  rw [intervalIntegral.integral_sub ic is, intervalIntegral.integral_ofReal]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_const_mul _ _

/-- mathlib's Fourier coefficient of `f` on `[0, 1]` is `∫₀¹ f(x) e^{−2πimx} dx`. -/
theorem fourierCoeffOn_eq (f : ℝ → ℝ) (m : ℕ) :
    fourierCoeffOn zero_lt_one (fun x => (f x : ℂ)) m
      = ∫ x in (0 : ℝ)..1, (f x : ℂ) * Complex.exp (((-(2 * π * m * x)) : ℝ) * Complex.I) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  congr 1; funext x
  rw [fourier_coe_apply, mul_comm]
  congr 2; push_cast; ring

/-- **The primorial DFT tends to mathlib's Fourier coefficient**: along `N = nprimorial Q k`,
`N⁻¹ Σ_{j<N} f(j/N) · conj χ_m(j) → fourierCoeffOn zero_lt_one f m`. -/
theorem primorial_dft_tendsto_fourierCoeffOn (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i) (f : ℝ → ℝ)
    (Hf : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x) (m : ℕ) :
    Tendsto (fun k => ((nprimorial Q k : ℕ) : ℂ)⁻¹ * ∑ j ∈ range (nprimorial Q k),
        (f ((j : ℝ) / nprimorial Q k) : ℂ) * starRingEnd ℂ (chi (nprimorial Q k) m j))
      atTop (𝓝 (fourierCoeffOn zero_lt_one (fun x => (f x : ℂ)) m)) := by
  simp_rw [dft_eq_Rsum]
  rw [fourierCoeffOn_eq,
    integral_mode_split f (RiemannSumGeneral.continuousOn_of_Hc f Hf) m]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (primorial_fourier_cos_tendsto Q HQ f Hf m)).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (primorial_fourier_sin_tendsto Q HQ f Hf m)).const_mul Complex.I)

end TDLean.Spectral.PrimorialCircleFourier
