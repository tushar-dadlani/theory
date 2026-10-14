/-
  TDLean.Spectral.DirichletKernel

  ORACLE: spectral-theory/DirichletKernel.v

  WHAT IS PROVED. All 6 Rocq results and the 3 definitions. The Dirichlet kernel
  `D_n(t) = Σ_{k=−n}^{n} e^{ikt}` in two forms:
  * real: `Dsum n t = 1 + 2 Σ_{k=1}^{n} cos(kt)` satisfies the division-free closed form
    `Dsum n t · sin(t/2) = sin((n + 1/2) t)` (`dirichlet_kernel`, telescoping
    `2 cos A sin B = sin(A+B) − sin(A−B)`), hence `Dsum n t = sin((n+1/2)t)/sin(t/2)` where
    `sin(t/2) ≠ 0` (`dirichlet_kernel_div`);
  * complex: `DK n t = Σ_{j<2n+1} e^{i(j−n)t}` satisfies the geometric identity
    `(e^{it} − 1)·DK n t = e^{−int}(e^{i(2n+1)t} − 1)` (`dk_geom`, from
    `RootsOfUnity.geom_sum`). Bundled: `dirichlet_kernel_thm`.

  TRANSCRIPTION. Rocq `Cexp t` is `exp (t * I)` (`EulerFormula.Cexp_eq`); `Csum`, `Cpow`,
  `Cmul`, `Cminus`, `C1` are `∑ j ∈ range`, `^`, `*`, `-`, `1`. Rocq's recursive `Rsum f n`
  (`= Σ_{k=1}^{n} f k`, `Rsum_eq`) is kept as a definition (it is local to this file).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `DK_eq_sum_Icc`: `DK n t = Σ_{k ∈ [−n, n] ⊂ ℤ} e^{ikt}` — the symmetric index set.
  * `DK_eq_fourier`: `DK n t = Σ_{k=−n}^{n} fourier k (t : AddCircle (2π))`, i.e. the kernel
    is the sum of mathlib's Fourier monomials on `ℝ/2πℤ` (`fourier`, `fourier_coe_apply`).
  * `DK_eq_Dsum`: `DK n t = (Dsum n t : ℂ)` — the two Rocq faces are the SAME function (Rocq
    proves the two closed forms separately and never relates `DK` to `Dsum`).

  FINDINGS. All results true as stated, none vacuous. Nothing about Fourier-series
  convergence is proved (in Rocq or here): the file is the two closed forms of the kernel.
  Rocq: classical Reals axioms; Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.DFTInversion
import Mathlib.Analysis.Fourier.AddCircle

namespace TDLean.Spectral.DirichletKernel

open Complex Finset

/-! ## 1. The real Dirichlet kernel -/

/-- ORACLE (definition): spectral-theory/DirichletKernel.v : Rsum.
`Rsum f n = f 1 + ⋯ + f n`. -/
noncomputable def Rsum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Rsum f k + f (k + 1)

/-- `Rsum f n = Σ_{k ∈ [1, n]} f k`. -/
theorem Rsum_eq (f : ℕ → ℝ) (n : ℕ) : Rsum f n = ∑ k ∈ Icc 1 n, f k := by
  induction n with
  | zero => simp [Rsum]
  | succ n ih =>
    rw [Rsum, ih, sum_Icc_succ_top (by omega)]

/-- ORACLE (definition): spectral-theory/DirichletKernel.v : Dsum.
`Dsum n t = 1 + 2 Σ_{k=1}^{n} cos(kt)`. -/
noncomputable def Dsum (n : ℕ) (t : ℝ) : ℝ := 1 + 2 * Rsum (fun k => Real.cos (k * t)) n

/-- ORACLE: spectral-theory/DirichletKernel.v : Dsum_S. -/
theorem Dsum_S (n : ℕ) (t : ℝ) :
    Dsum (n + 1) t = Dsum n t + 2 * Real.cos (((n + 1 : ℕ) : ℝ) * t) := by
  simp only [Dsum, Rsum]; ring

/-- ORACLE: spectral-theory/DirichletKernel.v : prod_to_sum.
`2 cos A sin B = sin(A+B) − sin(A−B)`. -/
theorem prod_to_sum (A B : ℝ) :
    2 * Real.cos A * Real.sin B = Real.sin (A + B) - Real.sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- ORACLE: spectral-theory/DirichletKernel.v : dirichlet_kernel.
The division-free closed form `Dsum n t · sin(t/2) = sin((n + 1/2) t)`. -/
theorem dirichlet_kernel (n : ℕ) (t : ℝ) :
    Dsum n t * Real.sin (t / 2) = Real.sin (((n : ℝ) + 2⁻¹) * t) := by
  induction n with
  | zero => simp [Dsum, Rsum]; ring_nf
  | succ n ih =>
    rw [Dsum_S, add_mul, ih, prod_to_sum]
    have h1 : ((n + 1 : ℕ) : ℝ) * t - t / 2 = ((n : ℝ) + 2⁻¹) * t := by push_cast; ring
    have h2 : ((n + 1 : ℕ) : ℝ) * t + t / 2 = (((n + 1 : ℕ) : ℝ) + 2⁻¹) * t := by
      push_cast; ring
    rw [h1, h2]; ring

/-- ORACLE: spectral-theory/DirichletKernel.v : dirichlet_kernel_div.
`Dsum n t = sin((n + 1/2) t) / sin(t/2)` where `sin(t/2) ≠ 0`. -/
theorem dirichlet_kernel_div (n : ℕ) (t : ℝ) (h : Real.sin (t / 2) ≠ 0) :
    Dsum n t = Real.sin (((n : ℝ) + 2⁻¹) * t) / Real.sin (t / 2) := by
  rw [← dirichlet_kernel, mul_div_cancel_right₀ _ h]

/-! ## 2. The complex kernel -/

/-- ORACLE (definition): spectral-theory/DirichletKernel.v : DK.
`DK n t = Σ_{j<2n+1} e^{i(j−n)t}` (Rocq `Csum (fun j => Cexp ((j − n) t)) (2n+1)`). -/
noncomputable def DK (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range (2 * n + 1), exp ((((j : ℝ) - n) * t : ℝ) * I)

/-- ORACLE: spectral-theory/DirichletKernel.v : DK_shift.
`DK n t = e^{−int} Σ_{j<2n+1} (e^{it})^j`. -/
theorem DK_shift (n : ℕ) (t : ℝ) :
    DK n t = exp (((-(n : ℝ) * t : ℝ) : ℂ) * I) * ∑ j ∈ range (2 * n + 1), exp (t * I) ^ j := by
  rw [DK, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring

/-- ORACLE: spectral-theory/DirichletKernel.v : dk_geom.
`(e^{it} − 1)·DK n t = e^{−int}((e^{it})^{2n+1} − 1)`. -/
theorem dk_geom (n : ℕ) (t : ℝ) :
    (exp (t * I) - 1) * DK n t
      = exp (((-(n : ℝ) * t : ℝ) : ℂ) * I) * (exp (t * I) ^ (2 * n + 1) - 1) := by
  rw [DK_shift, ← RootsOfUnity.geom_sum (exp (t * I)) (2 * n + 1)]; ring

/-- ORACLE: spectral-theory/DirichletKernel.v : dirichlet_kernel_thm. -/
theorem dirichlet_kernel_thm :
    (∀ (n : ℕ) (t : ℝ), Dsum n t * Real.sin (t / 2) = Real.sin (((n : ℝ) + 2⁻¹) * t))
    ∧ (∀ (n : ℕ) (t : ℝ), Real.sin (t / 2) ≠ 0 →
        Dsum n t = Real.sin (((n : ℝ) + 2⁻¹) * t) / Real.sin (t / 2))
    ∧ (∀ (n : ℕ) (t : ℝ), (exp (t * I) - 1) * DK n t
        = exp (((-(n : ℝ) * t : ℝ) : ℂ) * I) * (exp (t * I) ^ (2 * n + 1) - 1)) :=
  ⟨dirichlet_kernel, dirichlet_kernel_div, dk_geom⟩

/-! ## 3. Identifications -/

/-- The symmetric form: `DK n t = Σ_{k ∈ [−n, n] ⊂ ℤ} e^{ikt}`. -/
theorem DK_eq_sum_Icc (n : ℕ) (t : ℝ) :
    DK n t = ∑ k ∈ Icc (-(n : ℤ)) n, exp (((k : ℝ) * t : ℝ) * I) := by
  rw [DK]
  refine sum_nbij' (fun j => (j : ℤ) - n) (fun k => (k + n).toNat) (fun j hj => ?_)
    (fun k hk => ?_) (fun j _ => ?_) (fun k hk => ?_) (fun j _ => ?_)
  · simp only [mem_range] at hj; simp only [mem_Icc]; omega
  · simp only [mem_Icc] at hk; simp only [mem_range]; omega
  · simp
  · simp only [mem_Icc] at hk; dsimp only; omega
  · push_cast; ring_nf

/-- The kernel is the sum of mathlib's Fourier monomials on `ℝ/2πℤ`:
`DK n t = Σ_{k=−n}^{n} fourier k t`. -/
theorem DK_eq_fourier (n : ℕ) (t : ℝ) :
    DK n t = ∑ k ∈ Icc (-(n : ℤ)) n,
      fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) := by
  rw [DK_eq_sum_Icc]
  refine sum_congr rfl fun k _ => ?_
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  congr 1; push_cast; field_simp

/-- The two Rocq faces are one function: `DK n t = Dsum n t` (so `DK` is real). -/
theorem DK_eq_Dsum (n : ℕ) (t : ℝ) : DK n t = (Dsum n t : ℂ) := by
  induction n with
  | zero => simp [DK, Dsum, Rsum]
  | succ n ih =>
    have hrec : DK (n + 1) t = DK n t + (exp (((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * I)
        + exp (((-(((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) * I)) := by
      rw [DK, show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, sum_range_succ,
        sum_range_succ', DK]
      have e : ∀ j : ℕ, exp (((((j + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * t : ℝ) * I)
          = exp ((((j : ℝ) - n) * t : ℝ) * I) := fun j => by congr 2; push_cast; ring
      simp only [e]
      have e1 : exp (((((2 * n + 1 : ℕ) : ℝ) - (n : ℝ)) * t : ℝ) * I)
          = exp (((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * I) := by congr 2; push_cast; ring
      have e2 : exp (((((0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * t : ℝ) * I)
          = exp (((-(((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) * I) := by congr 2; push_cast; ring
      rw [e1, e2]; ring
    rw [hrec, ih, Dsum_S]
    push_cast
    rw [Complex.cos, show -(((n : ℂ) + 1) * t) * I = -((((n : ℂ) + 1) * t) * I) by ring]
    ring

end TDLean.Spectral.DirichletKernel
