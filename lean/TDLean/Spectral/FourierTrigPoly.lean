/-
  TDLean.Spectral.FourierTrigPoly

  ORACLE: spectral-theory/FourierTrigPoly.v

  WHAT IS PROVED. For every real trigonometric polynomial
  `f(y) = c₀ + Σ_{m=1}^{M} (a_m cos(my) + b_m sin(my))` (`fpoly`) and every `x`, the Fourier
  partial sums converge: `S_N f(x) → f(x)` (`fourier_trig_poly`). Rocq route: the C¹ localiser
  is the linear combination `g = Σ_m (a_m Gcos m + b_m Gsin m)` (`Gpoly`, packaged as `gpolyC`)
  of the modal localisers of `FourierMode`, with `g(y) sin((x−y)/2) = f(y) − f(x)` (`Hg_poly`),
  and `FourierConverge.fourier_pointwise`. All 13 Rocq results and the 6 definitions `gterm`,
  `gterm'`, `Gpoly`, `Gpoly'`, `gpolyC`, `fpoly` are ported.

  TRANSCRIPTION. Section variables `x c0 a b M` become explicit arguments (only those a
  definition uses, in Rocq order). `derivable_pt_lim` is `HasDerivAt`, `continuity` is
  `Continuous`, `Un_cv` is `Tendsto · atTop (𝓝 ·)`; `Rsum` is `DirichletKernel.Rsum`
  (`= Σ_{k ∈ [1, n]}`); `mkC1` builds a `FourierRL.C1_fun`.

  BEYOND ROCQ. `SN_trig_poly`: `S_N f = f` exactly for every `N ≥ M` (the partial sums are
  eventually constant), from the kernel representation (`SN_eq_integral`, linear in `f`) and
  `FourierMode.SN_cos_mode`/`SN_sin_mode`. `fpoly_eq_sum`: `fpoly` as a `Finset` sum.

  FINDINGS. True as stated, not vacuous. As for `FourierMode`, the convergence is trivial: a
  trigonometric polynomial of degree `M` is its own `N`-th Fourier partial sum for `N ≥ M`
  (`SN_trig_poly`). The header's "dense class" remark is not formalised in the file.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierMode

namespace TDLean.Spectral.FourierTrigPoly

open Real Filter Topology
open TDLean.Spectral.FourierRL (C1_fun cos_lam_cont sin_lam_cont)
open TDLean.Spectral.FourierKernelRep (SN)
open TDLean.Spectral.DirichletKernel (Rsum Rsum_eq Dsum)
open TDLean.Spectral.FourierRsum (Rsum_mult_r Rsum_ext_from1 Rsum_hasDerivAt Rsum_continuous)
open TDLean.Spectral.FourierMode (Gcos Gcos' Gsin Gsin' gcosC gsinC gcosC_val gsinC_val
  Gcos_derivable Gsin_derivable Gcos'_cont Gsin'_cont Hg_cos_mode Hg_sin_mode)
open TDLean.Spectral.FourierConverge (fourier_pointwise)

/-- ORACLE: spectral-theory/FourierTrigPoly.v : Rsum_minus. -/
theorem Rsum_minus (f g : ℕ → ℝ) (n : ℕ) :
    Rsum (fun k => f k - g k) n = Rsum f n - Rsum g n := by
  simp only [Rsum_eq, Finset.sum_sub_distrib]

/-! ## The localiser -/

/-- ORACLE (definition): spectral-theory/FourierTrigPoly.v : gterm.
`a_m Gcos m + b_m Gsin m`. -/
noncomputable def gterm (x : ℝ) (a b : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  a m * Gcos m x t + b m * Gsin m x t

/-- ORACLE (definition): spectral-theory/FourierTrigPoly.v : gterm'. -/
noncomputable def gterm' (x : ℝ) (a b : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  a m * Gcos' m x t + b m * Gsin' m x t

/-- ORACLE (definition): spectral-theory/FourierTrigPoly.v : Gpoly. `Σ_{m=1}^{M} gterm m`. -/
noncomputable def Gpoly (x : ℝ) (a b : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  Rsum (fun m => gterm x a b m t) M

/-- ORACLE (definition): spectral-theory/FourierTrigPoly.v : Gpoly'. -/
noncomputable def Gpoly' (x : ℝ) (a b : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  Rsum (fun m => gterm' x a b m t) M

/-- ORACLE: spectral-theory/FourierTrigPoly.v : gterm_deriv. -/
theorem gterm_deriv (x : ℝ) (a b : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    HasDerivAt (gterm x a b m) (gterm' x a b m y) y :=
  ((Gcos_derivable m x y).const_mul (a m)).add ((Gsin_derivable m x y).const_mul (b m))

/-- ORACLE: spectral-theory/FourierTrigPoly.v : gterm'_cont. -/
theorem gterm'_cont (x : ℝ) (a b : ℕ → ℝ) (m : ℕ) : Continuous (gterm' x a b m) :=
  (continuous_const.mul (Gcos'_cont m x)).add (continuous_const.mul (Gsin'_cont m x))

/-- ORACLE: spectral-theory/FourierTrigPoly.v : Gpoly_derivable. -/
theorem Gpoly_derivable (x : ℝ) (a b : ℕ → ℝ) (M : ℕ) (y : ℝ) :
    HasDerivAt (Gpoly x a b M) (Gpoly' x a b M y) y :=
  Rsum_hasDerivAt (gterm x a b) (gterm' x a b) M y fun m => gterm_deriv x a b m y

/-- ORACLE: spectral-theory/FourierTrigPoly.v : Gpoly'_cont. -/
theorem Gpoly'_cont (x : ℝ) (a b : ℕ → ℝ) (M : ℕ) : Continuous (Gpoly' x a b M) :=
  Rsum_continuous (gterm' x a b) M fun m => gterm'_cont x a b m

/-- ORACLE (definition): spectral-theory/FourierTrigPoly.v : gpolyC. `Gpoly` as a `C1_fun`. -/
noncomputable def gpolyC (x : ℝ) (a b : ℕ → ℝ) (M : ℕ) : C1_fun where
  c1 := Gpoly x a b M
  diff0 := fun t => (Gpoly_derivable x a b M t).differentiableAt
  cont1 := by
    rw [show deriv (Gpoly x a b M) = Gpoly' x a b M from
      funext fun t => (Gpoly_derivable x a b M t).deriv]
    exact Gpoly'_cont x a b M

/-- ORACLE: spectral-theory/FourierTrigPoly.v : gpolyC_val. -/
theorem gpolyC_val (x : ℝ) (a b : ℕ → ℝ) (M : ℕ) (y : ℝ) :
    (gpolyC x a b M).c1 y = Gpoly x a b M y := rfl

/-! ## The trigonometric polynomial -/

/-- ORACLE (definition): spectral-theory/FourierTrigPoly.v : fpoly.
`c₀ + Σ_{m=1}^{M} (a_m cos(my) + b_m sin(my))`. -/
noncomputable def fpoly (c0 : ℝ) (a b : ℕ → ℝ) (M : ℕ) (y : ℝ) : ℝ :=
  c0 + Rsum (fun m => a m * cos ((m : ℝ) * y) + b m * sin ((m : ℝ) * y)) M

/-- `fpoly` as a `Finset` sum over `[1, M]`. -/
theorem fpoly_eq_sum (c0 : ℝ) (a b : ℕ → ℝ) (M : ℕ) (y : ℝ) :
    fpoly c0 a b M y
      = c0 + ∑ m ∈ Finset.Icc 1 M, (a m * cos ((m : ℝ) * y) + b m * sin ((m : ℝ) * y)) := by
  rw [fpoly, Rsum_eq]

/-- ORACLE: spectral-theory/FourierTrigPoly.v : term_cont. -/
theorem term_cont (a b : ℕ → ℝ) (m : ℕ) :
    Continuous fun t => a m * cos ((m : ℝ) * t) + b m * sin ((m : ℝ) * t) :=
  (continuous_const.mul (cos_lam_cont m)).add (continuous_const.mul (sin_lam_cont m))

/-- ORACLE: spectral-theory/FourierTrigPoly.v : fpoly_cont. -/
theorem fpoly_cont (c0 : ℝ) (a b : ℕ → ℝ) (M : ℕ) : Continuous (fpoly c0 a b M) :=
  continuous_const.add (Rsum_continuous _ M fun m => term_cont a b m)

/-! ## The localiser identity -/

/-- ORACLE: spectral-theory/FourierTrigPoly.v : Gcos_mult. -/
theorem Gcos_mult (x : ℝ) (m : ℕ) (y : ℝ) :
    Gcos m x y * sin ((x - y) / 2) = cos ((m : ℝ) * y) - cos ((m : ℝ) * x) := by
  rw [← gcosC_val m x y]; exact Hg_cos_mode m x y

/-- ORACLE: spectral-theory/FourierTrigPoly.v : Gsin_mult. -/
theorem Gsin_mult (x : ℝ) (m : ℕ) (y : ℝ) :
    Gsin m x y * sin ((x - y) / 2) = sin ((m : ℝ) * y) - sin ((m : ℝ) * x) := by
  rw [← gsinC_val m x y]; exact Hg_sin_mode m x y

/-- ORACLE: spectral-theory/FourierTrigPoly.v : gterm_localises.
`(a_m Gcos + b_m Gsin)(y) · sin((x−y)/2) = mode(y) − mode(x)`. -/
theorem gterm_localises (x : ℝ) (a b : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    gterm x a b m y * sin ((x - y) / 2)
      = (a m * cos ((m : ℝ) * y) + b m * sin ((m : ℝ) * y))
        - (a m * cos ((m : ℝ) * x) + b m * sin ((m : ℝ) * x)) := by
  rw [gterm, show (a m * Gcos m x y + b m * Gsin m x y) * sin ((x - y) / 2)
      = a m * (Gcos m x y * sin ((x - y) / 2)) + b m * (Gsin m x y * sin ((x - y) / 2)) by ring,
    Gcos_mult, Gsin_mult]
  ring

/-- ORACLE: spectral-theory/FourierTrigPoly.v : Hg_poly.
`g(y) · sin((x−y)/2) = f(y) − f(x)` for all `y`. -/
theorem Hg_poly (x c0 : ℝ) (a b : ℕ → ℝ) (M : ℕ) (y : ℝ) :
    (gpolyC x a b M).c1 y * sin ((x - y) / 2) = fpoly c0 a b M y - fpoly c0 a b M x := by
  rw [gpolyC_val, Gpoly, Rsum_mult_r,
    Rsum_ext_from1 _ (fun m => (a m * cos ((m : ℝ) * y) + b m * sin ((m : ℝ) * y))
      - (a m * cos ((m : ℝ) * x) + b m * sin ((m : ℝ) * x))) M
      (fun k => gterm_localises x a b (k + 1) y),
    Rsum_minus, fpoly, fpoly]
  ring

/-- ORACLE: spectral-theory/FourierTrigPoly.v : fourier_trig_poly.
**`S_N f(x) → f(x)`** for every trigonometric polynomial `f` and every `x`. -/
theorem fourier_trig_poly (x c0 : ℝ) (a b : ℕ → ℝ) (M : ℕ) :
    Tendsto (fun N => SN (fpoly c0 a b M) (fpoly_cont c0 a b M) N x) atTop
      (𝓝 (fpoly c0 a b M x)) :=
  fourier_pointwise _ (fpoly_cont c0 a b M) x (gpolyC x a b M) (Hg_poly x c0 a b M)

/-! ## Beyond Rocq: a trigonometric polynomial is its own Fourier partial sum -/

/-- `S_N f(x) = (2π)⁻¹ ∫_{−π}^{π} f(y) D_N(x − y) dy` (linear in `f`). -/
theorem SN_eq_integral (f : ℝ → ℝ) (Cf : Continuous f) (N : ℕ) (x : ℝ) :
    SN f Cf N x = (2 * π)⁻¹ * ∫ y in -π..π, f y * Dsum N (x - y) := by
  rw [FourierKernelRep.kernel_representation, FourierKernelRep.KN_eq]

/-- **`S_N f = f` for every `N ≥ M`**: the Fourier partial sums of a trigonometric polynomial
of degree `M` are eventually equal to it. -/
theorem SN_trig_poly (c0 : ℝ) (a b : ℕ → ℝ) (M N : ℕ) (hN : M ≤ N) (x : ℝ) :
    SN (fpoly c0 a b M) (fpoly_cont c0 a b M) N x = fpoly c0 a b M x := by
  have cD := FourierKernelRep.cont_Dshift N x
  have hc : ∀ m : ℕ, m ≤ N →
      (2 * π)⁻¹ * ∫ y in -π..π, cos ((m : ℝ) * y) * Dsum N (x - y) = cos ((m : ℝ) * x) := by
    intro m hm
    rw [← SN_eq_integral _ (cos_lam_cont m)]
    exact FourierMode.SN_cos_mode m N hm x
  have hs : ∀ m : ℕ, m ≤ N →
      (2 * π)⁻¹ * ∫ y in -π..π, sin ((m : ℝ) * y) * Dsum N (x - y) = sin ((m : ℝ) * x) := by
    intro m hm
    rw [← SN_eq_integral _ (sin_lam_cont m)]
    exact FourierMode.SN_sin_mode m N hm x
  have h0 := hc 0 (Nat.zero_le N)
  simp only [Nat.cast_zero, zero_mul, cos_zero, one_mul] at h0
  have e : ∀ y, fpoly c0 a b M y * Dsum N (x - y) = c0 * Dsum N (x - y)
      + ∑ m ∈ Finset.Icc 1 M, (a m * (cos ((m : ℝ) * y) * Dsum N (x - y))
        + b m * (sin ((m : ℝ) * y) * Dsum N (x - y))) := by
    intro y
    rw [fpoly_eq_sum, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have iC : ∀ m : ℕ, IntervalIntegrable (fun y => a m * (cos ((m : ℝ) * y) * Dsum N (x - y)))
      MeasureTheory.volume (-π) π := fun m =>
    (continuous_const.mul ((cos_lam_cont m).mul cD)).intervalIntegrable _ _
  have iS : ∀ m : ℕ, IntervalIntegrable (fun y => b m * (sin ((m : ℝ) * y) * Dsum N (x - y)))
      MeasureTheory.volume (-π) π := fun m =>
    (continuous_const.mul ((sin_lam_cont m).mul cD)).intervalIntegrable _ _
  rw [SN_eq_integral, fpoly_eq_sum]
  simp_rw [e]
  have iSum : IntervalIntegrable (fun y => ∑ m ∈ Finset.Icc 1 M,
      (a m * (cos ((m : ℝ) * y) * Dsum N (x - y)) + b m * (sin ((m : ℝ) * y) * Dsum N (x - y))))
      MeasureTheory.volume (-π) π :=
    Continuous.intervalIntegrable (by have := DirichletIntegral.Dsum_continuous N; fun_prop) _ _
  have i0 : IntervalIntegrable (fun y => c0 * Dsum N (x - y)) MeasureTheory.volume (-π) π :=
    (cD.const_mul c0).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i0 iSum,
    intervalIntegral.integral_finset_sum fun m _ => (iC m).add (iS m),
    intervalIntegral.integral_const_mul, mul_add, Finset.mul_sum]
  congr 1
  · linear_combination c0 * h0
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := le_trans (Finset.mem_Icc.1 hm).2 hN
    rw [intervalIntegral.integral_add (iC m) (iS m), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← hc m hmN, ← hs m hmN]
    ring

end TDLean.Spectral.FourierTrigPoly
