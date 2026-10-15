/-
  TDLean.Spectral.XiRealGrowth

  ORACLE: spectral-theory/XiRealGrowth.v

  WHAT THE ROCQ FILE PROVES. `Γ(n + 1) = n!` for Rocq's `Gam` (`Gam_nat`). For `M ≥ 1`,
  `N = M + 1`, `s = 2N` (section `AtEven`, here explicit arguments; Rocq's `Let`s are the
  abbreviations `N`, `s`): positivity/size facts (`N_ge2`, `s_gt1`, `s_pos`, `s_ne1`,
  `shalf_pos`, `shalf_eq`, `Pfac_pos`, `Gfac_pos`, `Zfac_ge1`, `head_pos`), the closed form
    `‖XiC (2N)‖ = N (2N − 1) π^{−N} M! ζ(2N)`                         (`xi_even_value`)
  (from `ZetaXiLink.XiC_is_completed_zeta`, `ζ = Ell2ZetaCont.zeta_cont`), and with
  `StirlingSharp.Tlog_sharp` and `ζ(2N) ≥ 1`:
    `log (N(2N − 1)) − N log π + (M log M − M + 1) ≤ log ‖XiC (2N)‖`   (`xi_real_growth`).
  All 14 Rocq results are ported with their names (`INR_S_pos` included).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC = TDLean.FE.xi`: `xi_even_eq` gives `ξ(2N) = N (2N − 1) π^{−N} M! ζ(2N)` as a
    complex number, with `ζ = TDLean.Zeta.zetaCont` (`Ell2ZetaCont.zeta_cont_eq_zetaCont`)
    and `M! = Real.Gamma N`.
  * `xi_even_value_ge`: `‖XiC (2N)‖ ≥ M!/π^N`, for every `M` (the closed form needs no `M ≥ 1`).
  * `xi_even_superexponential`: for every `C > 0`, `C^M / ‖ξ(2(M + 1))‖ → 0`, i.e. `ξ` grows
    faster than every exponential along the even integers (no bound `A e^{B‖z‖}` holds).

  FINDINGS. True as stated; nothing vacuous. `M ≥ 1` is used only for the Stirling step of
  `xi_real_growth` (`0 · log 0 − 0 + 1 = 1 > log 0! = 0`); `xi_even_value` and the `Let`
  facts other than `N_ge2` hold for all `M`. The header's conclusion "so ξ has infinitely
  many zeros" (via Jensen) is NOT proved here: only the real-axis lower
  bound is. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaXiLink
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.GammaExtend
import TDLean.Spectral.GammaOne
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.StirlingSharp

namespace TDLean.Spectral.XiRealGrowth

open Real Filter Topology
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.GammaReal (Gam)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-! ## A. `Γ` at a natural argument -/

/-- ORACLE: spectral-theory/XiRealGrowth.v : INR_S_pos. -/
theorem INR_S_pos (N : ℕ) : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity

/-- ORACLE: spectral-theory/XiRealGrowth.v : Gam_nat. `Gam (N + 1) = N!`
(`= GammaRecur.Gam_nat`; Rocq's proof argument is dropped). -/
theorem Gam_nat (N : ℕ) : Gam ((N + 1 : ℕ) : ℝ) = (N.factorial : ℝ) := by
  push_cast; exact GammaRecur.Gam_nat N

/-! ## B. `ξ` at an even integer, in closed form -/

/-- Rocq's section `Let N := S M`. -/
abbrev N (M : ℕ) : ℕ := M + 1

/-- Rocq's section `Let s := 2 * INR N`. -/
noncomputable abbrev s (M : ℕ) : ℝ := 2 * (N M : ℝ)

/-- ORACLE: spectral-theory/XiRealGrowth.v : N_ge2. -/
theorem N_ge2 (M : ℕ) (HM : 1 ≤ M) : 2 ≤ (N M : ℝ) := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast HM
  push_cast; linarith

theorem N_ge1 (M : ℕ) : 1 ≤ (N M : ℝ) := by push_cast; linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]

/-- ORACLE: spectral-theory/XiRealGrowth.v : s_gt1. (`M ≥ 1` is not needed.) -/
theorem s_gt1 (M : ℕ) : 1 < s M := by have := N_ge1 M; unfold s; linarith

/-- ORACLE: spectral-theory/XiRealGrowth.v : s_pos. -/
theorem s_pos (M : ℕ) : 0 < s M := by linarith [s_gt1 M]

/-- ORACLE: spectral-theory/XiRealGrowth.v : s_ne1. -/
theorem s_ne1 (M : ℕ) : s M ≠ 1 := (s_gt1 M).ne'

/-- ORACLE: spectral-theory/XiRealGrowth.v : shalf_pos. -/
theorem shalf_pos (M : ℕ) : 0 < s M / 2 := by linarith [s_gt1 M]

/-- ORACLE: spectral-theory/XiRealGrowth.v : shalf_eq. -/
theorem shalf_eq (M : ℕ) : s M / 2 = ((M + 1 : ℕ) : ℝ) := by unfold s N; ring

/-- ORACLE: spectral-theory/XiRealGrowth.v : Pfac_pos. -/
theorem Pfac_pos (M : ℕ) : 0 < π ^ (-(s M / 2)) := Real.rpow_pos_of_pos Real.pi_pos _

/-- ORACLE: spectral-theory/XiRealGrowth.v : Gfac_pos. -/
theorem Gfac_pos (M : ℕ) : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos

/-- ORACLE: spectral-theory/XiRealGrowth.v : Zfac_ge1. `ζ(2N) ≥ 1`. -/
theorem Zfac_ge1 (M : ℕ) : 1 ≤ zeta_cont (s M) :=
  CEulerProductZeta.zeta_cont_ge1 _ (s_pos M) (s_ne1 M) (s_gt1 M)

/-- ORACLE: spectral-theory/XiRealGrowth.v : head_pos. -/
theorem head_pos (M : ℕ) : 0 < (N M : ℝ) * (2 * (N M : ℝ) - 1) := by
  have := N_ge1 M; nlinarith

/-- `π^{−s/2} = (π^N)⁻¹`. -/
theorem Pfac_eq (M : ℕ) : π ^ (-(s M / 2)) = (π ^ (N M))⁻¹ := by
  rw [shalf_eq, Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast]

/-- `XiC (2N) = N (2N − 1) π^{−N} M! ζ(2N)` as a complex number. -/
theorem XiC_even_eq (M : ℕ) :
    XiC (s M : ℂ) = (((N M : ℝ) * (2 * (N M : ℝ) - 1) * π ^ (-(s M / 2)) * M.factorial
      * zeta_cont (s M) : ℝ) : ℂ) := by
  rw [ZetaXiLink.XiC_is_completed_zeta (s M) (s_pos M) (s_ne1 M) (shalf_pos M) (s_gt1 M),
    shalf_eq, Gam_nat, ← shalf_eq]
  congr 1
  unfold s; ring

/-- ORACLE: spectral-theory/XiRealGrowth.v : xi_even_value.
`‖XiC (2N)‖ = N (2N − 1) π^{−N} M! ζ(2N)` (Rocq assumes `M ≥ 1`; unused). -/
theorem xi_even_value (M : ℕ) :
    ‖XiC (s M : ℂ)‖ = (N M : ℝ) * (2 * (N M : ℝ) - 1) * π ^ (-(s M / 2)) * M.factorial
      * zeta_cont (s M) := by
  rw [XiC_even_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  have := head_pos M; have := Pfac_pos M; have := Gfac_pos M; have := Zfac_ge1 M
  positivity

/-! ## C. The logarithm, bounded below by Stirling -/

/-- ORACLE: spectral-theory/XiRealGrowth.v : xi_real_growth. For `M ≥ 1`, `N = M + 1`:
`log (N(2N − 1)) − N log π + (M log M − M + 1) ≤ log ‖XiC (2N)‖`. -/
theorem xi_real_growth (M : ℕ) (HM : 1 ≤ M) :
    Real.log ((N M : ℝ) * (2 * (N M : ℝ) - 1)) - (N M : ℝ) * Real.log π
      + ((M : ℝ) * Real.log M - M + 1) ≤ Real.log ‖XiC (s M : ℂ)‖ := by
  have hh := head_pos M
  have hp := Pfac_pos M
  have hg := Gfac_pos M
  have hz := Zfac_ge1 M
  set A := (N M : ℝ) * (2 * (N M : ℝ) - 1) with hA
  set P := π ^ (-(s M / 2)) with hP
  set F := (M.factorial : ℝ) with hF
  set Z := zeta_cont (s M) with hZ
  rw [xi_even_value, ← hA, ← hP, ← hF, ← hZ,
    Real.log_mul (x := A * P * F) (y := Z) (by positivity) (by linarith),
    Real.log_mul (x := A * P) (y := F) (by positivity) hg.ne',
    Real.log_mul (x := A) (y := P) hh.ne' hp.ne']
  have hlnP : Real.log (π ^ (-(s M / 2))) = -(N M : ℝ) * Real.log π := by
    rw [Real.log_rpow Real.pi_pos, shalf_eq]
  have hlnG := (StirlingSharp.Tlog_sharp_factorial M HM).1
  have hlnZ : 0 ≤ Real.log (zeta_cont (s M)) := Real.log_nonneg hz
  rw [hlnP]
  linarith

/-! ## D. Beyond Rocq -/

/-- **Beyond Rocq.** `ξ(2N) = N (2N − 1) π^{−N} Γ(N) ζ(2N)` (`TDLean.FE.xi`, mathlib's
`Real.Gamma`, the repository's `TDLean.Zeta.zetaCont`). -/
theorem xi_even_eq (M : ℕ) :
    TDLean.FE.xi (s M : ℂ) = (N M : ℂ) * (2 * (N M : ℂ) - 1) * ((π ^ (N M) : ℝ) : ℂ)⁻¹
      * (Real.Gamma (N M) : ℂ) * TDLean.Zeta.zetaCont (s M : ℂ) := by
  have hG : Real.Gamma (N M) = M.factorial := by
    rw [show ((N M : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial M
  rw [← RiemannXiEntire.XiC_eq_xi, XiC_even_eq, Ell2ZetaCont.zeta_cont_eq_zetaCont _ (s_ne1 M),
    Pfac_eq, hG]
  push_cast; ring

/-- **Beyond Rocq.** `‖XiC (2N)‖ ≥ M!/π^N` for every `M`. -/
theorem xi_even_value_ge (M : ℕ) : (M.factorial : ℝ) / π ^ (N M) ≤ ‖XiC (s M : ℂ)‖ := by
  rw [xi_even_value, Pfac_eq]
  have hh : 1 ≤ (N M : ℝ) * (2 * (N M : ℝ) - 1) := by have := N_ge1 M; nlinarith
  have hz := Zfac_ge1 M
  have hg := Gfac_pos M
  have hP : 0 < (π ^ (N M))⁻¹ := by positivity
  have h1 : (M.factorial : ℝ) / π ^ (N M) = 1 * (π ^ (N M))⁻¹ * M.factorial * 1 := by
    rw [div_eq_mul_inv]; ring
  rw [h1]
  gcongr

/-- **Beyond Rocq.** `ξ` grows faster than every exponential along the even integers:
for every `C > 0`, `C^M / ‖ξ(2(M + 1))‖ → 0`. -/
theorem xi_even_superexponential (C : ℝ) (hC : 0 < C) :
    Tendsto (fun M : ℕ => C ^ M / ‖TDLean.FE.xi (s M : ℂ)‖) atTop (𝓝 0) := by
  rw [← RiemannXiEntire.XiC_eq_xi]
  have hlim : Tendsto (fun M : ℕ => π * ((C * π) ^ M / M.factorial)) atTop (𝓝 (π * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (C * π)).const_mul π
  rw [mul_zero] at hlim
  refine squeeze_zero (fun M => by positivity) (fun M => ?_) hlim
  have hg := Gfac_pos M
  have hlow := xi_even_value_ge M
  have hpos : 0 < (M.factorial : ℝ) / π ^ (N M) := by positivity
  calc C ^ M / ‖XiC (s M : ℂ)‖ ≤ C ^ M / ((M.factorial : ℝ) / π ^ (N M)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hlow
    _ = π * ((C * π) ^ M / M.factorial) := by
        rw [N, pow_succ, mul_pow]; field_simp

end TDLean.Spectral.XiRealGrowth
