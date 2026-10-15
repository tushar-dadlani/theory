/-
  TDLean.Spectral.ExplicitFormulaXiLogDeriv

  ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v

  WHAT THE ROCQ FILE PROVES. The log-derivative of the completed `ξ` on `Re z > 1`, factor by
  factor, from `XiC = prefac · (archexp · GammaC(z/2)) · zF` (`CZetaXiComplex.RHSz`,
  `XiC_completed_complex`):
  * `mul_logderiv`: `f' = a f`, `g' = b g ⇒ (fg)' = (a + b) fg`;
  * `C1_minus_ne0`, `zF_ne0_gt1` (`ζ(z) ≠ 0` for `Re z > 1`, `CEulerProductZeta.zetaC_nonzero`);
  * `prefac_logform`, `zF_logform`: the factors in the form `f' = a f`;
  * `XiC_logderiv`: for `Re z > 1` and derivative witnesses `dG` of `GammaC` at `z/2` and `dz`
    of `zF` at `z`, `ξ'(z) = ξ(z) · [1/z + 1/(z − 1) − ½ log π + ½ digamma(z/2) dG + dz/ζ(z)]`.
  All 6 Rocq results are ported with their names and statements.

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z`; `Cinv` is `⁻¹`; `Cminus C1 z` is
  `1 − z`; `RtoC (- / 2 * ln PI)` is `((−2⁻¹ · log π : ℝ) : ℂ)`; `halfz`, `prefac`, `archexp`,
  `RHSz` are `CZetaXiComplex`'s, `zF` is `ZetaFn.zF`, `digamma` is
  `ExplicitFormulaDigamma.digamma`.

  BEYOND ROCQ.
  * `logDeriv_XiC_eq`: mathlib form on `Re z > 0`, `z ≠ 1`, `ζ(z) ≠ 0` (not only `Re z > 1`):
    `ξ'/ξ = 1/z + 1/(z − 1) − ½ log π + ½ Γ'/Γ(z/2) + ζ'/ζ` (`ζ = TDLean.Zeta.zetaCont`,
    `Complex.Gamma`), a rearrangement of `ExplicitFormulaXiZetaBridge.logDeriv_zetaCont_eq`.
  * **`logDeriv_XiC_hadamard`: `ξ'/ξ` as a sum over the zeros.** For every enumeration `ρ` of
    the zeros of `ξ` with multiplicity (`ZeroEnum ρ`) there is a constant `B` with
        `ξ'/ξ(z) = B + Σₙ [1/(z − ρₙ) + 1/ρₙ]`   for every `z` with `ξ(z) ≠ 0`
    (the partial sums converge; `XiProdFactor.xi_hadamard`, `ξ = e^{A + Bz} ∏ Efac`, and
    `CSpecDet.hadProd_logDeriv`). This is the input the Rocq header calls "the one remaining
    Stage-C input".
  * **`logDeriv_zetaCont_hadamard`**: hence, with the same `B`, for `Re z > 0`, `z ≠ 1`,
    `ζ(z) ≠ 0`: `ζ'/ζ(z) = B + Σₙ [1/(z − ρₙ) + 1/ρₙ] − 1/z − 1/(z − 1) + ½ log π
    − ½ Γ'/Γ(z/2)`.

  FINDINGS. All true as stated, none vacuous. `XiC_logderiv` holds only on `Re z > 1` as stated
  (where `zF = ζ ≠ 0` by the Euler product); `logDeriv_XiC_eq` extends it to `Re z > 0` away from
  zeros of `ζ`. Nothing here locates a zero of `ξ`; `B` is not computed (classically
  `B = −Σ Re(1/ρ)`, not proved here). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ExplicitFormulaXiZetaBridge
import TDLean.Spectral.ExplicitFormulaDigamma
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.XiProdFactor
import TDLean.Spectral.CSpecDet

namespace TDLean.Spectral.ExplicitFormulaXiLogDeriv

open Complex Filter Topology
open TDLean.Spectral.GammaC (GammaC)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CZetaXiComplex (halfz prefac archexp RHSz XiC_completed_complex prefac_eq)
open TDLean.Spectral.ZetaFn (zF zF_eq)
open TDLean.Spectral.ExplicitFormulaDigamma (digamma gammahalf_deriv_logform)
open TDLean.Spectral.ExplicitFormulaXiZetaBridge (dprefac prefac_deriv archexp_deriv darchexp
  archexp_ne_zero Ffac XiC_eventuallyEq_Ffac logDeriv_zetaCont_eq)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.XiHadamardProd (hadProd zeroEnum_hadSeq hadProd_differentiable
  hadProd_eq_zero_iff)
open TDLean.Spectral.CSpecDet (lterm hadProd_logDeriv)
open TDLean.Spectral.CSeries (Cpsum)

/-- ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v : mul_logderiv.
`f' = a f` and `g' = b g` give `(fg)' = (a + b) fg`. -/
theorem mul_logderiv (f g : ℂ → ℂ) (z a b : ℂ) (Hf : HasDerivAt f (a * f z) z)
    (Hg : HasDerivAt g (b * g z) z) :
    HasDerivAt (fun w => f w * g w) ((a + b) * (f z * g z)) z := by
  convert Hf.mul Hg using 1; ring

/-- ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v : C1_minus_ne0. -/
theorem C1_minus_ne0 (z : ℂ) (Hz : 1 < z.re) : 1 - z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; linarith

/-- ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v : prefac_logform.
`prefac' = (1/z + 1/(z − 1)) · prefac` for `z ≠ 0, 1`. -/
theorem prefac_logform (z : ℂ) (Hz : z ≠ 0) (Hz1 : z - 1 ≠ 0) :
    HasDerivAt prefac ((z⁻¹ + (z - 1)⁻¹) * prefac z) z := by
  convert prefac_deriv z using 1
  unfold dprefac prefac
  push_cast
  field_simp

/-- ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v : zF_logform. -/
theorem zF_logform (z dz : ℂ) (Hdz : HasDerivAt zF dz z) (Hne : zF z ≠ 0) :
    HasDerivAt zF (dz * (zF z)⁻¹ * zF z) z := by
  rwa [inv_mul_cancel_right₀ Hne]

/-- ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v : zF_ne0_gt1.
`ζ(z) ≠ 0` for `Re z > 1` (Euler product). -/
theorem zF_ne0_gt1 (z : ℂ) (Hz : 1 < z.re) : zF z ≠ 0 := by
  have H0 : 0 < z.re := by linarith
  have H1 := C1_minus_ne0 z Hz
  rw [zF_eq z H0 H1]
  exact CEulerProductZeta.zetaC_nonzero z Hz H0 H1

/-- ORACLE: spectral-theory/ExplicitFormulaXiLogDeriv.v : XiC_logderiv.
For `Re z > 1`, `dG = GammaC'(z/2)`, `dz = zF'(z)`:
`ξ'(z) = [1/z + 1/(z − 1) − ½ log π + ½ digamma(z/2) dG + dz/zF(z)] · ξ(z)`. -/
theorem XiC_logderiv (z : ℂ) (Hz : 1 < z.re) (dG dz : ℂ)
    (HdG : HasDerivAt GammaC dG (halfz z)) (Hdz : HasDerivAt zF dz z) :
    HasDerivAt XiC
      (((z⁻¹ + (z - 1)⁻¹) + (((-2⁻¹ * Real.log Real.pi : ℝ) : ℂ)
        + (((2⁻¹ : ℝ) : ℂ) * digamma (halfz z) dG + dz * (zF z)⁻¹))) * XiC z) z := by
  have Hz0 : 0 < z.re := by linarith
  have Hz1 : z ≠ 0 := by rintro rfl; simp at Hz0
  have Hz1' : z - 1 ≠ 0 := fun h => C1_minus_ne0 z Hz (by rw [← neg_sub, h, neg_zero])
  have Hp := prefac_logform z Hz1 Hz1'
  have Ha : HasDerivAt archexp (((-2⁻¹ * Real.log Real.pi : ℝ) : ℂ) * archexp z) z :=
    archexp_deriv z
  have Hg := gammahalf_deriv_logform z Hz0 dG HdG
  have Hz' := zF_logform z dz Hdz (zF_ne0_gt1 z Hz)
  have Hag := mul_logderiv archexp (fun w => GammaC (halfz w)) z _ _ Ha Hg
  have Hpag := mul_logderiv prefac (fun w => archexp w * GammaC (halfz w)) z _ _ Hp Hag
  have Hfull := mul_logderiv (fun w => prefac w * (archexp w * GammaC (halfz w))) zF z _ _
    Hpag Hz'
  have ho : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have Hev : XiC =ᶠ[𝓝 z] RHSz := by
    filter_upwards [ho.mem_nhds Hz] with w hw using XiC_completed_complex w hw
  have HR : HasDerivAt RHSz _ z := Hfull
  rw [XiC_completed_complex z Hz]
  refine (HR.congr_of_eventuallyEq Hev).congr_deriv ?_
  simp only [RHSz]
  ring

/-! ## Beyond Rocq -/

/-- **`ξ'/ξ` in mathlib form**, on `Re z > 0`, `z ≠ 1`, `ζ(z) ≠ 0`:
`ξ'/ξ = 1/z + 1/(z − 1) − ½ log π + ½ Γ'/Γ(z/2) + ζ'/ζ`. -/
theorem logDeriv_XiC_eq (z : ℂ) (H0 : 0 < z.re) (H1 : z ≠ 1)
    (Hζ : TDLean.Zeta.zetaCont z ≠ 0) :
    logDeriv XiC z = z⁻¹ + (z - 1)⁻¹ - ((2⁻¹ * Real.log Real.pi : ℝ) : ℂ)
      + 2⁻¹ * logDeriv Complex.Gamma (z / 2) + logDeriv TDLean.Zeta.zetaCont z := by
  rw [logDeriv_zetaCont_eq z H0 H1 Hζ]; ring

/-- `ξ(z) ≠ 0` when `Re z > 0`, `z ≠ 1` and `ζ(z) ≠ 0`. -/
theorem XiC_ne_zero_of_zetaCont (z : ℂ) (H0 : 0 < z.re) (H1 : z ≠ 1)
    (Hζ : TDLean.Zeta.zetaCont z ≠ 0) : XiC z ≠ 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at H0
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 H1
  have hre : 0 < (z / 2).re := by simp; linarith
  rw [(XiC_eventuallyEq_Ffac z H0 H1).eq_of_nhds, Ffac]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (archexp_ne_zero z))
    (Complex.Gamma_ne_zero_of_re_pos hre)) Hζ
  rw [prefac_eq]; exact div_ne_zero (mul_ne_zero hz0 hz1) two_ne_zero

/-- **`ξ'/ξ` as a sum over the zeros of `ξ`.** For every enumeration `ρ` of the zeros of `ξ`
with multiplicity there is `B` with `B + Σ_{n ≤ N} [1/(z − ρₙ) + 1/ρₙ] → ξ'/ξ(z)` at every
`z` with `ξ(z) ≠ 0`. -/
theorem logDeriv_XiC_hadamard {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    ∃ B : ℂ, ∀ z, XiC z ≠ 0 →
      Tendsto (fun N => B + Cpsum (lterm rho z) N) atTop (𝓝 (logDeriv XiC z)) := by
  obtain ⟨A, B, hAB⟩ := XiProdFactor.xi_hadamard h
  have hs := zeroEnum_hadSeq h
  refine ⟨B, fun z hz => ?_⟩
  have hXi : XiC = fun w => Complex.exp (A + B * w) * hadProd rho w := funext hAB
  have hP : hadProd rho z ≠ 0 := fun h0 => hz (by rw [hAB z, h0, mul_zero])
  have hnot : ∀ k, z ≠ rho k := fun k hk => hP ((hadProd_eq_zero_iff hs z).2 ⟨k, hk.symm⟩)
  have hE : HasDerivAt (fun w => Complex.exp (A + B * w)) (Complex.exp (A + B * z) * (B * 1)) z :=
    (((hasDerivAt_id z).const_mul B).const_add A).cexp
  have hlog : logDeriv XiC z = B + logDeriv (hadProd rho) z := by
    rw [hXi, logDeriv_mul (f := fun w => Complex.exp (A + B * w)) (g := hadProd rho) z
      (Complex.exp_ne_zero _) hP hE.differentiableAt (hadProd_differentiable hs z),
      logDeriv_apply, hE.deriv]
    field_simp [Complex.exp_ne_zero]
  rw [hlog]
  exact (hadProd_logDeriv hs hnot).const_add B

/-- **`ζ'/ζ` over the zeros of `ξ`**: with `B` from `logDeriv_XiC_hadamard`, for `Re z > 0`,
`z ≠ 1`, `ζ(z) ≠ 0`, `B + Σ_{n ≤ N}[1/(z − ρₙ) + 1/ρₙ] − 1/z − 1/(z − 1) + ½ log π − ½ Γ'/Γ(z/2)`
tends to `ζ'/ζ(z)`. -/
theorem logDeriv_zetaCont_hadamard {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    ∃ B : ℂ, ∀ z, 0 < z.re → z ≠ 1 → TDLean.Zeta.zetaCont z ≠ 0 →
      Tendsto (fun N => B + Cpsum (lterm rho z) N - z⁻¹ - (z - 1)⁻¹
          + ((2⁻¹ * Real.log Real.pi : ℝ) : ℂ) - 2⁻¹ * logDeriv Complex.Gamma (z / 2))
        atTop (𝓝 (logDeriv TDLean.Zeta.zetaCont z)) := by
  obtain ⟨B, hB⟩ := logDeriv_XiC_hadamard h
  refine ⟨B, fun z H0 H1 Hζ => ?_⟩
  rw [logDeriv_zetaCont_eq z H0 H1 Hζ]
  have ht := hB z (XiC_ne_zero_of_zetaCont z H0 H1 Hζ)
  exact ((((ht.sub_const _).sub_const _).add_const _).sub_const _)

end TDLean.Spectral.ExplicitFormulaXiLogDeriv
