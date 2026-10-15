/-
  TDLean.Spectral.ExplicitFormulaXiZetaBridge

  ORACLE: spectral-theory/ExplicitFormulaXiZetaBridge.v

  WHAT THE ROCQ FILE PROVES. The two elementary log-derivative terms of the bridge
  `ζ'/ζ = ξ'/ξ − 1/z − 1/(z − 1) + ½ log π − ½ (Γ'/Γ)(z/2)` (the bridge itself is only in the
  Rocq header):
  * `prefac_deriv`, `prefac_logderiv`: `prefac z = ½ z (z − 1)` has derivative
    `dprefac z = ½ ((z − 1) + z)` and `dprefac/prefac = 1/z + 1/(z − 1)` (`z ≠ 0, 1`);
  * `archexp_deriv`, `archexp_logderiv`: `archexp z = π^{−z/2}` has derivative
    `darchexp z = −½ log π · π^{−z/2}` and `darchexp/archexp = −½ log π`;
  * helper `RtoC_half_ne0`. All 5 results and the 2 definitions are ported with their names.

  BEYOND ROCQ (mathlib's `logDeriv`, `Complex.Gamma`; the repository's `TDLean.Zeta.zetaCont`).
  * `logDeriv_prefac`, `logDeriv_archexp`: the two terms as `logDeriv`.
  * **`logDeriv_zetaCont_eq`**: the master identity the header announces, proved: for
    `Re z > 0`, `z ≠ 1`, `ζ(z) ≠ 0`,
    `logDeriv ζ z = logDeriv XiC z − 1/z − 1/(z − 1) + ½ log π − ½ logDeriv Γ (z/2)`,
    from `XiC = ½ z(z − 1) π^{−z/2} Γ(z/2) ζ(z)` near `z` (`CZetaXiComplex.XiC_eq_RHSz`).
    `ξ'/ξ` is not expanded over the zeros here (the Hadamard product is
    `XiProdFactor.xi_hadamard`; its logarithmic derivative is not taken in this module).

  FINDINGS. All true, none vacuous. The hypotheses `z ≠ 0`, `z − 1 ≠ 0` of `prefac_logderiv`
  are needed (both sides differ at `z = 0`: `dprefac 0 / prefac 0 = 0`, `1/0 + 1/(−1) = −1`).
  Nothing here concerns the location of ζ's zeros.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaXiComplex
import TDLean.Spectral.CZetaDeriv2
import TDLean.Spectral.ZetaStripConfinement

namespace TDLean.Spectral.ExplicitFormulaXiZetaBridge

open Complex Filter Topology
open TDLean.Spectral.CZetaXiComplex (prefac archexp prefac_eq archexp_eq)
open TDLean.Spectral.RiemannXiEntire (XiC)

/-- ORACLE: spectral-theory/ExplicitFormulaXiZetaBridge.v : RtoC_half_ne0. `(1/2 : ℂ) ≠ 0`. -/
theorem RtoC_half_ne0 : ((2⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num

/-! ## `prefac z = ½ z (z − 1)` -/

/-- ORACLE (definition): spectral-theory/ExplicitFormulaXiZetaBridge.v : dprefac.
`½ ((z − 1) + z)`. -/
noncomputable def dprefac (z : ℂ) : ℂ := ((2⁻¹ : ℝ) : ℂ) * ((z - 1) + z)

/-- ORACLE: spectral-theory/ExplicitFormulaXiZetaBridge.v : prefac_deriv.
`prefac' = dprefac`. -/
theorem prefac_deriv (z : ℂ) : HasDerivAt prefac (dprefac z) z := by
  have h : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (z - 1) + z * 1) z :=
    (hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const 1)
  have := h.const_mul ((2⁻¹ : ℝ) : ℂ)
  convert this using 1
  unfold dprefac; ring

/-- ORACLE: spectral-theory/ExplicitFormulaXiZetaBridge.v : prefac_logderiv.
`dprefac z / prefac z = 1/z + 1/(z − 1)` for `z ≠ 0`, `z − 1 ≠ 0`. -/
theorem prefac_logderiv (z : ℂ) (Hz : z ≠ 0) (Hz1 : z - 1 ≠ 0) :
    dprefac z * (prefac z)⁻¹ = z⁻¹ + (z - 1)⁻¹ := by
  unfold dprefac prefac
  push_cast
  field_simp

/-- The hypotheses of `prefac_logderiv` are needed: at `z = 0` the left side is `0`, the right
side `0⁻¹ + (0 − 1)⁻¹ = −1`. -/
theorem prefac_logderiv_zero : dprefac 0 * (prefac 0)⁻¹ ≠ (0 : ℂ)⁻¹ + (0 - 1)⁻¹ := by
  simp [prefac]

/-! ## `archexp z = π^{−z/2}` -/

/-- ORACLE (definition): spectral-theory/ExplicitFormulaXiZetaBridge.v : darchexp.
`−½ log π · π^{−z/2}`. -/
noncomputable def darchexp (z : ℂ) : ℂ := ((-2⁻¹ * Real.log Real.pi : ℝ) : ℂ) * archexp z

/-- ORACLE: spectral-theory/ExplicitFormulaXiZetaBridge.v : archexp_deriv.
`archexp' = darchexp`. -/
theorem archexp_deriv (z : ℂ) : HasDerivAt archexp (darchexp z) z := by
  have hA : archexp = fun w => ((Real.pi : ℝ) : ℂ) ^ (-w / 2) := funext archexp_eq
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hg : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) z := by
    simpa using ((hasDerivAt_id z).neg).div_const 2
  have h := hg.const_cpow (c := ((Real.pi : ℝ) : ℂ)) (Or.inl hpi)
  rw [hA]
  convert h using 1
  rw [darchexp, archexp_eq, ← ofReal_log Real.pi_pos.le]
  push_cast; ring

/-- `π^{−z/2} ≠ 0`. -/
theorem archexp_ne_zero (z : ℂ) : archexp z ≠ 0 := by
  rw [archexp_eq, cpow_def_of_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)]
  exact exp_ne_zero _

/-- ORACLE: spectral-theory/ExplicitFormulaXiZetaBridge.v : archexp_logderiv.
`darchexp z / archexp z = −½ log π`. -/
theorem archexp_logderiv (z : ℂ) :
    darchexp z * (archexp z)⁻¹ = ((-2⁻¹ * Real.log Real.pi : ℝ) : ℂ) := by
  have hne := archexp_ne_zero z
  unfold darchexp
  field_simp

/-! ## Beyond Rocq: the master identity in `logDeriv` form -/

/-- `logDeriv prefac z = 1/z + 1/(z − 1)` for `z ≠ 0, 1`. -/
theorem logDeriv_prefac (z : ℂ) (Hz : z ≠ 0) (Hz1 : z - 1 ≠ 0) :
    logDeriv prefac z = z⁻¹ + (z - 1)⁻¹ := by
  rw [logDeriv_apply, (prefac_deriv z).deriv, div_eq_mul_inv, prefac_logderiv z Hz Hz1]

/-- `logDeriv (π^{−z/2}) = −½ log π`. -/
theorem logDeriv_archexp (z : ℂ) :
    logDeriv archexp z = ((-2⁻¹ * Real.log Real.pi : ℝ) : ℂ) := by
  rw [logDeriv_apply, (archexp_deriv z).deriv, div_eq_mul_inv, archexp_logderiv z]

/-- The factorised `ξ`: `½ z(z − 1) · π^{−z/2} · Γ(z/2) · ζ(z)`. -/
noncomputable def Ffac (w : ℂ) : ℂ :=
  prefac w * archexp w * Complex.Gamma (w / 2) * TDLean.Zeta.zetaCont w

/-- `XiC = Ffac` near every `z` with `Re z > 0`, `z ≠ 1`. -/
theorem XiC_eventuallyEq_Ffac (z : ℂ) (H0 : 0 < z.re) (H1 : z ≠ 1) :
    XiC =ᶠ[𝓝 z] Ffac := by
  have hU : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ne
  filter_upwards [hU.mem_nhds ⟨H0, H1⟩] with w hw
  rw [CZetaXiComplex.XiC_eq_RHSz w hw.1 hw.2, CZetaXiComplex.RHSz_eq w hw.1 hw.2, Ffac,
    prefac_eq, archexp_eq]
  ring

/-- **The `ζ'/ζ ↔ ξ'/ξ` bridge**: for `Re z > 0`, `z ≠ 1`, `ζ(z) ≠ 0`,
`ζ'/ζ(z) = ξ'/ξ(z) − 1/z − 1/(z − 1) + ½ log π − ½ (Γ'/Γ)(z/2)`
(`ζ = TDLean.Zeta.zetaCont`, `ξ = XiC = TDLean.FE.xi`, mathlib's `Complex.Gamma`). -/
theorem logDeriv_zetaCont_eq (z : ℂ) (H0 : 0 < z.re) (H1 : z ≠ 1)
    (Hζ : TDLean.Zeta.zetaCont z ≠ 0) :
    logDeriv TDLean.Zeta.zetaCont z =
      logDeriv XiC z - z⁻¹ - (z - 1)⁻¹ + ((2⁻¹ * Real.log Real.pi : ℝ) : ℂ)
        - 2⁻¹ * logDeriv Complex.Gamma (z / 2) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at H0
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 H1
  have hre : 0 < (z / 2).re := by simp; linarith
  have hP : prefac z ≠ 0 := by rw [prefac_eq]; exact div_ne_zero (mul_ne_zero hz0 hz1) two_ne_zero
  have hA := archexp_ne_zero z
  have hG : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have dP : DifferentiableAt ℂ prefac z := (prefac_deriv z).differentiableAt
  have dA : DifferentiableAt ℂ archexp z := (archexp_deriv z).differentiableAt
  have dG0 : DifferentiableAt ℂ Complex.Gamma (z / 2) := by
    refine Complex.differentiableAt_Gamma _ fun m h => ?_
    have := congrArg Complex.re h; simp at this; linarith [(by positivity : (0 : ℝ) ≤ m)]
  have dh : DifferentiableAt ℂ (fun w : ℂ => w / 2) z := by fun_prop
  have dG : DifferentiableAt ℂ (fun w => Complex.Gamma (w / 2)) z := dG0.comp z dh
  have dZ : DifferentiableAt ℂ TDLean.Zeta.zetaCont z := TDLean.Zeta.differentiableAt_zetaCont H0 H1
  have hXi : logDeriv XiC z = logDeriv Ffac z := by
    have he := XiC_eventuallyEq_Ffac z H0 H1
    rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]
  have hGd : logDeriv (fun w => Complex.Gamma (w / 2)) z =
      logDeriv Complex.Gamma (z / 2) * 2⁻¹ := by
    have := logDeriv_comp (f := Complex.Gamma) (g := fun w : ℂ => w / 2) dG0 dh
    rw [show (Complex.Gamma ∘ fun w : ℂ => w / 2) = fun w => Complex.Gamma (w / 2) from rfl]
      at this
    rw [this]
    congr 1
    exact ((hasDerivAt_id z).div_const 2).deriv.trans (by simp)
  have hF : logDeriv Ffac z = logDeriv prefac z + logDeriv archexp z
      + logDeriv (fun w => Complex.Gamma (w / 2)) z + logDeriv TDLean.Zeta.zetaCont z := by
    have e1 := logDeriv_mul (f := prefac) (g := archexp) z hP hA dP dA
    have e2 := logDeriv_mul (f := fun w => prefac w * archexp w)
      (g := fun w => Complex.Gamma (w / 2)) z (mul_ne_zero hP hA) hG (dP.mul dA) dG
    have e3 := logDeriv_mul (f := fun w => prefac w * archexp w * Complex.Gamma (w / 2))
      (g := TDLean.Zeta.zetaCont) z (mul_ne_zero (mul_ne_zero hP hA) hG) Hζ
      ((dP.mul dA).mul dG) dZ
    have hFf : Ffac = fun w => prefac w * archexp w * Complex.Gamma (w / 2) *
        TDLean.Zeta.zetaCont w := rfl
    rw [hFf, e3, e2, e1]
  rw [hXi, hF, logDeriv_prefac z hz0 hz1, logDeriv_archexp z, hGd]
  push_cast
  ring

end TDLean.Spectral.ExplicitFormulaXiZetaBridge
