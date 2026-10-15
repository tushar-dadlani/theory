/-
  TDLean.Spectral.XirSignZ

  ORACLE: spectral-theory/XirSignZ.v

  WHAT THE ROCQ FILE PROVES. On the critical line `z = crit t = ½ + it`, with the archimedean
  factor `Afac t = π^{−z/2} GammaC(z/2)`, its modulus `Amod t = |Afac t|`, the unit vector
  `Uvec t = Afac t / Amod t`, `Zfun t = Re (Uvec t · ζ(½ + it))` and
  `cpos t = ½ (t² + ¼) Amod t`:
  * `xir_sign_Z`: `Ξ(t) = −cpos t · Zfun t` (from `CZetaStripId.XiC_completed_strip` and
    `CZetaRegular6.BfnT_eq`; the prefactor `½ z(z − 1) = −½(t² + ¼)` is `crit_prefac`);
  * `cpos_pos` (`0 < cpos t`, via `Afac_ne0`, `Amod_pos`, `GammaCNe0.GammaC_ne0_final`), hence
    `xir_pos_iff_Z_neg : 0 < Ξ(t) ↔ Zfun t < 0` and `xir_neg_iff_Z_pos`;
  * `Amod_closed_form`: `Amod t = π^{−1/4} |GammaC(¼ + it/2)|`; `Afac_polar`: `A = |A| U`;
  * elementary helpers `Cmod_posz`, `RtoC_ne0`, `Re_RtoC_mul`, `Cmul_ne0`, `Re_crit`,
    `crit_Re_pos`, `crit_ne1`, `halfz_crit`.
  All 17 Rocq results and the 5 definitions are ported with their names.

  WHAT `Zfun` IS. `Uvec t = π^{−it/2} Γ(¼ + it/2)/|Γ(¼ + it/2)|` (`Uvec_eq_cpow`), which is
  `e^{iθ(t)}` for the Riemann–Siegel `θ`; so `Zfun` is Hardy's `Z` (the Rocq name is accurate).
  Neither file defines `θ` (no branch of `arg` is chosen); no statement about `θ` is made here.
  Beyond Rocq: the product `Uvec t · ζ(½ + it)` is real (`Uvec_mul_zF_eq`), so the `Re` in
  `Zfun` loses nothing; `|Zfun t| = |ζ(½ + it)|` (`abs_Zfun`) and `Zfun t = 0 ↔ ζ(½ + it) = 0`
  (`Zfun_eq_zero_iff`), with `ζ = TDLean.Zeta.zetaCont`; `XiC_crit_factor` is the complex form.

  SIGNS OF HARDY'S `Z` (beyond Rocq; the Rocq file evaluates nothing). From the kernel-checked
  signs of `Ξ` (`decide +kernel`, no `native_decide`): `Zfun 0 < 0`, `Zfun 10 < 0`,
  `Zfun 14 < 0`, `0 < Zfun 15`, `0 < Zfun 16`, `Zfun 22 < 0`, `0 < Zfun 26`.

  FINDINGS. All true, none vacuous; the comment's cancellation claims (bits lost by the
  quadrature) are commentary, not theorems. Naming caution: the repository's
  `TDLean.FE.Zline` ("`Z`, the critical line as a real function") is `Ξ = xir`
  (`XirIntegralReduction.xir_eq_Zline`), not Hardy's `Z`; the two have OPPOSITE signs
  (`Zline_eq_neg_cpos_mul_Zfun`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaStripId
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.FirstZeroChk10
import TDLean.Spectral.FirstZeroChk16
import TDLean.Spectral.ThirdZeroChk26

namespace TDLean.Spectral.XirSignZ

open Complex
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CZetaXiComplex (halfz mhalfz archexp)
open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.CoherenceSingularity (crit crit_eq xir)

/-! ## Elementary facts -/

/-- ORACLE: spectral-theory/XirSignZ.v : Cmod_posz. `c ≠ 0 → 0 < |c|`. -/
theorem Cmod_posz (c : ℂ) (Hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 Hc

/-- ORACLE: spectral-theory/XirSignZ.v : RtoC_ne0. -/
theorem RtoC_ne0 (r : ℝ) (Hr : r ≠ 0) : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 Hr

/-- ORACLE: spectral-theory/XirSignZ.v : Re_RtoC_mul. `Re (r w) = r Re w`. -/
theorem Re_RtoC_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := re_ofReal_mul r w

/-- ORACLE: spectral-theory/XirSignZ.v : Cmul_ne0. -/
theorem Cmul_ne0 (a b : ℂ) (Ha : a ≠ 0) (Hb : b ≠ 0) : a * b ≠ 0 := mul_ne_zero Ha Hb

/-! ## The critical line -/

/-- ORACLE: spectral-theory/XirSignZ.v : Re_crit. -/
theorem Re_crit (t : ℝ) : (crit t).re = 2⁻¹ := rfl

/-- ORACLE: spectral-theory/XirSignZ.v : crit_Re_pos. -/
theorem crit_Re_pos (t : ℝ) : 0 < (crit t).re := by rw [Re_crit]; norm_num

/-- ORACLE: spectral-theory/XirSignZ.v : crit_ne1. `1 − crit t ≠ 0`. -/
theorem crit_ne1 (t : ℝ) : 1 - crit t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [crit] at this
  norm_num at this

/-- ORACLE: spectral-theory/XirSignZ.v : halfz_crit. `halfz (crit t) = ¼ + (t/2) i`. -/
theorem halfz_crit (t : ℝ) : halfz (crit t) = ⟨4⁻¹, t / 2⟩ := by
  apply Complex.ext <;> simp [halfz, crit] <;> ring

/-! ## The archimedean factor `π^{−s/2} Γ(s/2)` -/

/-- ORACLE (definition): spectral-theory/XirSignZ.v : Afac. `π^{−s/2} GammaC(s/2)` at
`s = crit t`. -/
noncomputable def Afac (t : ℝ) : ℂ := archexp (crit t) * GammaC (halfz (crit t))

/-- ORACLE (definition): spectral-theory/XirSignZ.v : Amod. `|Afac t|`. -/
noncomputable def Amod (t : ℝ) : ℝ := ‖Afac t‖

/-- ORACLE (definition): spectral-theory/XirSignZ.v : Uvec. `Afac t / |Afac t|`. -/
noncomputable def Uvec (t : ℝ) : ℂ := ((Amod t : ℂ))⁻¹ * Afac t

/-- ORACLE (definition): spectral-theory/XirSignZ.v : Zfun.
Hardy's `Z`: `Re (Uvec t · ζ(½ + it))`. -/
noncomputable def Zfun (t : ℝ) : ℝ := (Uvec t * zF (crit t)).re

/-- ORACLE (definition): spectral-theory/XirSignZ.v : cpos. `½ (t² + ¼) Amod t`. -/
noncomputable def cpos (t : ℝ) : ℝ := 2⁻¹ * (t ^ 2 + 4⁻¹) * Amod t

/-- ORACLE: spectral-theory/XirSignZ.v : Afac_ne0. -/
theorem Afac_ne0 (t : ℝ) : Afac t ≠ 0 := by
  unfold Afac
  apply Cmul_ne0
  · rw [archexp, CexpFull.Cpw, CexpFull.Cexpf_eq]; exact exp_ne_zero _
  · apply GammaCNe0.GammaC_ne0_final
    rw [halfz_crit]; norm_num

/-- ORACLE: spectral-theory/XirSignZ.v : Amod_pos. -/
theorem Amod_pos (t : ℝ) : 0 < Amod t := Cmod_posz _ (Afac_ne0 t)

/-- ORACLE: spectral-theory/XirSignZ.v : cpos_pos. -/
theorem cpos_pos (t : ℝ) : 0 < cpos t := by
  unfold cpos
  have := Amod_pos t
  positivity

/-- ORACLE: spectral-theory/XirSignZ.v : Afac_polar. `A = |A| · U`. -/
theorem Afac_polar (t : ℝ) : Afac t = (Amod t : ℂ) * Uvec t := by
  have Hne : (Amod t : ℂ) ≠ 0 := RtoC_ne0 _ (Amod_pos t).ne'
  rw [Uvec, ← mul_assoc, mul_inv_cancel₀ Hne, one_mul]

/-! ## The real negative prefactor `½ s (s − 1)` -/

/-- ORACLE: spectral-theory/XirSignZ.v : crit_prefac. `½ s (s − 1) = −½ (t² + ¼)` on the
critical line. -/
theorem crit_prefac (t : ℝ) :
    ((2⁻¹ : ℝ) : ℂ) * crit t * (crit t - 1) = ((-(2⁻¹ * (t ^ 2 + 4⁻¹)) : ℝ) : ℂ) := by
  rw [crit_eq]
  push_cast
  linear_combination (1 / 2 * (t : ℂ) ^ 2) * I_sq

/-! ## The sign reduction -/

/-- Beyond Rocq (the complex form of `xir_sign_Z`): `ξ(½ + it) = −cpos t · (U · ζ)`. -/
theorem XiC_crit_factor (t : ℝ) :
    XiC (crit t) = ((-cpos t : ℝ) : ℂ) * (Uvec t * zF (crit t)) := by
  rw [CZetaStripId.XiC_completed_strip _ (crit_Re_pos t), CZetaStripId.RHSc,
    CZetaRegular6.BfnT_eq _ (crit_Re_pos t) (crit_ne1 t)]
  have hA : archexp (crit t) * GammaC (halfz (crit t)) = (Amod t : ℂ) * Uvec t := Afac_polar t
  rw [hA]
  have hp := crit_prefac t
  calc ((2⁻¹ : ℝ) : ℂ) * crit t * ((Amod t : ℂ) * Uvec t) * ((crit t - 1) * zF (crit t))
        = (((2⁻¹ : ℝ) : ℂ) * crit t * (crit t - 1)) * (Amod t : ℂ)
            * (Uvec t * zF (crit t)) := by ring
    _ = _ := by rw [hp, cpos]; push_cast; ring

/-- ORACLE: spectral-theory/XirSignZ.v : xir_sign_Z. **`Ξ(t) = −cpos t · Z(t)`**. -/
theorem xir_sign_Z (t : ℝ) : xir t = -cpos t * Zfun t := by
  rw [xir, XiC_crit_factor, Re_RtoC_mul, Zfun]

/-- ORACLE: spectral-theory/XirSignZ.v : xir_pos_iff_Z_neg. `Ξ(t) > 0 ↔ Z(t) < 0`. -/
theorem xir_pos_iff_Z_neg (t : ℝ) : 0 < xir t ↔ Zfun t < 0 := by
  rw [xir_sign_Z]
  have Hc := cpos_pos t
  constructor
  · intro H; by_contra h; push_neg at h; nlinarith
  · intro H; nlinarith

/-- ORACLE: spectral-theory/XirSignZ.v : xir_neg_iff_Z_pos. `Ξ(t) < 0 ↔ Z(t) > 0`. -/
theorem xir_neg_iff_Z_pos (t : ℝ) : xir t < 0 ↔ 0 < Zfun t := by
  rw [xir_sign_Z]
  have Hc := cpos_pos t
  constructor
  · intro H; by_contra h; push_neg at h; nlinarith
  · intro H; nlinarith

/-! ## The closed form of the small factor -/

/-- ORACLE: spectral-theory/XirSignZ.v : Amod_closed_form.
`Amod t = π^{−1/4} |GammaC(¼ + it/2)|`. -/
theorem Amod_closed_form (t : ℝ) :
    Amod t = Real.pi ^ (-(4⁻¹ : ℝ)) * ‖GammaC ⟨4⁻¹, t / 2⟩‖ := by
  rw [Amod, Afac, norm_mul, halfz_crit, archexp,
    CexpFull.Cpw_eq_cpow Real.pi_pos, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 2
  simp [mhalfz, crit]
  norm_num

/-! ## Beyond Rocq: mathlib's `Γ`, the phase, and `|Z| = |ζ|` -/

/-- `⟨¼, t/2⟩ = ¼ + (t/2) i`. -/
theorem quarter_eq (t : ℝ) : (⟨4⁻¹, t / 2⟩ : ℂ) = 1 / 4 + ((t / 2 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp

/-- `Amod t = π^{−1/4} |Γ(¼ + it/2)|` with mathlib's `Complex.Gamma`. -/
theorem Amod_eq_Gamma (t : ℝ) :
    Amod t = Real.pi ^ (-(4⁻¹ : ℝ)) * ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)‖ := by
  rw [Amod_closed_form, GammaC_eq_Gamma _ (by norm_num), quarter_eq]

/-- The phase: `Uvec t = π^{−(t/2) i} Γ(¼ + it/2) / |Γ(¼ + it/2)|` (mathlib's `cpow`, `Γ`),
i.e. `e^{iθ(t)}` for the Riemann–Siegel `θ`. -/
theorem Uvec_eq_cpow (t : ℝ) :
    Uvec t = (Real.pi : ℂ) ^ (-((t / 2 : ℝ) : ℂ) * I)
      * Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)
      / (‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)‖ : ℂ) := by
  have hpi := Real.pi_pos
  have hm : mhalfz (crit t) = ((-(4⁻¹ : ℝ) : ℝ) : ℂ) + (-((t / 2 : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp [mhalfz, crit] <;> ring
  have hpow : (Real.pi : ℂ) ^ (((-(4⁻¹ : ℝ) : ℝ) : ℂ))
      = ((Real.pi ^ (-(4⁻¹ : ℝ)) : ℝ) : ℂ) := (ofReal_cpow hpi.le _).symm
  have hG : GammaC (halfz (crit t)) = Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) := by
    rw [halfz_crit, GammaC_eq_Gamma _ (by norm_num), quarter_eq]
  have hGne : Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hpne : (Real.pi ^ (-(4⁻¹ : ℝ)) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
  have hnG : (‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 hGne).ne'
  rw [Uvec, Amod_eq_Gamma, Afac, archexp, CexpFull.Cpw_eq_cpow hpi, hm,
    cpow_add _ _ (ofReal_ne_zero.2 hpi.ne'), hpow, hG]
  push_cast
  field_simp

/-- `‖Uvec t‖ = 1`. -/
theorem norm_Uvec (t : ℝ) : ‖Uvec t‖ = 1 := by
  rw [Uvec, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (Amod_pos t),
    ← Amod, inv_mul_cancel₀ (Amod_pos t).ne']

/-- `Uvec t · ζ(½ + it)` is real: it equals `Zfun t`. -/
theorem Uvec_mul_zF_eq (t : ℝ) : Uvec t * zF (crit t) = (Zfun t : ℂ) := by
  have h := XiC_crit_factor t
  rw [CoherenceSingularity.XiC_crit_eq, xir_sign_Z] at h
  have hc : ((-cpos t : ℝ) : ℂ) ≠ 0 := RtoC_ne0 _ (by linarith [cpos_pos t])
  apply mul_left_cancel₀ hc
  rw [← h]; push_cast; ring

/-- `Zfun t = Re (Uvec t · ζ(½ + it))` with the repository's `ζ = TDLean.Zeta.zetaCont`. -/
theorem Zfun_eq_zetaCont (t : ℝ) :
    (Zfun t : ℂ) = Uvec t * TDLean.Zeta.zetaCont (1 / 2 + t * I) := by
  rw [← Uvec_mul_zF_eq, ZetaFn.zF_eq_zetaCont ⟨crit_Re_pos t, crit_ne1 t⟩, crit_eq]

/-- **`|Z(t)| = |ζ(½ + it)|`**. -/
theorem abs_Zfun (t : ℝ) : |Zfun t| = ‖TDLean.Zeta.zetaCont (1 / 2 + t * I)‖ := by
  have h := congrArg norm (Zfun_eq_zetaCont t)
  rwa [norm_real, Real.norm_eq_abs, norm_mul, norm_Uvec, one_mul] at h

/-- `Z(t) = 0 ↔ ζ(½ + it) = 0`. -/
theorem Zfun_eq_zero_iff (t : ℝ) :
    Zfun t = 0 ↔ TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 := by
  rw [← abs_eq_zero, abs_Zfun, norm_eq_zero]

/-- The repository's `TDLean.FE.Zline` (which is `Ξ`, not Hardy's `Z`) is `−cpos t · Z(t)`. -/
theorem Zline_eq_neg_cpos_mul_Zfun (t : ℝ) : TDLean.FE.Zline t = -cpos t * Zfun t := by
  rw [← XirIntegralReduction.xir_eq_Zline, xir_sign_Z]

/-! ## Kernel-checked signs of Hardy's `Z` -/

/-- `Z(0) < 0` (from `Ξ(0) > 0`). -/
theorem Zfun_zero_neg : Zfun 0 < 0 :=
  (xir_pos_iff_Z_neg 0).1 CoherenceSingularity.xir_zero_pos

/-- `Z(10) < 0` (from the kernel-checked `Ξ(10) > 0`). -/
theorem Zfun_10_neg : Zfun 10 < 0 := (xir_pos_iff_Z_neg 10).1 FirstZeroChk10.xir_10_pos

/-- `Z(14) < 0` (from the kernel-checked `Ξ(14) > 0`). -/
theorem Zfun_14_neg : Zfun 14 < 0 := (xir_pos_iff_Z_neg 14).1 XirSignChange.xir_14_pos

/-- `Z(15) > 0` (from the kernel-checked `Ξ(15) < 0`). -/
theorem Zfun_15_pos : 0 < Zfun 15 := (xir_neg_iff_Z_pos 15).1 XirSignChange.xir_15_neg

/-- `Z(16) > 0` (from the kernel-checked `Ξ(16) < 0`). -/
theorem Zfun_16_pos : 0 < Zfun 16 := (xir_neg_iff_Z_pos 16).1 FirstZeroChk16.xir_16_neg

/-- `Z(22) < 0` (from the kernel-checked `Ξ(22) > 0`). -/
theorem Zfun_22_neg : Zfun 22 < 0 := (xir_pos_iff_Z_neg 22).1 SecondZeroChk22.xir_22_pos

/-- `Z(26) > 0` (from the kernel-checked `Ξ(26) < 0`). -/
theorem Zfun_26_pos : 0 < Zfun 26 := (xir_neg_iff_Z_pos 26).1 ThirdZeroChk26.xir_26_neg

end TDLean.Spectral.XirSignZ
