/-
  TDLean.Spectral.GammaArg

  ORACLE: spectral-theory/GammaArg.v

  WHAT THE ROCQ FILE PROVES. With `Pang z = arctan (Im z/Re z) + γ Im z + Wangl z`
  (`GammaDir`, the angle of the reciprocal Weierstrass product `Pc z = z e^{γz} Wc z`) and
  `theta t = −(t/2) log π − Pang (¼ + it/2)`:
  * `GammaC_PcW`: `GammaC z · Pc z = 1` on `Re z > 0` (product form of `Pc`);
  * `dir_GammaC`: `GammaC z` points in direction `−Pang z` (`Re z > 0`, `Im z ≥ 0`);
  * `Uvec_eq`: `Uvec t = Cexp (theta t) = e^{i theta t}` for `t ≥ 0` (`XirSignZ.Uvec`, the unit
    vector of `π^{−s/2} Γ(s/2)` at `s = ½ + it`);
  * `Zfun_polar`: `Z(t) = cos θ · Re ζ(½ + it) − sin θ · Im ζ(½ + it)` (`t ≥ 0`);
  * `xir_polar`: `Ξ(t) = −cpos t · (cos θ Re ζ − sin θ Im ζ)` (`t ≥ 0`).
  All 5 results and the definition `theta` are ported with their names.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `GammaC_PcW` is `GammaCWeierstrass.GammaC_mul_Pc`; `dir_GammaC'`: in mathlib's terms,
    `(−Pang z : Real.Angle) = arg Γ(z)` (`GammaDir.Pang_eq_neg_arg_Gamma`).
  * **`theta_angle`**: `(theta t : Real.Angle) = arg (π^{−s/2} Γ(s/2))` at `s = ½ + it`, and
    **`theta_eq_arg_Gamma`**: `theta t ≡ −(t/2) log π + arg Γ(¼ + it/2) (mod 2π)` — the
    Riemann–Siegel `θ` modulo `2π` (mathlib's `Complex.Gamma`, `Complex.arg`). No continuous
    branch is chosen, and nothing about `θ`'s asymptotics is proved.
  * `Zfun_polar_zetaCont`: `Zfun_polar` with the repository's `ζ = TDLean.Zeta.zetaCont`.

  FINDINGS. All true, none vacuous. The restriction `t ≥ 0` is real for the formula as written:
  `Pang` (via `GammaDir.Wangl`) is only the arctan series for `Im z ≥ 0` and `0` otherwise, so
  `theta` is the stated angle only for `t ≥ 0`. Nothing about zeros of ζ is proved here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XirSignZ
import TDLean.Spectral.GammaDir
import TDLean.Spectral.GammaExpLog
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CWalk

namespace TDLean.Spectral.GammaArg

open Complex
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.CPolarDir (PosDir PosDir_inv PosDir_mul PosDir_unit dir_Cexpf PosDir_iff_arg)
open TDLean.Spectral.GammaDir (Pang dir_Pc' Pang_eq_neg_arg_Gamma)
open TDLean.Spectral.CZetaXiComplex (archexp archexp_eq halfz)
open TDLean.Spectral.XirSignZ (Afac Amod Uvec Zfun cpos halfz_crit xir_sign_Z)
open TDLean.Spectral.CoherenceSingularity (crit crit_eq xir)
open TDLean.Spectral.ZetaFn (zF)
open TDLean.Spectral.EulerFormula (Cexp Cexp_eq)

/-! ## `Γ · Pc = 1` and the direction of `Γ` -/

/-- ORACLE: spectral-theory/GammaArg.v : GammaC_PcW.
`GammaC z · Pc z = 1` on `Re z > 0` (`Pc z = z e^{γz} Wc z`). -/
theorem GammaC_PcW (z : ℂ) (Hz : 0 < z.re) : GammaC z * GammaCWeierstrass.Pc z = 1 :=
  GammaCWeierstrass.GammaC_mul_Pc z Hz

/-- ORACLE: spectral-theory/GammaArg.v : dir_GammaC.
`GammaC z` points in direction `−Pang z` for `Re z > 0`, `Im z ≥ 0`. -/
theorem dir_GammaC (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) : PosDir (-Pang z) (GammaC z) := by
  have hne : GammaCWeierstrass.Pc z ≠ 0 := by
    intro h; have := GammaC_PcW z Hx; rw [h, mul_zero] at this; exact zero_ne_one this
  have hG : GammaC z = (GammaCWeierstrass.Pc z)⁻¹ :=
    eq_inv_of_mul_eq_one_left (GammaC_PcW z Hx)
  rw [hG]
  exact PosDir_inv (dir_Pc' z Hx Hy)

/-- `dir_GammaC` in mathlib's terms: `−Pang z ≡ arg Γ(z) (mod 2π)`. -/
theorem dir_GammaC' (z : ℂ) (Hx : 0 < z.re) (Hy : 0 ≤ z.im) :
    ((-Pang z : ℝ) : Real.Angle) = (Complex.arg (Complex.Gamma z) : Real.Angle) := by
  have h := ((PosDir_iff_arg _ _).1 (dir_GammaC z Hx Hy)).2
  rwa [GammaC_eq_Gamma z Hx] at h

/-! ## The critical line -/

/-- ORACLE (definition): spectral-theory/GammaArg.v : theta.
`θ(t) = −(t/2) log π − Pang (¼ + it/2)`. -/
noncomputable def theta (t : ℝ) : ℝ := -(t / 2) * Real.log Real.pi + -Pang ⟨4⁻¹, t / 2⟩

/-- The archimedean factor `π^{−s/2} Γ(s/2)` at `s = ½ + it` points in direction `θ(t)`. -/
theorem dir_Afac (t : ℝ) (Ht : 0 ≤ t) : PosDir (theta t) (Afac t) := by
  unfold Afac theta
  apply PosDir_mul
  · have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [archexp_eq, cpow_def_of_ne_zero hpi, ← ofReal_log Real.pi_pos.le]
    have h := dir_Cexpf ((Real.log Real.pi : ℂ) * (-crit t / 2))
    convert h using 1
    simp [crit, Complex.mul_im]
    ring
  · rw [halfz_crit]
    exact dir_GammaC _ (by norm_num) (by simpa using div_nonneg Ht zero_le_two)

/-- ORACLE: spectral-theory/GammaArg.v : Uvec_eq.
`Uvec t = Cexp (θ t)` (`= e^{iθ(t)}`) for `t ≥ 0`. -/
theorem Uvec_eq (t : ℝ) (Ht : 0 ≤ t) : Uvec t = Cexp (theta t) := by
  rw [Cexp_eq, Uvec, Amod]
  exact PosDir_unit (dir_Afac t Ht)

/-- ORACLE: spectral-theory/GammaArg.v : Zfun_polar.
`Z(t) = cos θ(t) · Re ζ(½ + it) − sin θ(t) · Im ζ(½ + it)` for `t ≥ 0`. -/
theorem Zfun_polar (t : ℝ) (Ht : 0 ≤ t) :
    Zfun t = Real.cos (theta t) * (zF (crit t)).re - Real.sin (theta t) * (zF (crit t)).im := by
  rw [Zfun, Uvec_eq t Ht]
  simp [Cexp, Complex.mul_re]

/-- ORACLE: spectral-theory/GammaArg.v : xir_polar.
`Ξ(t) = −cpos t · (cos θ Re ζ(½ + it) − sin θ Im ζ(½ + it))` for `t ≥ 0`. -/
theorem xir_polar (t : ℝ) (Ht : 0 ≤ t) :
    xir t = -cpos t *
      (Real.cos (theta t) * (zF (crit t)).re - Real.sin (theta t) * (zF (crit t)).im) := by
  rw [xir_sign_Z, Zfun_polar t Ht]

/-! ## Beyond Rocq: `θ` is the argument of `π^{−s/2} Γ(s/2)` -/

/-- `θ(t) ≡ arg (π^{−s/2} Γ(s/2)) (mod 2π)` at `s = ½ + it`, `t ≥ 0`. -/
theorem theta_angle (t : ℝ) (Ht : 0 ≤ t) :
    (theta t : Real.Angle) = (Complex.arg (Afac t) : Real.Angle) :=
  ((PosDir_iff_arg _ _).1 (dir_Afac t Ht)).2

/-- **`θ(t) ≡ −(t/2) log π + arg Γ(¼ + it/2) (mod 2π)`** for `t ≥ 0`: the Riemann–Siegel
theta modulo `2π` (mathlib's `Complex.Gamma`, `Complex.arg`). -/
theorem theta_eq_arg_Gamma (t : ℝ) (Ht : 0 ≤ t) :
    (theta t : Real.Angle) = ((-(t / 2) * Real.log Real.pi : ℝ) : Real.Angle) +
      (Complex.arg (Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) : Real.Angle) := by
  have hz : (⟨4⁻¹, t / 2⟩ : ℂ) = 1 / 4 + ((t / 2 : ℝ) : ℂ) * I := XirSignZ.quarter_eq t
  have h := dir_GammaC' ⟨4⁻¹, t / 2⟩ (by norm_num) (by simpa using div_nonneg Ht zero_le_two)
  rw [hz] at h
  rw [theta, Real.Angle.coe_add, ← h, hz]

/-- `Zfun_polar` with `ζ = TDLean.Zeta.zetaCont`: for `t ≥ 0`,
`Z(t) = cos θ · Re ζ(½ + it) − sin θ · Im ζ(½ + it)`. -/
theorem Zfun_polar_zetaCont (t : ℝ) (Ht : 0 ≤ t) :
    Zfun t = Real.cos (theta t) * (TDLean.Zeta.zetaCont (1 / 2 + t * I)).re
      - Real.sin (theta t) * (TDLean.Zeta.zetaCont (1 / 2 + t * I)).im := by
  rw [Zfun_polar t Ht, ZetaFn.zF_eq_zetaCont ⟨XirSignZ.crit_Re_pos t, XirSignZ.crit_ne1 t⟩,
    crit_eq]

end TDLean.Spectral.GammaArg
