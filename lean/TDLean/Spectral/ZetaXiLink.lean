/-
  TDLean.Spectral.ZetaXiLink

  ORACLE: spectral-theory/ZetaXiLink.v

  WHAT THE ROCQ FILE PROVES. For real `s > 1`,
    `XiC s = ½ · s · (s − 1) · π^{−s/2} · Γ(s/2) · ζ(s)`        (`XiC_is_completed_zeta`)
  with `Γ = GammaReal.Gam`, `ζ = Ell2ZetaCont.zeta_cont`: `XiC_agree`, the algebra
  `s(s − 1)(−1/s + 1/(s − 1)) = 1`, and `ZetaCompleted.zeta_completed_eq_J`. The one Rocq
  result is ported with its name (`Rpower π` is `Real.rpow`; the proof arguments of `Gam`
  and `zeta_cont` are dropped, the hypotheses kept).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC_is_completed_zeta_Gamma`: the same with mathlib's `Real.Gamma` and `Re ζ(s)` for the
    repository's Dirichlet series `TDLean.Zeta.zetaSeries`; `XiC_is_completed_zeta_zetaCont`:
    with the repository's continuation `TDLean.Zeta.zetaCont`.
  * The identity off the real line is already `RiemannXiEntire.XiC_eq_completedZeta`
    (`XiC z = z(z − 1)/2 · Λ(z)`, `z ≠ 0, 1`) and `XiC = TDLean.FE.xi`; restated here as
    `XiC_eq_half_mul_completedZeta`.
  * `XiC_real_ge_half`: for real `s ∉ (0, 1)`, `XiC s` is real and `≥ ½` (the θ-tail `T` is
    nonnegative), so `XiC` has no real zero outside `(0, 1)` (`XiC_real_ne_zero`).

  FINDINGS. True; nothing vacuous. "XiC IS the completed zeta" means Riemann's `ξ`
  (`= s(s − 1)/2 · Λ(s)`), not `Λ` itself, and Rocq proves it only for real `s > 1`; the
  extension to `ℂ` is the identification `XiC = ξ` above. Nothing here locates a zero of ζ.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.MellinTail
import TDLean.Spectral.GammaReal
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.ZetaCompleted

namespace TDLean.Spectral.ZetaXiLink

open Real MeasureTheory Set
open TDLean.Spectral.RiemannXiEntire (XiC XiC_agree)
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)
open TDLean.Spectral.MellinTail (T wker wker_nonneg)
open TDLean.Spectral.RiemannThetaFE (J)

/-- ORACLE: spectral-theory/ZetaXiLink.v : XiC_is_completed_zeta.
For real `s > 1`: `XiC s = ½ · s · (s − 1) · π^{−s/2} Γ(s/2) ζ(s)`. -/
theorem XiC_is_completed_zeta (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2)
    (Hs : 1 < s) :
    XiC (s : ℂ) =
      ((2⁻¹ * s * ((s - 1) * (π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s)) : ℝ) : ℂ) := by
  have hne0 : s ≠ 0 := Hs0.ne'
  have hne1 : s - 1 ≠ 0 := sub_ne_zero.2 Hs1
  rw [XiC_agree, ZetaCompleted.zeta_completed_eq_J s Hs0 Hs1 Hs2 Hs, J]
  congr 1
  field_simp
  ring

/-- With mathlib's `Γ` and the repository's Dirichlet series: for real `s > 1`,
`XiC s = ½ s (s − 1) π^{−s/2} Γ(s/2) Re ζ(s)`. -/
theorem XiC_is_completed_zeta_Gamma (s : ℝ) (Hs : 1 < s) :
    XiC (s : ℂ) = ((2⁻¹ * s * ((s - 1) * (π ^ (-(s / 2)) * Real.Gamma (s / 2) *
      (TDLean.Zeta.zetaSeries s).re)) : ℝ) : ℂ) := by
  rw [XiC_is_completed_zeta s (by linarith) Hs.ne' (by linarith) Hs,
    Gam_eq_Gamma _ (by linarith), Ell2ZetaCont.zeta_cont_eq_zetaSeries Hs]

/-- With the repository's continuation `TDLean.Zeta.zetaCont`: for real `s > 1`,
`XiC s = ½ s (s − 1) π^{−s/2} Γ(s/2) ζ(s)` as complex numbers. -/
theorem XiC_is_completed_zeta_zetaCont (s : ℝ) (Hs : 1 < s) :
    XiC (s : ℂ) = 2⁻¹ * s * ((s - 1) * (((π ^ (-(s / 2)) * Real.Gamma (s / 2) : ℝ) : ℂ) *
      TDLean.Zeta.zetaCont (s : ℂ))) := by
  rw [XiC_is_completed_zeta s (by linarith) Hs.ne' (by linarith) Hs,
    Gam_eq_Gamma _ (by linarith), Ell2ZetaCont.zeta_cont_eq_zetaCont s Hs.ne']
  push_cast; ring

/-- Off the real line: `XiC z = z (z − 1)/2 · Λ(z)` for `z ≠ 0, 1`
(`Λ = TDLean.FE.completedZeta`; `RiemannXiEntire.XiC_eq_completedZeta`). -/
theorem XiC_eq_half_mul_completedZeta {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    XiC z = z * (z - 1) / 2 * TDLean.FE.completedZeta z :=
  RiemannXiEntire.XiC_eq_completedZeta h0 h1

/-- The θ-tail `T s = ∫₁^∞ wker s` is nonnegative. -/
theorem T_nonneg (s : ℝ) : 0 ≤ T s :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => wker_nonneg s u

/-- For real `s ∉ (0, 1)` (i.e. `s (s − 1) ≥ 0`), `XiC s` is real and `≥ ½`. -/
theorem XiC_real_ge_half (s : ℝ) (hs : 0 ≤ s * (s - 1)) :
    (XiC (s : ℂ)).im = 0 ∧ 2⁻¹ ≤ (XiC (s : ℂ)).re := by
  rw [XiC_agree, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨rfl, ?_⟩
  have h := mul_nonneg hs (add_nonneg (T_nonneg s) (T_nonneg (1 - s)))
  nlinarith

/-- `XiC` has no real zero outside `(0, 1)`. -/
theorem XiC_real_ne_zero (s : ℝ) (hs : 0 ≤ s * (s - 1)) : XiC (s : ℂ) ≠ 0 := by
  intro h
  have := (XiC_real_ge_half s hs).2
  rw [h, Complex.zero_re] at this
  norm_num at this

end TDLean.Spectral.ZetaXiLink
