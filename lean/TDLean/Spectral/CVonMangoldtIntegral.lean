/-
  TDLean.Spectral.CVonMangoldtIntegral

  ORACLE: spectral-theory/CVonMangoldtIntegral.v

  WHAT IS PROVED. All six Rocq results, for `Re s > 1`. Helpers `Cpsum_ext`, `psi_nonneg`
  (`ψ(N) ≥ 0`); the Abel correction is `Σ_{k ≤ M} ψ(k)·((k+1)^{−s} − k^{−s})`
  (`correction_cells`, every `s`); the boundary weight `ψ(M+1)(M+1)^{−s} → 0`
  (`psi_weight_cv0`, from `ψ(N) ≤ Kup·N`); hence the Abel correction tends to `−Φ(s)`
  (`phi_correction_cv`) and its negative to `Φ(s) = Σ_n Λ(n) n^{−s}` (`phi_integral_rep`).

  TRANSCRIPTION. `CUn_cv u l` is `Tendsto u atTop (𝓝 l)` (`CSeries.CUn_cv_iff`), `Lam` is
  `Λ = ArithmeticFunction.vonMangoldt` (as in `CVonMangoldtAbel`), `psi` is
  `Chebyshev.psi`, `gC s x = Cpw x (−s)`, `Cpsum f M = ∑ k ∈ range (M + 1), f k`. Rocq's
  `Phi s H` carries the proof `H : 1 < Re s`; Lean's `CVonMangoldtSeries.Phi s` does not.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq). Rocq's "integral representation" is a
  limit of sums of cell increments. Here it is identified with genuine integrals:
  * along the integers, `s ∫_1^{M+1} ψ(x) x^{−s−1} dx → Φ(s)` (`tendsto_integral_Phi`), with
    `ψ = TDLean.PNT.psi` and the interval integral, from `CVonMangoldtAbel.phi_abel_integral`;
  * as an improper Lebesgue integral, `Φ(s) = s ∫_{(1,∞)} x^{−s−1} ψ(x) dx = −ζ'(s)/ζ(s)`
    (`Phi_eq_mellin`, `neg_logDeriv_eq_mellin`; through `TDLean.PNT.LS_LamC_eq_mellin`
    and `CVonMangoldtSeries.Phi_eq_neg_logDeriv`).

  FINDINGS. All true as stated, none vacuous. `correction_cells` needs no hypothesis on `s`.
  The Rocq file's "s·∫₁^∞ ψ(⌊x⌋) x^{−s−1} dx" is only in the trailer comment; the improper
  integral is supplied here. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CVonMangoldtAbel
import TDLean.PNT.Mellin

namespace TDLean.Spectral.CVonMangoldtIntegral

open Complex Finset Filter Topology MeasureTheory
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.CZetaTerm (gC)
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.CVonMangoldtSeries (pterm Phi Phi_spec)
open TDLean.Spectral.CAbelSummation (Cabel_correction)
open ArithmeticFunction

/-- ORACLE: spectral-theory/CVonMangoldtIntegral.v : Cpsum_ext. -/
theorem Cpsum_ext (f g : ℕ → ℂ) (N : ℕ) (h : ∀ k, f k = g k) :
    CSeries.Cpsum f N = CSeries.Cpsum g N := by
  rw [funext h]

/-- ORACLE: spectral-theory/CVonMangoldtIntegral.v : psi_nonneg. -/
theorem psi_nonneg (N : ℕ) : 0 ≤ psi N :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

/-- ORACLE: spectral-theory/CVonMangoldtIntegral.v : correction_cells.
The Abel correction is `Σ_{k ≤ M} ψ(k)·(gC s (k+1) − gC s k)` (every `s`). -/
theorem correction_cells (s : ℂ) (M : ℕ) :
    Cabel_correction (fun k => ((Λ k : ℝ) : ℂ)) (fun k => gC s (k : ℝ)) M
      = CSeries.Cpsum (fun k => ((psi k : ℝ) : ℂ)
          * (gC s ((k + 1 : ℕ) : ℝ) - gC s (k : ℝ))) M := by
  rw [Cabel_correction, CSeries.Cpsum_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [← CSeries.Cpsum_eq, CVonMangoldtAbel.Cpsum_Lam_psi]

/-- `‖gC s x‖ = x^{−Re s}` for `x > 0`. -/
theorem norm_gC (s : ℂ) {x : ℝ} (hx : 0 < x) : ‖gC s x‖ = x ^ (-s.re) := by
  rw [gC, Cpw_eq_cpow hx, norm_cpow_eq_rpow_re_of_pos hx, neg_re]

/-- ORACLE: spectral-theory/CVonMangoldtIntegral.v : psi_weight_cv0.
`ψ(M+1)·(M+1)^{−s} → 0`. -/
theorem psi_weight_cv0 (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M : ℕ => ((psi (M + 1) : ℝ) : ℂ) * gC s ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hK : Tendsto (fun M : ℕ => ChebyshevBound.Kup * (((M : ℝ) + 1) ^ (-(s.re - 1))))
      atTop (𝓝 (ChebyshevBound.Kup * 0)) := by
    refine tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by linarith)).comp ?_)
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  rw [mul_zero] at hK
  refine squeeze_zero_norm (fun M => ?_) hK
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (psi_nonneg _), norm_gC s hM]
  have hup := ChebyshevBound.psi_upper (M + 1)
  have hpow : ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s.re)
      = ((M : ℝ) + 1) ^ (-(s.re - 1)) := by
    rw [show -(s.re - 1) = 1 + -s.re by ring, Real.rpow_add (by positivity), Real.rpow_one]
    push_cast; ring
  calc psi (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (-s.re)
      ≤ (((M + 1 : ℕ) : ℝ) * ChebyshevBound.Kup) * ((M + 1 : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hup (by positivity)
    _ = _ := by rw [← hpow]; ring

/-- ORACLE: spectral-theory/CVonMangoldtIntegral.v : phi_correction_cv.
The Abel correction tends to `−Φ(s)`. -/
theorem phi_correction_cv (s : ℂ) (H : 1 < s.re) :
    Tendsto (Cabel_correction (fun k => ((Λ k : ℝ) : ℂ)) (fun k => gC s (k : ℝ))) atTop
      (𝓝 (-Phi s)) := by
  have hP := (CSeries.CUn_cv_iff _ _).1 (Phi_spec s H)
  have h := (psi_weight_cv0 s H).sub hP
  rw [zero_sub] at h
  refine h.congr fun M => ?_
  rw [CVonMangoldtAbel.phi_abel s M]
  ring

/-- ORACLE: spectral-theory/CVonMangoldtIntegral.v : phi_integral_rep.
`−(Abel correction) → Φ(s)`: `Φ(s) = lim_M s·Σ_{k ≤ M} ψ(k) ∫_k^{k+1} x^{−s−1}`. -/
theorem phi_integral_rep (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => -Cabel_correction (fun k => ((Λ k : ℝ) : ℂ)) (fun k => gC s (k : ℝ)) M)
      atTop (𝓝 (Phi s)) := by
  simpa using (phi_correction_cv s H).neg

/-- `phi_integral_rep` with Rocq's `CUn_cv`. -/
theorem phi_integral_rep_coq (s : ℂ) (H : 1 < s.re) :
    CSeries.CUn_cv
      (fun M => -Cabel_correction (fun k => ((Λ k : ℝ) : ℂ)) (fun k => gC s (k : ℝ)) M)
      (Phi s) :=
  (CSeries.CUn_cv_iff _ _).2 (phi_integral_rep s H)

/-! ## Beyond Rocq: the integrals -/

/-- **Along the integers, `s ∫_1^{M+1} ψ(x) x^{−s−1} dx → Φ(s)`** (interval integrals). -/
theorem tendsto_integral_Phi (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M : ℕ => s * ∫ x in (1 : ℝ)..((M : ℝ) + 1),
      (TDLean.PNT.psi x : ℂ) * (x : ℂ) ^ (-s - 1)) atTop (𝓝 (Phi s)) := by
  have hP := (CSeries.Cseries_cv_iff _ _).1 (Phi_spec s H)
  have hP' : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), pterm s n) atTop (𝓝 (Phi s)) :=
    hP.comp (tendsto_add_atTop_nat 1)
  have h := hP'.sub (psi_weight_cv0 s H)
  rw [sub_zero] at h
  refine h.congr fun M => ?_
  rw [CVonMangoldtAbel.phi_abel_integral s M]
  have hpsi : TDLean.PNT.psi ((M : ℝ) + 1) = psi (M + 1) := by
    rw [psi_eq_PNT_psi]; push_cast; rfl
  have hc : gC s ((M + 1 : ℕ) : ℝ) = (((M : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
    rw [gC, Cpw_eq_cpow (by positivity)]; push_cast; rfl
  rw [hpsi, hc]
  ring

/-- **`Φ(s) = s ∫_{(1,∞)} x^{−s−1} ψ(x) dx`** (improper Lebesgue integral), `Re s > 1`. -/
theorem Phi_eq_mellin (s : ℂ) (H : 1 < s.re) :
    Phi s = s * ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-s - 1)) * ((TDLean.PNT.psi t : ℝ) : ℂ) := by
  rw [CVonMangoldtSeries.Phi_eq_LS s H, TDLean.PNT.LS_LamC_eq_mellin H]

/-- **`−ζ'(s)/ζ(s) = s ∫_{(1,∞)} x^{−s−1} ψ(x) dx`**, `Re s > 1`. -/
theorem neg_logDeriv_eq_mellin (s : ℂ) (H : 1 < s.re) :
    -deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s
      = s * ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-s - 1)) * ((TDLean.PNT.psi t : ℝ) : ℂ) := by
  rw [← CVonMangoldtSeries.Phi_eq_neg_logDeriv s H, Phi_eq_mellin s H]

end TDLean.Spectral.CVonMangoldtIntegral
