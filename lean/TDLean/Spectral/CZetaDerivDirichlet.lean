/-
  TDLean.Spectral.CZetaDerivDirichlet

  ORACLE: spectral-theory/CZetaDerivDirichlet.v

  WHAT IS PROVED. All nine Rocq results and the definition `dcterm`. With
  `dcterm s n = dsk s (n+1) = −log(n+1)·(n+1)^{−s}`: `‖dcterm s n‖ = blam s n`
  (`Cmod_dcterm`), so `Σ dcterm s n` converges for `Re s > 1` (`dcterm_cv`); the per-term
  split `dcterm = dgtermC + (dsGC(n+2) − dsGC(n+1))` is definitional (`dcterm_split`) and
  telescopes (`dczeta_EM_identity`); `log x · x^{−a} → 0` for `a > 0` (`lnrpow_cv0`), hence
  `dsGC s (N+2) → 0` for `Re s > 1` (`dsGC_decay`); `dsGC s 1 = (1−s)^{−2}` (`dsGC_at_1`);
  `CUn_cv_minus`; and the Dirichlet form
  `Σ dcterm s n = −dsGC s 1 + Σ dgtermC s n` for `Re s > 1` (`dcterm_series_eq`).

  TRANSCRIPTION. Rocq's `proj1_sig (dcterm_cv s H)` and `proj1_sig (dgtermC_cv s H0 H1)` are
  the limits of absolutely convergent series, i.e. `∑'` (`CSeries.Cseries_cv_iff_hasSum`).
  `INR (S n)` is `(n : ℝ) + 1`, `INR 1` is `1`, Rocq `ln` is `CoqReals.ln` (`= Real.log` on
  positive arguments, which is all that occurs), `Cminus C1 s <> C0` is `1 − s ≠ 0`.

  BEYOND ROCQ (identifications). `dcterm s n = −log(n+1)/(n+1)^s` in mathlib's `cpow`
  (`dcterm_eq`). Rocq's header says the right side of `dcterm_series_eq` is "the genuine
  ζ-derivative"; the Rocq file does not prove that. Here, with
  `CZetaDeriv3.deriv_zetaCont` (`ζ' = −1/(s−1)² + Σ dgtermC`), the sum is the derivative of the
  repository's continuation `TDLean.Zeta.zetaCont` (`hasSum_dcterm_deriv_zetaCont`) and of
  the series `TDLean.Zeta.zetaSeries` (`hasSum_dcterm_deriv_zetaSeries`): for `Re s > 1`,
  `ζ'(s) = −Σ_{n ≥ 1} log n · n^{−s}`. This agrees with the independent termwise proof
  `TDLean.Zeta.hasSum_deriv_zetaSeries` (`dcterm_tsum_eq_LogDeriv`).

  FINDINGS. All true as stated, none vacuous. The hypotheses `0 < Re s` and `1 − s ≠ 0` of
  `dcterm_series_eq` follow from `1 < Re s` (Rocq needs them only to name `dgtermC_cv`'s
  limit); `dsGC_decay`'s `1 − s ≠ 0` likewise. Axioms: the standard three.
-/
import TDLean.Spectral.CZetaDeriv3
import TDLean.Spectral.CVonMangoldtSeries
import TDLean.Zeta.Identity
import TDLean.Zeta.LogDeriv

namespace TDLean.Spectral.CZetaDerivDirichlet

open Complex Finset Filter Topology Asymptotics TDLean.Spectral.CoqReals
  TDLean.Spectral.CexpFull TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.CVonMangoldtSeries

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dcterm.
The termwise `s`-derivative `dsk s (n+1) = −log(n+1)·(n+1)^{−s}`. -/
noncomputable def dcterm (s : ℂ) (n : ℕ) : ℂ := dsk s ((n : ℝ) + 1)

/-- `dcterm s n = −log(n+1)/(n+1)^s` in mathlib's `cpow`. -/
theorem dcterm_eq (s : ℂ) (n : ℕ) :
    dcterm s n = -(Real.log ((n : ℝ) + 1) : ℂ) * (1 / (((n + 1 : ℕ) : ℂ)) ^ s) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dcterm, dsk, ln_of_pos hx, Cpw_eq_cpow hx, cpow_neg, one_div]
  push_cast; ring

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : Cmod_dcterm. -/
theorem Cmod_dcterm (s : ℂ) (n : ℕ) : ‖dcterm s n‖ = blam s n := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  rw [dcterm, dsk, norm_mul, norm_mul, norm_neg, norm_one, one_mul, Cpw_mod, neg_re,
    ln_of_pos hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, blam]

theorem summable_dcterm (s : ℂ) (hs : 1 < s.re) : Summable (dcterm s) :=
  Summable.of_norm_bounded (summable_blam s hs) fun n => (Cmod_dcterm s n).le

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dcterm_cv. -/
theorem dcterm_cv (s : ℂ) (hs : 1 < s.re) : ∃ Z', CSeries.Cseries_cv (dcterm s) Z' :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_dcterm s hs).hasSum⟩

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dcterm_split. Definitional. -/
theorem dcterm_split (s : ℂ) (n : ℕ) :
    dcterm s n = dgtermC s n + (dsGC s ((n : ℝ) + 2) - dsGC s ((n : ℝ) + 1)) := by
  rw [dcterm, dgtermC]; ring

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dczeta_EM_identity. -/
theorem dczeta_EM_identity (s : ℂ) (N : ℕ) :
    CSeries.Cpsum (dcterm s) N
      = CSeries.Cpsum (dgtermC s) N + (dsGC s ((N : ℝ) + 2) - dsGC s 1) := by
  induction N with
  | zero =>
    rw [CSeries.Cpsum, CSeries.Cpsum, dcterm_split]; norm_num
  | succ N ih =>
    rw [CSeries.Cpsum, CSeries.Cpsum, ih, dcterm_split]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    ring

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : lnrpow_cv0.
`log(N+2)·(N+2)^{−a} → 0` for `a > 0` (Rocq `Rpower`; `ln = Real.log` here). -/
theorem lnrpow_cv0 (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2) * Rpower ((N : ℝ) + 2) (-a)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr fun N => ?_
  have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  simp only [Function.comp, Rpower_eq_rpow hx, Real.rpow_neg hx.le, div_eq_mul_inv]

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dsGC_decay. -/
theorem dsGC_decay (s : ℂ) (hs : 1 < s.re) (_hs1 : 1 - s ≠ 0) :
    CSeries.CUn_cv (fun N : ℕ => dsGC s ((N : ℝ) + 2)) 0 := by
  rw [CSeries.CUn_cv_iff]
  have hA : Tendsto (fun N : ℕ => ((Real.log ((N : ℝ) + 2) : ℝ) : ℂ) * Cpw ((N : ℝ) + 2) (1 - s))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (lnrpow_cv0 (s.re - 1) (by linarith)).congr fun N => ?_
    have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])), Cpw_mod]
    congr 2; simp
  have hB : Tendsto (fun N : ℕ => Cpw ((N : ℝ) + 2) (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine ((tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp h2).congr fun N => ?_
    have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    rw [Function.comp, Cpw_mod, Rpower_eq_rpow hx]
    congr 1; simp
  have := ((hA.neg).mul_const ((1 - s)⁻¹)).add (hB.mul_const ((1 - s)⁻¹ * (1 - s)⁻¹))
  simp only [neg_zero, zero_mul, add_zero] at this
  refine this.congr fun N => ?_
  have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [dsGC, ln_of_pos hx]; push_cast; ring

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dsGC_at_1. -/
theorem dsGC_at_1 (s : ℂ) : dsGC s 1 = (1 - s)⁻¹ * (1 - s)⁻¹ := by
  rw [dsGC, CPowMul.Cpw_one, ln_of_pos one_pos, Real.log_one]; simp

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : CUn_cv_minus. -/
theorem CUn_cv_minus (u v : ℕ → ℂ) (a b : ℂ) (hu : CSeries.CUn_cv u a)
    (hv : CSeries.CUn_cv v b) : CSeries.CUn_cv (fun n => u n - v n) (a - b) := by
  rw [CSeries.CUn_cv_iff] at *; exact hu.sub hv

/-- ORACLE: spectral-theory/CZetaDerivDirichlet.v : dcterm_series_eq.
The Dirichlet form: `Σ (−log n) n^{−s} = −dsGC s 1 + Σ dgtermC s n` for `Re s > 1`
(Rocq's `proj1_sig` limits are the `∑'` of absolutely convergent series). -/
theorem dcterm_series_eq (s : ℂ) (_H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    ∑' n, dcterm s n = -dsGC s 1 + ∑' n, dgtermC s n := by
  have hD := (CZetaDeriv3.summable_dgtermC s (by linarith) H1).hasSum
  have hP : Tendsto (fun N => CSeries.Cpsum (dcterm s) N) atTop
      (𝓝 (∑' n, dgtermC s n + (0 - dsGC s 1))) := by
    have h1 : Tendsto (fun N => CSeries.Cpsum (dgtermC s) N) atTop
        (𝓝 (∑' n, dgtermC s n)) := by
      rw [← CSeries.CUn_cv_iff]; exact CSeries.Cseries_cv_of_hasSum hD
    have h2 := (CSeries.CUn_cv_iff _ _).1 (CUn_cv_minus _ _ _ _ (dsGC_decay s H H1)
      ((CSeries.CUn_cv_iff _ _).2 (tendsto_const_nhds (x := dsGC s 1))))
    exact (h1.add h2).congr fun N => (dczeta_EM_identity s N).symm
  have hT : Tendsto (fun N => CSeries.Cpsum (dcterm s) N) atTop (𝓝 (∑' n, dcterm s n)) := by
    rw [← CSeries.CUn_cv_iff]; exact CSeries.Cseries_cv_of_hasSum (summable_dcterm s H).hasSum
  rw [tendsto_nhds_unique hT hP]; ring

/-! ## Beyond Rocq: the sum is `ζ'(s)` -/

theorem one_sub_ne_zero (s : ℂ) (H : 1 < s.re) : 1 - s ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this; linarith

/-- **`Σ dcterm s n = ζ'(s)`** for the repository's continuation `zetaCont`, `Re s > 1`. -/
theorem hasSum_dcterm_deriv_zetaCont (s : ℂ) (H : 1 < s.re) :
    HasSum (dcterm s) (deriv TDLean.Zeta.zetaCont s) := by
  have H1 := one_sub_ne_zero s H
  rw [CZetaDeriv3.deriv_zetaCont s (by linarith) H1, (summable_dcterm s H).hasSum_iff,
    dcterm_series_eq s (by linarith) H1 H, dsGC_at_1, ← mul_inv, show (1 - s) * (1 - s)
      = (s - 1) ^ 2 by ring]

/-- **`ζ'(s) = −Σ_{n ≥ 1} log n · n^{−s}`** for `TDLean.Zeta.zetaSeries`, `Re s > 1`. -/
theorem hasSum_dcterm_deriv_zetaSeries (s : ℂ) (H : 1 < s.re) :
    HasSum (dcterm s) (deriv TDLean.Zeta.zetaSeries s) := by
  rw [← TDLean.Zeta.deriv_zetaCont_eq H]; exact hasSum_dcterm_deriv_zetaCont s H

/-- Agreement with the repository's termwise proof `TDLean.Zeta.hasSum_deriv_zetaSeries`
(indexed from `0`, whose `n = 0` term vanishes). -/
theorem dcterm_tsum_eq_LogDeriv (s : ℂ) (H : 1 < s.re) :
    ∑' n, dcterm s n = ∑' n : ℕ, -(Real.log n : ℂ) * (1 / (n : ℂ) ^ s) := by
  rw [(hasSum_dcterm_deriv_zetaSeries s H).tsum_eq,
    (TDLean.Zeta.hasSum_deriv_zetaSeries H).tsum_eq]

end TDLean.Spectral.CZetaDerivDirichlet
