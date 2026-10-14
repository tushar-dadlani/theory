/-
  TDLean.Spectral.CVonMangoldtSeries

  ORACLE: spectral-theory/CVonMangoldtSeries.v

  WHAT IS PROVED. All five Rocq results and the three definitions. With
  `pterm s n = Λ(n+1)·(n+1)^{-s}` (`cterm` from `CDirichlet`):
  `‖pterm s n‖ = Λ(n+1)·(n+1)^{-Re s}` (`Cmod_pterm`); `Λ(n) ≤ log n` for `n ≥ 1`
  (`Lam_le_ln`); the real majorant `blam s n = log(n+1)·(n+1)^{-Re s}` has convergent partial
  sums for `Re s > 1` (`blam_sum_cv`, Rocq's route: `log x ≤ x^c / c` with `c = (Re s − 1)/2`
  and the `p`-series of exponent `Re s − c > 1`); hence `Σ pterm s n` converges (`pvm_cv`),
  and `Phi s` is its sum (`Phi_spec`).

  TRANSCRIPTION (`DICTIONARY.md`). Rocq `Lam` is mathlib's `Λ = ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`, exact for every `n`), and the statements use `Λ`;
  `Rpower` is `CoqReals.Rpower` (`= rpow` for positive bases), `INR (S n) = n + 1`,
  `Un_cv (sum_f_R0 ·)` is `Tendsto` of `∑ range (N+1)`, `Cseries_cv` is kept (`CSeries`).
  Rocq's `{ P | … }` is `∃ P`. Rocq's `Phi s H` takes the proof `H : 1 < Re s` as an argument
  (it is `proj1_sig` of `pvm_cv`); here `Phi s = ∑' n, pterm s n` takes none, and `Phi_spec`
  carries the hypothesis.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Lam_le_ln` is `ArithmeticFunction.vonMangoldt_le_log`.
  The Rocq header names `Phi` as "the von Mangoldt Dirichlet series" and the first file of the
  Newman PNT route, but proves only convergence. The value is now identified (beyond Rocq):
  `HasSum (pterm s) (−ζ'(s)/ζ(s))` for `Re s > 1` (`pterm_hasSum_logDeriv`), i.e.
  `Phi s = −ζ'(s)/ζ(s)` (`Phi_eq_neg_logDeriv`), with `ζ = TDLean.Zeta.zetaSeries` and the
  repository's `TDLean.Zeta.LS_vonMangoldt_eq` (`L(Λ, s) = −ζ'/ζ`; `Phi_eq_LS`). At real
  `s > 1` this is `Ell2Zeta.dvmzeta_tendsto`. mathlib's `LSeries` is not used (banned).

  FINDINGS. All true as stated, none vacuous. `Lam_le_ln` holds also at `n = 0` (both sides
  `0`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.CZetaTerm2
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.Chebyshev
import TDLean.Zeta.VonMangoldt

namespace TDLean.Spectral.CVonMangoldtSeries

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CDirichlet
open ArithmeticFunction

/-! ## The term and its modulus -/

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : pterm. `Λ(n+1)·(n+1)^{-s}`. -/
noncomputable def pterm (s : ℂ) (n : ℕ) : ℂ := ((Λ (n + 1) : ℝ) : ℂ) * cterm s n

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : Cmod_pterm. -/
theorem Cmod_pterm (s : ℂ) (n : ℕ) :
    ‖pterm s n‖ = Λ (n + 1) * Rpower ((n : ℝ) + 1) (-s.re) := by
  rw [pterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
    Cmod_cterm]

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : Lam_le_ln. `Λ(n) ≤ log n` (mathlib's
`vonMangoldt_le_log`; the hypothesis `1 ≤ n` is not needed). -/
theorem Lam_le_ln (n : ℕ) (_hn : 1 ≤ n) : Λ n ≤ Real.log n := vonMangoldt_le_log

/-- The Rocq statement with Rocq's `Lam`. -/
theorem Lam_le_ln_coq (n : ℕ) (hn : 1 ≤ n) : VonMangoldtGlobal.Lam n ≤ Real.log n := by
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt]; exact Lam_le_ln n hn

/-! ## The real majorant -/

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : blam. `log(n+1)·(n+1)^{-Re s}`. -/
noncomputable def blam (s : ℂ) (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 1) * Rpower ((n : ℝ) + 1) (-s.re)

theorem summable_blam (s : ℂ) (hs : 1 < s.re) : Summable (blam s) := by
  set c := (s.re - 1) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((CZetaTerm.summable_pseries (s.re - c) (by rw [hc]; linarith)).mul_left c⁻¹)
  · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [blam, Rpower_eq_rpow h1]
    exact mul_nonneg (Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
      (by positivity)
  · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [blam, Rpower_eq_rpow h1]
    calc Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s.re)
        ≤ (c⁻¹ * ((n : ℝ) + 1) ^ c) * ((n : ℝ) + 1) ^ (-s.re) := by
          gcongr; exact CZetaTerm2.ln_le_rpow c _ hc0 h1'
      _ = c⁻¹ * ((n : ℝ) + 1) ^ (-(s.re - c)) := by
          rw [mul_assoc, ← Real.rpow_add h1]; ring_nf

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : blam_sum_cv. -/
theorem blam_sum_cv (s : ℂ) (hs : 1 < s.re) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1), blam s n) atTop (𝓝 T) :=
  ⟨_, (tendsto_add_atTop_iff_nat 1).2 (summable_blam s hs).hasSum.tendsto_sum_nat⟩

/-! ## The complex series -/

theorem norm_pterm_le (s : ℂ) (n : ℕ) : ‖pterm s n‖ ≤ blam s n := by
  rw [Cmod_pterm, blam]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  gcongr
  · rw [Rpower_eq_rpow h1]; positivity
  · have := Lam_le_ln (n + 1) (by omega); push_cast at this; exact this

theorem summable_pterm (s : ℂ) (hs : 1 < s.re) : Summable (pterm s) :=
  Summable.of_norm_bounded (summable_blam s hs) (norm_pterm_le s)

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : pvm_cv. -/
theorem pvm_cv (s : ℂ) (hs : 1 < s.re) : ∃ P, CSeries.Cseries_cv (pterm s) P :=
  ⟨_, CSeries.Cseries_cv_of_hasSum (summable_pterm s hs).hasSum⟩

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : Phi. `Σ Λ(n) n^{-s}` (no proof argument). -/
noncomputable def Phi (s : ℂ) : ℂ := ∑' n, pterm s n

/-- ORACLE: spectral-theory/CVonMangoldtSeries.v : Phi_spec. -/
theorem Phi_spec (s : ℂ) (H : 1 < s.re) : CSeries.Cseries_cv (pterm s) (Phi s) :=
  CSeries.Cseries_cv_of_hasSum (summable_pterm s H).hasSum

/-! ## Identification: `Phi = −ζ'/ζ` -/

/-- `pterm s n` is the `(n+1)`-st term `Λ(n+1)/(n+1)^s` of the repository's `L(Λ, s)`. -/
theorem pterm_eq (s : ℂ) (n : ℕ) :
    pterm s n = TDLean.Zeta.LamC (n + 1) / (((n + 1 : ℕ) : ℂ)) ^ s := by
  rw [pterm, cterm_eq, TDLean.Zeta.LamC, mul_one_div]

/-- `Σ pterm s n = L(Λ, s)` (the repository's `LS`, over `ℕ+`). -/
theorem pterm_hasSum_LS (s : ℂ) (hs : 1 < s.re) :
    HasSum (pterm s) (TDLean.Zeta.LS TDLean.Zeta.LamC s) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  rw [TDLean.Zeta.LS_eq_tsum_nat _ hs0]
  have hsum : Summable fun n : ℕ => TDLean.Zeta.LamC n / (n : ℂ) ^ s := by
    rw [← summable_nat_add_iff 1]
    exact (summable_pterm s hs).congr fun n => by rw [pterm_eq]
  have h := hsum.hasSum
  rw [← hasSum_nat_add_iff' 1] at h
  have e : pterm s = fun n : ℕ => TDLean.Zeta.LamC (n + 1) / (((n + 1 : ℕ) : ℂ)) ^ s :=
    funext (pterm_eq s)
  rw [e]
  simpa [TDLean.Zeta.LamC] using h

/-- **`Σ_{n ≥ 1} Λ(n) n^{-s} = −ζ'(s)/ζ(s)`** for `Re s > 1`. -/
theorem pterm_hasSum_logDeriv (s : ℂ) (hs : 1 < s.re) :
    HasSum (pterm s)
      (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s) := by
  rw [← TDLean.Zeta.LS_vonMangoldt_eq hs]; exact pterm_hasSum_LS s hs

/-- `Phi s = L(Λ, s)`. -/
theorem Phi_eq_LS (s : ℂ) (hs : 1 < s.re) : Phi s = TDLean.Zeta.LS TDLean.Zeta.LamC s :=
  (pterm_hasSum_LS s hs).tsum_eq

/-- **`Phi s = −ζ'(s)/ζ(s)`** for `Re s > 1`. -/
theorem Phi_eq_neg_logDeriv (s : ℂ) (hs : 1 < s.re) :
    Phi s = -deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s :=
  (pterm_hasSum_logDeriv s hs).tsum_eq

/-- `Phi_spec` with the limit named: the partial sums tend to `−ζ'(s)/ζ(s)`. -/
theorem Phi_spec_logDeriv (s : ℂ) (hs : 1 < s.re) :
    CSeries.Cseries_cv (pterm s)
      (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s) := by
  rw [← Phi_eq_neg_logDeriv s hs]; exact Phi_spec s hs

end TDLean.Spectral.CVonMangoldtSeries
