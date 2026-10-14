/-
  TDLean.Spectral.CZeta

  ORACLE: spectral-theory/CZeta.v

  WHAT IS PROVED. The Rocq file defines the complex Euler–Maclaurin continuation of ζ,
  `zetaC s = 1/(s−1) + Σ gtermC s n` for `Re s > 0`, `s ≠ 1` (the sum is the `Cseries_cv`
  limit chosen by `CZetaTerm.gtermC_cv`, `zetaC_series_cv`), and proves that it restricts on
  the real axis to the real continuation `zeta_cont` of `Ell2ZetaCont` (`zetaC_agree`), via
  `gtermC (s : ℂ) n = gterm s n` (`gtermC_RtoC`). Plus four `RtoC` cast helpers (`RtoC1`,
  `RtoC_opp`, `RtoC_minus`, `Cinv_RtoC`). All 7 Rocq results are ported (and `zetaC`).

  TRANSCRIPTION. `C` is `ℂ`, `RtoC r` is `(r : ℂ)`, `Cinv` is `⁻¹` (`DICTIONARY.md`);
  `Cminus C1 s ≠ C0` is `1 − s ≠ 0`; `proj1_sig (gtermC_cv …)` is `Classical.choose` of the
  Lean `gtermC_cv` (an `∃`); Rocq's `zeta_cont s Hs0 Hs1` is `Ell2ZetaCont.zeta_cont s`
  (proof arguments dropped there).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `zetaC` is the repository's from-scratch ζ:
  `zetaC s H0 H1 = TDLean.Zeta.zetaCont s` (`zetaC_eq_zetaCont`, from
  `CZetaTerm.gtermC_cv_zetaCont` and uniqueness of limits). Consequently `zetaC` is
  holomorphic on `{Re s > 0} \ {1}` (`zetaC_differentiableAt`, the repository's
  `differentiableAt_zetaCont`), and equals the Dirichlet series `TDLean.Zeta.zetaSeries s`
  for `Re s > 1` (`zetaC_eq_zetaSeries`). The four cast helpers are `Complex.ofReal_one`,
  `ofReal_neg`, `ofReal_sub`, `ofReal_inv`.

  FINDINGS. All true as stated. Two hypotheses are unnecessary: `Cinv_RtoC` holds for `r = 0`
  (Rocq's `Cinv 0 = 0`, mathlib's `0⁻¹ = 0`; `Cinv_RtoC'`), and `gtermC_RtoC` holds at `s = 1`
  (both sides are `1/(n+1)` there, by the same convention; `gtermC_RtoC'`). The header's
  "the Riemann zeta function on the critical strip" means `Re s > 0`; nothing about zeros.
  Rocq "Axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.Ell2ZetaCont

namespace TDLean.Spectral.CZeta

open Complex Filter Topology TDLean.Spectral.CZetaTerm TDLean.Spectral.ZetaContinuation

/-! ## `RtoC` helpers -/

/-- ORACLE: spectral-theory/CZeta.v : RtoC1. -/
theorem RtoC1 : ((1 : ℝ) : ℂ) = 1 := ofReal_one

/-- ORACLE: spectral-theory/CZeta.v : RtoC_opp. -/
theorem RtoC_opp (r : ℝ) : -(r : ℂ) = ((-r : ℝ) : ℂ) := (ofReal_neg r).symm

/-- ORACLE: spectral-theory/CZeta.v : RtoC_minus. -/
theorem RtoC_minus (r u : ℝ) : (r : ℂ) - u = ((r - u : ℝ) : ℂ) := (ofReal_sub r u).symm

/-- ORACLE: spectral-theory/CZeta.v : Cinv_RtoC. -/
theorem Cinv_RtoC (r : ℝ) (_hr : r ≠ 0) : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := (ofReal_inv r).symm

/-- `Cinv_RtoC` without the hypothesis `r ≠ 0`. -/
theorem Cinv_RtoC' (r : ℝ) : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := (ofReal_inv r).symm

/-! ## The complex term at real arguments -/

/-- ORACLE: spectral-theory/CZeta.v : gtermC_RtoC.
The complex Euler–Maclaurin term is real at real `s ≠ 1`. -/
theorem gtermC_RtoC (s : ℝ) (n : ℕ) (hs : s ≠ 1) : gtermC (s : ℂ) n = (gterm s n : ℂ) := by
  rw [gtermC_eq_zetaDiff _ (by exact_mod_cast hs), gterm_eq_zetaDiff s hs]

/-- `gtermC_RtoC` holds at `s = 1` too (both sides are `1/(n+1)`). -/
theorem gtermC_RtoC' (s : ℝ) (n : ℕ) : gtermC (s : ℂ) n = (gterm s n : ℂ) := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [ofReal_one, gtermC_one, gterm]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [Real.rpow_neg_one]
  · exact gtermC_RtoC s n hs

/-! ## ζ on `Re s > 0` -/

/-- ORACLE: spectral-theory/CZeta.v : zetaC.
`zetaC s = 1/(s−1) + Σ gtermC s n`, the sum being the limit chosen by `gtermC_cv`. -/
noncomputable def zetaC (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : ℂ :=
  (s - 1)⁻¹ + Classical.choose (gtermC_cv s H0 H1)

/-- ORACLE: spectral-theory/CZeta.v : zetaC_series_cv. -/
theorem zetaC_series_cv (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    CSeries.Cseries_cv (gtermC s) (Classical.choose (gtermC_cv s H0 H1)) :=
  Classical.choose_spec (gtermC_cv s H0 H1)

/-- The chosen limit is `ζ(s) − 1/(s−1)` (repository ζ). -/
theorem choose_gtermC_cv (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Classical.choose (gtermC_cv s H0 H1) = TDLean.Zeta.zetaCont s - 1 / (s - 1) := by
  have h1 := (CSeries.Cseries_cv_iff _ _).1 (zetaC_series_cv s H0 H1)
  have h2 := (CSeries.Cseries_cv_iff _ _).1 (gtermC_cv_zetaCont s H0 H1)
  exact tendsto_nhds_unique h1 h2

/-- **`zetaC` is the repository's `TDLean.Zeta.zetaCont`** on `Re s > 0`, `s ≠ 1`. -/
theorem zetaC_eq_zetaCont (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    zetaC s H0 H1 = TDLean.Zeta.zetaCont s := by
  rw [zetaC, choose_gtermC_cv s H0 H1, one_div]; ring

/-- `zetaC` as a `tsum`: `1/(s−1) + ∑' n, gtermC s n`. -/
theorem zetaC_eq_tsum (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    zetaC s H0 H1 = (s - 1)⁻¹ + ∑' n, gtermC s n := by
  rw [zetaC, (gtermC_hasSum s H0 H1).tsum_eq, choose_gtermC_cv s H0 H1, TDLean.Zeta.zetaCont]
  ring

/-- `zetaC` is holomorphic on `{Re s > 0} \ {1}` (through `zetaC_eq_zetaCont`). -/
theorem zetaC_differentiableAt (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    DifferentiableAt ℂ TDLean.Zeta.zetaCont s :=
  TDLean.Zeta.differentiableAt_zetaCont H0 fun h => H1 (by rw [h]; ring)

/-- For `Re s > 1`, `zetaC s` is the Dirichlet series `∑ n^{-s}` (`TDLean.Zeta.zetaSeries`). -/
theorem zetaC_eq_zetaSeries (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (hs : 1 < s.re) :
    zetaC s H0 H1 = TDLean.Zeta.zetaSeries s := by
  rw [zetaC_eq_zetaCont, TDLean.Zeta.zetaCont_eq_zetaSeries hs]

/-- ORACLE: spectral-theory/CZeta.v : zetaC_agree.
On the real axis `zetaC` is the real continuation `zeta_cont` of `Ell2ZetaCont`. -/
theorem zetaC_agree (s : ℝ) (_Hs0 : 0 < s) (Hs1 : s ≠ 1) (H0 : 0 < (s : ℂ).re)
    (H1 : 1 - (s : ℂ) ≠ 0) : zetaC (s : ℂ) H0 H1 = (Ell2ZetaCont.zeta_cont s : ℂ) := by
  rw [zetaC_eq_zetaCont, Ell2ZetaCont.zeta_cont_eq_zetaCont s Hs1]

/-- Non-vacuity: the hypotheses hold at `s = 2`, where `zetaC 2` is `∑ n^{-2}`
(`= π²/6` by `BaselZeta.zetaSeries_two`). -/
theorem zetaC_two :
    zetaC 2 (by norm_num) (by norm_num) = TDLean.Zeta.zetaSeries 2 :=
  zetaC_eq_zetaSeries 2 _ _ (by norm_num)

end TDLean.Spectral.CZeta
