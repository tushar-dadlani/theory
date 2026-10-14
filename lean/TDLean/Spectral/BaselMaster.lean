/-
  TDLean.Spectral.BaselMaster

  ORACLE: spectral-theory/BaselMaster.v

  What the Rocq file proves. One theorem, `basel_arc`, the conjunction of four already-proved
  milestones of the Basel arc:
  (M1) `cot²x < 1/x² < 1 + cot²x` on `(0, π/2)` (`BaselTrig.cot_sq_bounds`);
  (M2) `sin((2m+1)θ) = sin^{2m+1}θ · Pcot m (cot²θ)` when `sin θ ≠ 0`
       (`BaselCotPoly.sin_eq_sinpow_Pcot`);
  (M3) `Σ_{k=1}^m cot²(kπ/(2m+1)) = m(2m−1)/3` for `1 ≤ m` (`BaselVieta.cot_sq_sum`);
  (M4) `proj1_sig zeta2_converges = π²/6` (`BaselZeta.basel`).

  Lean statement. Coq's `proj1_sig zeta2_converges` (the limit carried by a `sig`) is
  `Classical.choose ZetaConverge.zeta2_converges` (`BaselZeta.basel_choose`); `INR` is the
  `ℕ → ℝ` cast, `sum_f_R0 f (m-1)` is `∑ k ∈ range (m - 1 + 1), f k`, and both transcribed
  `Rcot`s are kept as in the Rocq statement (each is `Real.cot`).

  mathlib identifications. `basel_arc_mathlib` restates (M4) as `HasSum (1/(k+1)²) (π²/6)`
  and `TDLean.Zeta.zetaSeries 2 = π²/6` (from wave 4; mathlib's banned `ZetaValues` unused).

  Findings. True as stated; the theorem is a bundle of earlier results and adds no content.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (Rocq: the classical-ℝ axioms).
-/
import TDLean.Spectral.BaselZeta
import TDLean.Spectral.BaselCotPoly

namespace TDLean.Spectral.BaselMaster

open Finset

/-- ORACLE: spectral-theory/BaselMaster.v : basel_arc. The four milestones of `ζ(2) = π²/6`. -/
theorem basel_arc :
    (∀ x : ℝ, 0 < x → x < Real.pi / 2 →
      BaselTrig.Rcot x ^ 2 < 1 / x ^ 2 ∧ 1 / x ^ 2 < 1 + BaselTrig.Rcot x ^ 2) ∧
    (∀ (m : ℕ) (θ : ℝ), Real.sin θ ≠ 0 →
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) =
        Real.sin θ ^ (2 * m + 1) * BaselCotPoly.Pcot m (BaselCotPoly.Rcot θ ^ 2)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ range (m - 1 + 1),
          BaselCotPoly.Rcot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 =
        m * (2 * m - 1) / 3) ∧
    Classical.choose ZetaConverge.zeta2_converges = Real.pi ^ 2 / 6 := by
  refine ⟨BaselTrig.cot_sq_bounds, fun m θ hs => ?_, fun m hm => ?_, BaselZeta.basel_choose⟩
  · rw [BaselCotPoly.Rcot_eq_cot]; exact BaselCotPoly.sin_eq_sinpow_Pcot m θ hs
  · simp only [BaselCotPoly.Rcot_eq_cot]; exact BaselVieta.cot_sq_sum m hm

/-- (M4) over mathlib's and the repository's objects: `Σ 1/(k+1)² = π²/6` and
`TDLean.Zeta.zetaSeries 2 = π²/6`. -/
theorem basel_arc_mathlib :
    HasSum ZetaConverge.zterm (Real.pi ^ 2 / 6) ∧
      TDLean.Zeta.zetaSeries 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) :=
  ⟨BaselZeta.hasSum_zeta2, BaselZeta.zetaSeries_two⟩

end TDLean.Spectral.BaselMaster
