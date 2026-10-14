/-
  TDLean.Spectral.LnConstants

  ORACLE: spectral-theory/LnConstants.v

  What the Rocq file proves. Certified rational enclosures
  `0.6931470 ≤ ln 2 ≤ 0.6931486` (`ln2_bounds`, one call of `LnSeries.ln_enclosure` at
  `h = 1/3`, `K = 5`) and `1.144668 ≤ ln π ≤ 1.144737` (`lnPI_bounds`, via
  `ln π = ln 2 + ln (π/2)`, the bracket `1.5707 ≤ π/2 ≤ 1.5708` from `CertifiedPi`, and
  `ln_enclosure` at each endpoint with `K = 3`: `ln_15707`, `ln_15708`), plus the helpers
  `ln_mono`, `Lser_3`, `Lser_5`. All 7 results are ported, with the same proof route.

  mathlib identifications. Coq's `ln` on positive arguments is `Real.log`
  (`CoqReals.ln_of_pos`); every argument here is positive, so all statements are over
  `Real.log`. `ln_mono` is `Real.log_le_log`. `LnSeries.Lser` is the repo's partial sum of
  the `artanh` series (identified in `LnSeries`). `ln2_bounds_of_mathlib` cross-checks
  `ln2_bounds` against mathlib's independent `Real.log_two_gt_d9` / `Real.log_two_lt_d9`
  (not used in the main proof).

  Findings. None: both enclosures are correct and are re-proved here from the series
  enclosure alone. Lean results report `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LnSeries
import TDLean.Spectral.CertifiedPi
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TDLean.Spectral.LnConstants

open Real Finset TDLean.Spectral.LnSeries TDLean.Spectral.CertifiedPi

/-- ORACLE: spectral-theory/LnConstants.v : ln_mono. -/
theorem ln_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- ORACLE: spectral-theory/LnConstants.v : Lser_3. -/
theorem Lser_3 (h : ℝ) : Lser 3 h = h + h ^ 3 / 3 + h ^ 5 / 5 + h ^ 7 / 7 := by
  simp [Lser, sum_range_succ]; ring

/-- ORACLE: spectral-theory/LnConstants.v : Lser_5. -/
theorem Lser_5 (h : ℝ) :
    Lser 5 h = h + h ^ 3 / 3 + h ^ 5 / 5 + h ^ 7 / 7 + h ^ 9 / 9 + h ^ 11 / 11 := by
  simp [Lser, sum_range_succ]; ring

/-- ORACLE: spectral-theory/LnConstants.v : ln2_bounds.
  `0.6931470 ≤ log 2 ≤ 0.6931486`. -/
theorem ln2_bounds :
    6931470 / 10000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 6931486 / 10000000 := by
  obtain ⟨hlo, hhi⟩ := ln_enclosure 2 5 (by norm_num)
  have hh : ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [hh, Lser_5] at hlo hhi
  constructor
  · norm_num at hlo ⊢; linarith
  · norm_num at hhi ⊢; linarith

/-- Cross-check of `ln2_bounds` against mathlib's independent bounds on `log 2`. -/
theorem ln2_bounds_of_mathlib :
    6931470 / 10000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 6931486 / 10000000 := by
  constructor
  · linarith [Real.log_two_gt_d9, show (6931470 / 10000000 : ℝ) ≤ 0.6931471803 by norm_num]
  · linarith [Real.log_two_lt_d9, show (0.6931471808 : ℝ) ≤ 6931486 / 10000000 by norm_num]

/-- ORACLE: spectral-theory/LnConstants.v : ln_15707. -/
theorem ln_15707 : 4515210 / 10000000 ≤ Real.log (15707 / 10000) := by
  obtain ⟨hlo, -⟩ := ln_enclosure (15707 / 10000) 3 (by norm_num)
  have hh : ((15707 / 10000 : ℝ) - 1) / (15707 / 10000 + 1) = 5707 / 25707 := by norm_num
  rw [hh, Lser_3] at hlo
  norm_num at hlo ⊢; linarith

/-- ORACLE: spectral-theory/LnConstants.v : ln_15708. -/
theorem ln_15708 : Real.log (15708 / 10000) ≤ 4515876 / 10000000 := by
  obtain ⟨-, hhi⟩ := ln_enclosure (15708 / 10000) 3 (by norm_num)
  have hh : ((15708 / 10000 : ℝ) - 1) / (15708 / 10000 + 1) = 5708 / 25708 := by norm_num
  rw [hh, Lser_3] at hhi
  norm_num at hhi ⊢; linarith

/-- ORACLE: spectral-theory/LnConstants.v : lnPI_bounds.
  `1.144668 ≤ log π ≤ 1.144737`. -/
theorem lnPI_bounds :
    1144668 / 1000000 ≤ Real.log π ∧ Real.log π ≤ 1144737 / 1000000 := by
  have hPl := PI_lower
  have hPu := PI_upper
  have hsplit : Real.log π = Real.log 2 + Real.log (π / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have hlo : Real.log (15707 / 10000) ≤ Real.log (π / 2) := ln_mono _ _ (by norm_num) (by linarith)
  have hhi : Real.log (π / 2) ≤ Real.log (15708 / 10000) :=
    ln_mono _ _ (by positivity) (by linarith)
  have h1 := ln_15707
  have h2 := ln_15708
  obtain ⟨h3, h4⟩ := ln2_bounds
  rw [hsplit]
  constructor <;> linarith

end TDLean.Spectral.LnConstants
