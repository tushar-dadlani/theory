/-
  TDLean.Spectral.XiGoodRadius

  ORACLE: spectral-theory/XiGoodRadius.v

  WHAT THE ROCQ FILE PROVES. One theorem, `xi_good_radius`: for `r > 0`, `cov > 0` there are
  `rr ∈ [2r, 4r]` and `del ∈ (0, r]` with `del ≥ r/(Bxi cov + 1)` and `|w − ρ| ≥ del` for
  every zero `ρ` of `ξ` with `|ρ| < cov` and every `w` with `|w| = rr`. It is
  `CGoodRadius.good_radius_list` applied to the complete zero list of
  `XiZeroCount.xi_zero_count` at `R_c = 8(cov + 1)` (whose radius `R_j ≥ cov + 1`), with
  `#l ≤ Bxi cov` by definition of `XiZeroDensity.Bxi`. Ported with the same statement.

  BEYOND ROCQ.
  * `xi_good_radius_ncard`: the sharp form, with `del = r/(n(cov) + 1)` where
    `n(cov) = ncard {z : |z| < cov, ξ z = 0}` (the finite zero set, `XiZeroCount`), and
    `n(cov) ≤ Bxi cov` (`xi_ncard_le_Bxi`).
  * `xi_good_radius_explicit`: `Bxi` replaced by the explicit
    `(log 4 + 4(8 cov + 10) log(8 cov + 10))/log 3` (`XiZeroDensity.Bxi_le`).

  FINDINGS. True as stated and not vacuous (for `cov ≥ 27` six zeros of `ξ` are concerned,
  `XiZeroCount.xi_six_zeros`). The separation is RADIAL only (`|w| = rr` vs `|ρ|`), as the
  Rocq header says; it is a statement about the circle missing the zeros, nothing about
  where the zeros lie (no RH content). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoodRadius
import TDLean.Spectral.XiZeroDensity

namespace TDLean.Spectral.XiGoodRadius

open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroDensity (Bxi)

/-- ORACLE: spectral-theory/XiGoodRadius.v : xi_good_radius.
For `r, cov > 0`: `rr ∈ [2r, 4r]`, `0 < del ≤ r`, `r/(Bxi cov + 1) ≤ del`, and
`del ≤ |w − ρ|` for every zero `ρ` of `ξ` with `|ρ| < cov` and every `|w| = rr`. -/
theorem xi_good_radius (r cov : ℝ) (Hr : 0 < r) (Hcov : 0 < cov) :
    ∃ rr del : ℝ, 2 * r ≤ rr ∧ rr ≤ 4 * r ∧ 0 < del ∧ del ≤ r ∧
      r / (Bxi cov + 1) ≤ del ∧
      ∀ rho, XiC rho = 0 → ‖rho‖ < cov → ∀ w : ℂ, ‖w‖ = rr → del ≤ ‖w - rho‖ := by
  obtain ⟨l, Rj, -, -, HRjlo, -, -, Hcomp, Hcount, -⟩ :=
    XiZeroCount.xi_zero_count (8 * (cov + 1)) (by linarith)
  obtain ⟨rr, Hlo, Hhi, Hb⟩ := CGoodRadius.good_radius_list r l Hr
  have HN0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have HBx : (l.length : ℝ) ≤ Bxi cov := Hcount
  refine ⟨rr, r / ((l.length : ℝ) + 1), Hlo, Hhi, by positivity, ?_, ?_, ?_⟩
  · exact div_le_self Hr.le (by linarith)
  · exact div_le_div_of_nonneg_left Hr.le (by linarith) (by linarith)
  · intro rho Hz Hm w Hw
    exact Hb rho (Hcomp rho (by linarith) Hz) w Hw

/-! ## Beyond Rocq -/

/-- The zero set of `ξ` in `|z| < cov` has at most `Bxi cov` elements. -/
theorem xi_ncard_le_Bxi (cov : ℝ) (Hcov : 0 < cov) :
    ({z : ℂ | ‖z‖ < cov ∧ XiC z = 0}.ncard : ℝ) ≤ Bxi cov := by
  have hfin := (XiZeroCount.xi_zeros_ncard_le cov Hcov).1
  have h := XiZeroDensity.xi_count_below cov hfin.toFinset.toList Hcov
    (Finset.nodup_toList _)
    (fun x hx => ((hfin.mem_toFinset).1 (Finset.mem_toList.1 hx)).2)
    (fun x hx => ((hfin.mem_toFinset).1 (Finset.mem_toList.1 hx)).1)
  rwa [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ hfin] at h

/-- **Sharp form.** With `n = ncard {z : |z| < cov, ξ z = 0}`: some `rr ∈ [2r, 4r]` has
`r/(n + 1) ≤ |w − ρ|` for every zero `ρ` of `ξ` with `|ρ| < cov` and every `|w| = rr`. -/
theorem xi_good_radius_ncard (r cov : ℝ) (Hr : 0 < r) (Hcov : 0 < cov) :
    ∃ rr : ℝ, 2 * r ≤ rr ∧ rr ≤ 4 * r ∧
      ∀ rho, XiC rho = 0 → ‖rho‖ < cov → ∀ w : ℂ, ‖w‖ = rr →
        r / (({z : ℂ | ‖z‖ < cov ∧ XiC z = 0}.ncard : ℝ) + 1) ≤ ‖w - rho‖ := by
  have hfin := (XiZeroCount.xi_zeros_ncard_le cov Hcov).1
  obtain ⟨rr, Hlo, Hhi, Hb⟩ := CGoodRadius.good_radius_list r hfin.toFinset.toList Hr
  refine ⟨rr, Hlo, Hhi, fun rho Hz Hm w Hw => ?_⟩
  have h := Hb rho (Finset.mem_toList.2 (hfin.mem_toFinset.2 ⟨Hm, Hz⟩)) w Hw
  rwa [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ hfin] at h

/-- **Explicit form.** `Bxi cov` replaced by `(log 4 + 4(8 cov + 10) log(8 cov + 10))/log 3`. -/
theorem xi_good_radius_explicit (r cov : ℝ) (Hr : 0 < r) (Hcov : 0 < cov) :
    ∃ rr : ℝ, 2 * r ≤ rr ∧ rr ≤ 4 * r ∧
      ∀ rho, XiC rho = 0 → ‖rho‖ < cov → ∀ w : ℂ, ‖w‖ = rr →
        r / ((Real.log 4 + 4 * (8 * cov + 10) * Real.log (8 * cov + 10)) / Real.log 3 + 1)
          ≤ ‖w - rho‖ := by
  obtain ⟨rr, Hlo, Hhi, Hb⟩ := xi_good_radius_ncard r cov Hr Hcov
  refine ⟨rr, Hlo, Hhi, fun rho Hz Hm w Hw => (le_trans ?_ (Hb rho Hz Hm w Hw))⟩
  have h1 := xi_ncard_le_Bxi cov Hcov
  have h2 := XiZeroDensity.Bxi_le cov Hcov.le
  have h0 : (0 : ℝ) ≤ ({z : ℂ | ‖z‖ < cov ∧ XiC z = 0}.ncard : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left Hr.le (by linarith) (by linarith)

end TDLean.Spectral.XiGoodRadius
