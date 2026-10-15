/-
  TDLean.Spectral.CritLineZeroCollapse

  ORACLE: spectral-theory/CritLineZeroCollapse.v

  WHAT THE ROCQ FILE PROVES (CONDITIONAL on a sign change of `Ξ = xir`).
  * `crit_sign_change_gives_zero_collapse`: IF `a < b` and `xir a · xir b < 0`, THEN some
    `t ∈ (a, b)` has `XiC(½ + it) = 0`, `ζ(½ + it) = 0`, and the even-cutoff alternating sums
    `ceta_partial (½ + it)` tend to `0` (`ccollapses`);
  * `crit_sign_change_gives_mirror_collapse`: under the same hypothesis, the alternating sums
    at `½ + it` and at its mirror `½ − it` both tend to `0`;
  * helpers `crit_Re_lt1` (`Re (½ + it) < 1`), `opp_signs` (`xy < 0` splits into the two
    sign cases), `crit_reflect_eq` (`1 − (½ + it) = ½ − it`).
  All 5 Rocq results are ported with their names. The chain is IVT
  (`ZeroCounting.sign_change_zero_up/_down`), `GammaCNe0.XiC_zero_iff_zetaC_zero_final`, and
  `EtaZetaStripC.crit_line_zero_iff_collapse`; the mirror uses `ZetaZeroPairing.XiC_zero_reflect`.

  BEYOND ROCQ: THE HYPOTHESIS IS DISCHARGED (three times). The Rocq header says no sign change
  is established "in this repo". Here the kernel-checked signs `Ξ(14) > 0 > Ξ(15)`
  (`XirSignChange`), `Ξ(22) > 0` (`SecondZeroChk22`) and `Ξ(26) < 0` (`ThirdZeroChk26`) give
  * `zero_collapse_14_15`: an unconditional instance of the capstone for `t ∈ (14, 15)`;
  * `mirror_collapse_14_15`: likewise the mirror statement;
  * `three_zero_collapses`: three distinct `t`s in `(14,15)`, `(15,22)`, `(22,26)`, each with
    `ζ(½ + it) = 0` and the alternating sums at `½ + it` tending to `0`.
  Mathlib form: `crit_sign_change_gives_zeta_eta`, with `ζ = TDLean.Zeta.zetaCont` and ALL
  partial sums `Σ_{i<N} (−1)^i (i+1)^{−(½+it)} → 0` (`EtaZetaStripC.crit_line_zero_iff_eta`).

  FINDINGS. All Rocq statements true; both capstones are conditional (as their header says),
  and the condition is now proved for three intervals. The "collapse" is the convergence of the
  alternating (η) series to `0` at a zero of ζ on the line, nothing more. Exhibiting zeros ON the
  line says nothing about zeros OFF it: RH is not proved here, nor anywhere in the repository.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.CZeta
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.ZetaZeroPairing
import TDLean.Spectral.EtaZetaStripC
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.ThirdZeroChk26

namespace TDLean.Spectral.CritLineZeroCollapse

open Complex Filter Topology
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir crit_eq)
open TDLean.Spectral.EtaZetaStripC (ceta_partial ccollapses crit_pos crit_H1)
open TDLean.Spectral.CZeta (zetaC)

/-- ORACLE: spectral-theory/CritLineZeroCollapse.v : crit_Re_lt1. `Re (½ + it) < 1`. -/
theorem crit_Re_lt1 (t : ℝ) : (crit t).re < 1 := by
  change (2⁻¹ : ℝ) < 1; norm_num

/-- ORACLE: spectral-theory/CritLineZeroCollapse.v : opp_signs.
`x y < 0 → (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)`. -/
theorem opp_signs (x y : ℝ) (H : x * y < 0) : (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · left; exact ⟨hx, by nlinarith⟩
  · subst hx; simp at H
  · right; exact ⟨hx, by nlinarith⟩

/-- ORACLE: spectral-theory/CritLineZeroCollapse.v : crit_reflect_eq.
`1 − (½ + it) = ½ − it`. -/
theorem crit_reflect_eq (t : ℝ) : 1 - crit t = crit (-t) := by
  apply Complex.ext <;> simp [crit]; norm_num

/-- ORACLE: spectral-theory/CritLineZeroCollapse.v : crit_sign_change_gives_zero_collapse.
CONDITIONAL: if `xir a · xir b < 0` (`a < b`), some `t ∈ (a, b)` has `XiC(½ + it) = 0`,
`ζ(½ + it) = 0` and `ccollapses (ceta_partial (½ + it))`. -/
theorem crit_sign_change_gives_zero_collapse (a b : ℝ) (Hab : a < b)
    (Hopp : xir a * xir b < 0) :
    ∃ t, (a < t ∧ t < b) ∧ XiC (crit t) = 0 ∧ zetaC (crit t) (crit_pos t) (crit_H1 t) = 0
      ∧ ccollapses (ceta_partial (crit t)) := by
  have Hz : ∃ t, (a < t ∧ t < b) ∧ BerryKeatingDilation.spec BerryKeatingDilation.Bxi t := by
    rcases opp_signs _ _ Hopp with ⟨Ha, Hb⟩ | ⟨Ha, Hb⟩
    · exact ZeroCounting.sign_change_zero_up a b Hab Ha Hb
    · exact ZeroCounting.sign_change_zero_down a b Hab Ha Hb
  obtain ⟨t, Ht, Hspec⟩ := Hz
  have HXi : XiC (crit t) = 0 := (BerryKeatingDilation.spec_Bxi_zero t).1 Hspec
  have Hzeta : zetaC (crit t) (crit_pos t) (crit_H1 t) = 0 :=
    (GammaCNe0.XiC_zero_iff_zetaC_zero_final (crit t) (crit_pos t) (crit_H1 t)
      (crit_Re_lt1 t)).1 HXi
  exact ⟨t, Ht, HXi, Hzeta,
    (EtaZetaStripC.crit_line_zero_iff_collapse t (crit_pos t) (crit_H1 t)).2 Hzeta⟩

/-- ORACLE: spectral-theory/CritLineZeroCollapse.v : crit_sign_change_gives_mirror_collapse.
CONDITIONAL: if `xir a · xir b < 0`, some `t ∈ (a, b)` has the alternating sums collapsing at
both `½ + it` and `½ − it`. -/
theorem crit_sign_change_gives_mirror_collapse (a b : ℝ) (Hab : a < b)
    (Hopp : xir a * xir b < 0) :
    ∃ t, (a < t ∧ t < b) ∧ ccollapses (ceta_partial (crit t))
      ∧ ccollapses (ceta_partial (crit (-t))) := by
  obtain ⟨t, Ht, HXi, -, Hcol⟩ := crit_sign_change_gives_zero_collapse a b Hab Hopp
  refine ⟨t, Ht, Hcol, ?_⟩
  have HXim : XiC (crit (-t)) = 0 := by
    rw [← crit_reflect_eq]; exact ZetaZeroPairing.XiC_zero_reflect _ HXi
  have Hzm : zetaC (crit (-t)) (crit_pos (-t)) (crit_H1 (-t)) = 0 :=
    (GammaCNe0.XiC_zero_iff_zetaC_zero_final (crit (-t)) (crit_pos (-t)) (crit_H1 (-t))
      (crit_Re_lt1 (-t))).1 HXim
  exact (EtaZetaStripC.crit_line_zero_iff_collapse (-t) (crit_pos (-t)) (crit_H1 (-t))).2 Hzm

/-! ## Beyond Rocq: mathlib form, and the hypothesis discharged -/

/-- The capstone with `ζ = TDLean.Zeta.zetaCont` and all partial sums of the η series:
if `xir a · xir b < 0`, some `t ∈ (a, b)` has `ζ(½ + it) = 0` and
`Σ_{i<N} (−1)^i (i+1)^{−(½+it)} → 0`. Conditional. -/
theorem crit_sign_change_gives_zeta_eta (a b : ℝ) (Hab : a < b) (Hopp : xir a * xir b < 0) :
    ∃ t, (a < t ∧ t < b) ∧ TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0 ∧
      Tendsto (fun N => ∑ i ∈ Finset.range N,
        (-1 : ℂ) ^ i * ((i : ℂ) + 1) ^ (-(1 / 2 + t * I))) atTop (𝓝 0) := by
  obtain ⟨t, Ht, -, Hz, -⟩ := crit_sign_change_gives_zero_collapse a b Hab Hopp
  have hc : (1 / 2 + t * I : ℂ) = EtaZetaStripC.crit_s t := by rw [← crit_eq]; rfl
  have Hz' : TDLean.Zeta.zetaCont (EtaZetaStripC.crit_s t) = 0 := by
    rw [← CZeta.zetaC_eq_zetaCont _ (crit_pos t) (crit_H1 t)]; exact Hz
  have He := (EtaZetaStripC.crit_line_zero_iff_eta t).1 Hz'
  simp only [EtaZetaStripC.cterm_cpow] at He
  refine ⟨t, Ht, ?_, ?_⟩
  · rw [hc]; exact Hz'
  · rw [hc]; exact He

/-- `xir 14 · xir 15 < 0`, kernel-checked (`XirSignChange`). -/
theorem xir_14_15_opp : xir 14 * xir 15 < 0 :=
  mul_neg_of_pos_of_neg XirSignChange.xir_14_pos XirSignChange.xir_15_neg

/-- **Unconditional instance of the capstone**: some `t ∈ (14, 15)` has `XiC(½ + it) = 0`,
`ζ(½ + it) = 0`, and the alternating sums at `½ + it` tending to `0`. -/
theorem zero_collapse_14_15 :
    ∃ t, (14 < t ∧ t < 15) ∧ XiC (crit t) = 0
      ∧ zetaC (crit t) (crit_pos t) (crit_H1 t) = 0 ∧ ccollapses (ceta_partial (crit t)) :=
  crit_sign_change_gives_zero_collapse 14 15 (by norm_num) xir_14_15_opp

/-- **Unconditional mirror instance**: for some `t ∈ (14, 15)` the alternating sums collapse at
both `½ + it` and `½ − it`. -/
theorem mirror_collapse_14_15 :
    ∃ t, (14 < t ∧ t < 15) ∧ ccollapses (ceta_partial (crit t))
      ∧ ccollapses (ceta_partial (crit (-t))) :=
  crit_sign_change_gives_mirror_collapse 14 15 (by norm_num) xir_14_15_opp

/-- **Three unconditional collapses**: `t₁ ∈ (14,15)`, `t₂ ∈ (15,22)`, `t₃ ∈ (22,26)` with
`ζ(½ + itᵢ) = 0` and `ccollapses (ceta_partial (½ + itᵢ))`. Nothing about other zeros or RH. -/
theorem three_zero_collapses :
    ∃ t₁ t₂ t₃ : ℝ, (14 < t₁ ∧ t₁ < 15) ∧ (15 < t₂ ∧ t₂ < 22) ∧ (22 < t₃ ∧ t₃ < 26) ∧
      ccollapses (ceta_partial (crit t₁)) ∧ ccollapses (ceta_partial (crit t₂)) ∧
      ccollapses (ceta_partial (crit t₃)) := by
  obtain ⟨t₁, h₁, -, -, c₁⟩ := zero_collapse_14_15
  obtain ⟨t₂, h₂, -, -, c₂⟩ := crit_sign_change_gives_zero_collapse 15 22 (by norm_num)
    (mul_neg_of_neg_of_pos XirSignChange.xir_15_neg SecondZeroChk22.xir_22_pos)
  obtain ⟨t₃, h₃, -, -, c₃⟩ := crit_sign_change_gives_zero_collapse 22 26 (by norm_num)
    (mul_neg_of_pos_of_neg SecondZeroChk22.xir_22_pos ThirdZeroChk26.xir_26_neg)
  exact ⟨t₁, t₂, t₃, h₁, h₂, h₃, c₁, c₂, c₃⟩

end TDLean.Spectral.CritLineZeroCollapse
