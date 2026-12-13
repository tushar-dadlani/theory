/-
  TDLean.Spectral.XiEnumOnto

  ORACLE: spectral-theory/XiEnumOnto.v

  WHAT THE ROCQ FILE PROVES.
  * `grho_onto`: every zero of `ξ = XiC` is some `grho n` (from `XiGreedyEnum.cond_iv` at radius
    `‖z‖ + 1` and `XiMultiplicity.Mult_pos_iff`); `grho_zero` (`= cond_i`);
  * `RH_iff_WeilPositive_enum`, `WeilPositive_iff_no_left_enum`:
    `WeilPositivityReduction.RH_iff_WeilPositive` / `weil_positive_iff_no_left` with the
    enumeration hypotheses discharged by `grho`;
  * `grho_lists_a_certified_zero`: some `grho n` is `½ + it` with `10 < t < 16`.
  All 5 results are ported with their names.

  ADAPTED. `grho_lists_a_certified_zero` uses Rocq's `NineZeros.ninth_zero_in_10_16`, not
  ported; the Lean certificate is `XirSignChange.zetaCont_zero_14_15` (via
  `ThirdZeroChk26.three_zeros_critical_line`), which places the zero at `14 < t < 15` — a
  sharper window, so the Lean statement is STRENGTHENED (`14 < t < 15` implies `10 < t < 16`).

  FINDINGS. `grho_onto` is true and unconditional. The two Weil statements are, as the Rocq
  header itself says, ROUTING theorems: their two remaining hypotheses on `Wform`
  (`RH → W ≥ 0`, `¬RH → ¬ W ≥ 0`) together already are the conclusion
  (`WeilPositivityReduction.W_hyps_iff_conclusion`). Nothing here bears on RH.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiGreedyEnum
import TDLean.Spectral.WeilPositivityReduction

namespace TDLean.Spectral.XiEnumOnto

open Classical
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiMultiplicity (Mult Mult_pos_iff)
open TDLean.Spectral.XiGreedyEnum (grho L cond_i cond_iv takeN_L L_in_index)
open TDLean.Spectral.WeilPositivityReduction (WeilPositive)

/-! ## A. Onto -/

/-- ORACLE: spectral-theory/XiEnumOnto.v : grho_onto. Every zero of `ξ` is listed. -/
theorem grho_onto (z : ℂ) (hz : XiC z = 0) : ∃ n, z = grho n := by
  obtain ⟨N, HN⟩ := cond_iv (‖z‖ + 1) (by positivity)
  have hc := HN z (by linarith) hz
  have hm := (Mult_pos_iff z).2 hz
  have hin : z ∈ L N := by
    rw [← takeN_L]
    exact List.count_pos_iff.1 (by omega)
  obtain ⟨k, -, hk⟩ := L_in_index N z hin
  exact ⟨k, hk⟩

/-- ORACLE: spectral-theory/XiEnumOnto.v : grho_zero. -/
theorem grho_zero (n : ℕ) : XiC (grho n) = 0 := cond_i n

/-! ## B. Weil's criterion, with the enumeration discharged (routing theorems) -/

/-- ORACLE: spectral-theory/XiEnumOnto.v : RH_iff_WeilPositive_enum. -/
theorem RH_iff_WeilPositive_enum (Wform : (ℕ → ℝ) → ℝ)
    (Hsos : (∀ n, (grho n).re = 2⁻¹) → ∀ f, 0 ≤ Wform f)
    (Hneg : (∃ n, (grho n).re ≠ 2⁻¹) → ∃ f, Wform f < 0) :
    (∀ z, XiC z = 0 → z.re = 2⁻¹) ↔ ∀ f, 0 ≤ Wform f :=
  WeilPositivityReduction.RH_iff_WeilPositive grho grho_zero grho_onto Wform Hsos Hneg

/-- ORACLE: spectral-theory/XiEnumOnto.v : WeilPositive_iff_no_left_enum. -/
theorem WeilPositive_iff_no_left_enum (Wform : (ℕ → ℝ) → ℝ)
    (Hsos : (∀ n, (grho n).re = 2⁻¹) → ∀ f, 0 ≤ Wform f)
    (Hneg : (∃ n, (grho n).re ≠ 2⁻¹) → ∃ f, Wform f < 0) :
    (∀ f, 0 ≤ Wform f) ↔ ∀ z, XiC z = 0 → 2⁻¹ ≤ z.re :=
  WeilPositivityReduction.weil_positive_iff_no_left grho grho_zero grho_onto Wform Hsos Hneg

/-! ## C. Non-vacuity -/

/-- ORACLE: spectral-theory/XiEnumOnto.v : grho_lists_a_certified_zero.
STRENGTHENED window: `14 < t < 15` (Rocq: `10 < t < 16`). -/
theorem grho_lists_a_certified_zero :
    ∃ (t : ℝ) (n : ℕ), (14 < t ∧ t < 15) ∧ (1 / 2 + t * Complex.I : ℂ) = grho n := by
  obtain ⟨t, -, -, ht, -, -, hz, -, -⟩ := ThirdZeroChk26.three_zeros_critical_line
  obtain ⟨n, hn⟩ := grho_onto _ (XiZeroCount.XiC_zero_of_zeta t hz)
  exact ⟨t, n, ht, hn⟩

end TDLean.Spectral.XiEnumOnto
