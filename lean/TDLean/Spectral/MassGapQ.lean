/-
  TDLean.Spectral.MassGapQ

  ORACLE: spectral-theory/MassGapQ.v

  What the Rocq file proves (over `Q`). For the eigenvalue `mu y = ½ + ⅙ Σᵢ χ(eᵢ, y)` of the
  lazy bit-flip step on `𝔽₂³` (`HeatFlowQ.mu`, eight Walsh modes `y`): its values at the four
  representatives `000, 100, 110, 111` are `1, ⅔, ⅓, 0` (`mu_spectrum`), `mu 0 = 1`
  (`vacuum_stationary`), `mu e0 = ⅔` with Hamming weight `|e0| = 1` (`lightest_excitation`),
  and the conjunction `massgapQ`, which adds `0 ≤ mu y ≤ ⅔` for `y ≠ 0`
  (`HeatFlowQ.mu_bound`). All 5 results (and the definition `weight`) are ported.

  What "mass gap" means here. The second-largest eigenvalue of an 8-state averaging
  operator is `⅔`, so its spectral gap `1 - ⅔ = ⅓` is positive. That is all: it is a fact
  about a finite Markov kernel, proved by evaluating `mu` at points. There is no quantum
  field, gauge group, Hamiltonian or continuum limit; it says nothing about the Yang–Mills
  mass gap problem.

  mathlib identifications. `weight y` is the Hamming weight of `y` viewed as a vector
  in `Bool³` (`weight_eq_card`: the number of `true` coordinates). `cast_mu` of `HeatFlowQ`
  identifies `mu` with the real `HeatFlow.mu`.

  Findings. All true as stated. The header's claim `mu y = 1 - |y|/3` is checked by Rocq
  only at four representatives of the four shells; it holds for all eight modes and is
  proved here (`mu_eq_weight`). The gap is exact: `⅔` is attained (`spectral_gap`).
  Axioms: Rocq's file is closed; Lean reports at most `[propext, Classical.choice,
  Quot.sound]` (LEDGER §2).
-/
import TDLean.Spectral.HeatFlowQ
import Mathlib.Data.Fintype.Card

namespace TDLean.Spectral.MassGapQ

open TDLean.Spectral.WalshHadamard TDLean.Spectral.HeatFlowQ

/-- ORACLE: spectral-theory/MassGapQ.v : weight. The Hamming weight of a Walsh mode. -/
def weight (y : P3) : ℕ :=
  (if y.c0 then 1 else 0) + (if y.c1 then 1 else 0) + (if y.c2 then 1 else 0)

/-- ORACLE: spectral-theory/MassGapQ.v : mu_spectrum. -/
theorem mu_spectrum :
    mu ⟨false, false, false⟩ = 1 ∧ mu ⟨true, false, false⟩ = 2 / 3
    ∧ mu ⟨true, true, false⟩ = 1 / 3 ∧ mu ⟨true, true, true⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [mu, chrq, dot, e0, e1, e2]

/-- ORACLE: spectral-theory/MassGapQ.v : vacuum_stationary. -/
theorem vacuum_stationary : mu zero3 = 1 := mu_zero

/-- ORACLE: spectral-theory/MassGapQ.v : lightest_excitation. -/
theorem lightest_excitation : mu e0 = 2 / 3 ∧ weight e0 = 1 :=
  ⟨by norm_num [mu, chrq, dot, e0, e1, e2], rfl⟩

/-- ORACLE: spectral-theory/MassGapQ.v : massgapQ. -/
theorem massgapQ :
    (mu ⟨false, false, false⟩ = 1 ∧ mu ⟨true, false, false⟩ = 2 / 3
      ∧ mu ⟨true, true, false⟩ = 1 / 3 ∧ mu ⟨true, true, true⟩ = 0)
    ∧ mu zero3 = 1 ∧ mu e0 = 2 / 3
    ∧ (∀ y, y ≠ zero3 → 0 ≤ mu y ∧ mu y ≤ 2 / 3) :=
  ⟨mu_spectrum, mu_zero, lightest_excitation.1, mu_bound⟩

/-! ## The honest general statements -/

/-- The header's claim for all eight modes: `mu y = 1 - |y|/3`. -/
theorem mu_eq_weight (y : P3) : mu y = 1 - (weight y : ℚ) / 3 := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> norm_num [mu, chrq, dot, e0, e1, e2, weight]

/-- `weight` is the number of `true` coordinates of `y`. -/
theorem weight_eq_card (y : P3) :
    weight y = (Finset.univ.filter fun i : Fin 3 => ![y.c0, y.c1, y.c2] i).card := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- The spectral gap of the step operator is exactly `⅓`: every non-constant mode has
`mu y ≤ ⅔`, with equality at `e0`. -/
theorem spectral_gap :
    (∀ y, y ≠ zero3 → mu y ≤ 2 / 3) ∧ (∃ y, y ≠ zero3 ∧ mu y = 2 / 3) ∧ mu zero3 = 1 :=
  ⟨fun y hy => (mu_bound y hy).2, ⟨e0, by decide, lightest_excitation.1⟩, mu_zero⟩

end TDLean.Spectral.MassGapQ
