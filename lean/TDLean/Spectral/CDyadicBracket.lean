/-
  TDLean.Spectral.CDyadicBracket

  ORACLE: spectral-theory/CDyadicBracket.v

  What the Rocq file proves (over classical `R`):
  * `pow2_mono`: `m ≤ n → 2^m ≤ 2^n`;
  * `least_pow2`: if `x ≤ 2^N` then some `K` has `x ≤ 2^K` and `2^j < x` for all `j < K`;
  * `dyadic_bracket`: `1 ≤ x → ∃ K, x ≤ 2^K ∧ 2^K < 2x`.

  mathlib identifications. `pow2_mono` is `pow_le_pow_right₀`; the upper witness is
  `pow_unbounded_of_one_lt` (Rocq `Pow_x_infinity`); the least `K` of `least_pow2` is
  `Nat.find` of `∃ K, x ≤ 2^K`. Honest strengthening: `dyadic_bracket_pos` holds for every
  `x > 1/2` (the Rocq hypothesis is `1 ≤ x`), and `dyadic_bracket_half_fails` shows the
  bound `1/2` is sharp.

  Findings. All three statements are correct as named; nothing vacuous.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.CDyadicBracket

/-- ORACLE: spectral-theory/CDyadicBracket.v : pow2_mono. (mathlib `pow_le_pow_right₀`.) -/
theorem pow2_mono (m n : ℕ) (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  pow_le_pow_right₀ (by norm_num) h

/-- ORACLE: spectral-theory/CDyadicBracket.v : least_pow2. The witness is `Nat.find`. -/
theorem least_pow2 (x : ℝ) (N : ℕ) (hN : x ≤ 2 ^ N) :
    ∃ K : ℕ, x ≤ 2 ^ K ∧ ∀ j < K, (2 : ℝ) ^ j < x := by
  classical
  have hex : ∃ K : ℕ, x ≤ 2 ^ K := ⟨N, hN⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  exact lt_of_not_ge (Nat.find_min hex hj)

/-- The bracket for every `x > 1/2` (the Rocq hypothesis is `1 ≤ x`). -/
theorem dyadic_bracket_pos (x : ℝ) (hx : 1 / 2 < x) :
    ∃ K : ℕ, x ≤ 2 ^ K ∧ (2 : ℝ) ^ K < 2 * x := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hK, hmin⟩ := least_pow2 x N hN.le
  refine ⟨K, hK, ?_⟩
  rcases K with _ | K
  · simp; linarith
  · have := hmin K (Nat.lt_succ_self K)
    rw [pow_succ]; linarith

/-- ORACLE: spectral-theory/CDyadicBracket.v : dyadic_bracket. -/
theorem dyadic_bracket (x : ℝ) (hx : 1 ≤ x) :
    ∃ K : ℕ, x ≤ 2 ^ K ∧ (2 : ℝ) ^ K < 2 * x :=
  dyadic_bracket_pos x (by linarith)

/-- The hypothesis of `dyadic_bracket_pos` is sharp: at `x = 1/2` no `K : ℕ` works. -/
theorem dyadic_bracket_half_fails : ¬ ∃ K : ℕ, (1 / 2 : ℝ) ≤ 2 ^ K ∧ (2 : ℝ) ^ K < 2 * (1 / 2) := by
  rintro ⟨K, -, hK⟩
  have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  linarith

end TDLean.Spectral.CDyadicBracket
