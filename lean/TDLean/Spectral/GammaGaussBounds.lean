/-
  TDLean.Spectral.GammaGaussBounds

  ORACLE: spectral-theory/GammaGaussBounds.v

  WHAT IS PROVED. Two elementary facts about `exp`:
  * `exp_pow_nat`: `(exp a) ^ N = exp (a * N)` — mathlib's `Real.exp_nat_mul` up to commuting
    the product;
  * `one_minus_pow_le_exp`: `(1 - t / N) ^ N ≤ exp (-t)` for `0 ≤ t ≤ N` — the dominating bound
    used for the Gauss-limit representation of `Γ`.

  IDENTIFICATIONS WITH MATHLIB. `one_minus_pow_le_exp` is `Real.one_sub_div_pow_le_exp_neg`
  (which mathlib itself uses for exactly this purpose in `Gamma/Beta.lean`, the Gauss limit
  `Real.GammaSeq_tendsto_Gamma`).

  FINDINGS. The hypothesis `0 ≤ t` is superfluous: the bound holds for every `t ≤ N`
  (`one_minus_pow_le_exp_of_le`, which is mathlib's form). Both Coq results are true and are
  ported with the same statements.
-/
import Mathlib.Analysis.SpecialFunctions.Exp

namespace TDLean.Spectral.GammaGaussBounds

open Real

/-- ORACLE: spectral-theory/GammaGaussBounds.v : exp_pow_nat.
`(exp a)^N = exp (a * N)`. -/
theorem exp_pow_nat (a : ℝ) (N : ℕ) : (exp a) ^ N = exp (a * N) := by
  rw [← Real.exp_nat_mul, mul_comm]

/-- The bound for every `t ≤ N` (no sign condition on `t`); this is mathlib's
`Real.one_sub_div_pow_le_exp_neg`. -/
theorem one_minus_pow_le_exp_of_le (t : ℝ) (N : ℕ) (htN : t ≤ N) :
    (1 - t / N) ^ N ≤ exp (-t) :=
  Real.one_sub_div_pow_le_exp_neg htN

/-- ORACLE: spectral-theory/GammaGaussBounds.v : one_minus_pow_le_exp.
`(1 - t/N)^N ≤ exp(-t)` for `0 ≤ t ≤ N`. The hypothesis `0 ≤ t` is not needed
(`one_minus_pow_le_exp_of_le`). -/
theorem one_minus_pow_le_exp (t : ℝ) (N : ℕ) (_ht0 : 0 ≤ t) (htN : t ≤ N) :
    (1 - t / N) ^ N ≤ exp (-t) :=
  one_minus_pow_le_exp_of_le t N htN

end TDLean.Spectral.GammaGaussBounds
