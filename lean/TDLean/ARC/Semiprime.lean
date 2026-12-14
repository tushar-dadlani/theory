/-
  TDLean.ARC.Semiprime -- "each ARC task is a semiprime factorization problem".

  ORACLE: arc-agi/ARC_SemiprimeFactorization.v

  WHAT THE ROCQ FILE PROVES. `predict_factor N A = N / A` when `A ∣ N` (else 0), and
  `factor_theorem`: `predict_factor (A·B) A = B` for `A > 0`. `consistent_predicts_correctly`
  takes a training pair `(A_train, B_train)` with `A_train·B_train = N` but never uses it:
  it is `factor_theorem` again. The four evaluated "tasks" are `predict_factor` on literals.

  WHAT IS WRONG. The title claims every ARC task is a SEMIPRIME factorisation, and the banner
  lists the tasks as `21 = 3×7 (semiprime)`, `36`, `130`, `6156`. Only 21 is a semiprime:
  `36 = 2²·3²`, `130 = 2·5·13`, `6156 = 2²·3⁴·19` are not (`not_semiprime`), and the
  "factors" 4, 9, 10, 76, 81 are not prime. The file's own `is_semiprime` is never applied.
  Nothing connects the cell counts to factoring: the content is `(A·B)/A = B`.
-/
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Tactic.NormNum.Prime

namespace TDLean.ARC.Semiprime

/-- ORACLE: arc-agi/ARC_SemiprimeFactorization.v : predict_factor -/
def predictFactor (N A : ℕ) : ℕ := if N % A = 0 then N / A else 0

/-- ORACLE: arc-agi/ARC_SemiprimeFactorization.v : factor_theorem -/
theorem factor_theorem (A B : ℕ) (hA : 0 < A) : predictFactor (A * B) A = B := by
  simp [predictFactor, Nat.mul_mod_right, Nat.mul_div_cancel_left B hA]

/-- The training pair is not used.
  ORACLE: arc-agi/ARC_SemiprimeFactorization.v : consistent_predicts_correctly -/
theorem consistent_predicts_correctly (At Bt A B N : ℕ) (_ : 0 < At) (hA : 0 < A)
    (_ : At * Bt = N) (h : A * B = N) : predictFactor N A = B := by
  subst h; exact factor_theorem A B hA

/-- ORACLE: arc-agi/ARC_SemiprimeFactorization.v : task_11e1fe23_pred, task_0d3d703e_pred,
  task_11852cab_pred, highest_nat_prediction -/
theorem examples :
    predictFactor 21 3 = 7 ∧ predictFactor 36 4 = 9 ∧ predictFactor 130 10 = 13 ∧
      predictFactor 6156 81 = 76 := by decide

/-- ORACLE: arc-agi/ARC_SemiprimeFactorization.v : is_semiprime -/
def IsSemiprime (N : ℕ) : Prop := ∃ p q, p.Prime ∧ q.Prime ∧ p * q = N

/-- A semiprime has exactly two prime factors with multiplicity.
  ORACLE: arc-agi/ARC_SemiprimeFactorization.v -- auxiliary to this port -/
theorem IsSemiprime.length {N : ℕ} (h : IsSemiprime N) : N.primeFactorsList.length = 2 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  rfl

/-- ORACLE: arc-agi/ARC_SemiprimeFactorization.v : task_11e1fe23_N -/
theorem semiprime_21 : IsSemiprime 21 :=
  ⟨3, 7, Nat.prime_def_lt.2 ⟨by decide, by decide⟩, Nat.prime_def_lt.2 ⟨by decide, by decide⟩, rfl⟩

/-- **Correction.** Three of the four banner tasks are not semiprimes.
  ORACLE: arc-agi/ARC_SemiprimeFactorization.v : is_semiprime -/
theorem not_semiprime : ¬ IsSemiprime 36 ∧ ¬ IsSemiprime 130 ∧ ¬ IsSemiprime 6156 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := h.length
    simp [Nat.primeFactorsList_ofNat] at this

end TDLean.ARC.Semiprime
