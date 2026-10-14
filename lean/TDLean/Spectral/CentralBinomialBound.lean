/-
  TDLean.Spectral.CentralBinomialBound

  ORACLE: spectral-theory/CentralBinomialBound.v

  What the Rocq file proves (over `nat`, axiom-free). Four results:
  * `fact_S`: `(n+1)! = (n+1)·n!`;
  * `central_upper`: `(2M)! ≤ 4^M (M!)²`;
  * `central_lower`: `4^M (M!)² ≤ (2M+1)·(2M)!`;
  * `central_bounds_M3`: the `M = 3` instance of both, checked by computation.
  Together: `4^M/(2M+1) ≤ C(2M,M) ≤ 4^M`.

  mathlib identification. `(2M)! = centralBinom M · (M!)²` (`factorial_two_mul_eq`), so
  `central_upper` is `Nat.centralBinom_le_four_pow` and `central_lower` is
  `Nat.four_pow_le_two_mul_add_one_mul_central_binom`, multiplied through by `(M!)²`. Both
  are proved here by the Coq induction *and* derived from mathlib (`*_of_mathlib`).

  Findings. Correct as stated. The header's further claim — that these give
  `(log 2)N − log(N+1) ≤ D(N) ≤ (log 2)N` for `D(N) = log N! − 2 log ⌊N/2⌋!`, "the missing
  ingredient behind ψ(x) ≍ x" — is not in the file; only the even case `N = 2M` follows
  directly. `central_bounds_M3` is a finite check, as its name says. Proofs here are over ℕ
  and use only `decide`/`omega`/`nlinarith`; `#print axioms` still reports the core three
  (mathlib's ℕ order lemmas route through them), so the Coq "closed" status is not matched
  (LEDGER §2). No `Admitted`.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith

namespace TDLean.Spectral.CentralBinomialBound

open Nat

/-- ORACLE: spectral-theory/CentralBinomialBound.v : fact_S.
    `(n+1)! = (n+1)·n!` (mathlib `Nat.factorial_succ`). -/
theorem fact_S (n : ℕ) : (n + 1)! = (n + 1) * n ! := Nat.factorial_succ n

/-- ORACLE: spectral-theory/CentralBinomialBound.v : central_upper.
    `(2M)! ≤ 4^M · (M!)²`, by induction (the step is `(2M+2)(2M+1) ≤ 4(M+1)²`). -/
theorem central_upper (M : ℕ) : (2 * M)! ≤ 4 ^ M * (M ! * M !) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, factorial_succ, factorial_succ,
      factorial_succ M, pow_succ]
    have hle : (2 * M + 1 + 1) * (2 * M + 1) ≤ 4 * ((M + 1) * (M + 1)) := by nlinarith
    calc (2 * M + 1 + 1) * ((2 * M + 1) * (2 * M)!)
        = ((2 * M + 1 + 1) * (2 * M + 1)) * (2 * M)! := by ring
      _ ≤ (4 * ((M + 1) * (M + 1))) * (4 ^ M * (M ! * M !)) := Nat.mul_le_mul hle ih
      _ = 4 ^ M * 4 * ((M + 1) * M ! * ((M + 1) * M !)) := by ring

/-- ORACLE: spectral-theory/CentralBinomialBound.v : central_lower.
    `4^M · (M!)² ≤ (2M+1) · (2M)!`, by induction (the step is `2(M+1) ≤ 2M+3`). -/
theorem central_lower (M : ℕ) : 4 ^ M * (M ! * M !) ≤ (2 * M + 1) * (2 * M)! := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e1 : (2 * (M + 1))! = (2 * M + 2) * ((2 * M + 1) * (2 * M)!) := by
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, factorial_succ, factorial_succ]
    rw [e1, factorial_succ M, pow_succ]
    calc 4 ^ M * 4 * ((M + 1) * M ! * ((M + 1) * M !))
        = (4 * (M + 1) * (M + 1)) * (4 ^ M * (M ! * M !)) := by ring
      _ ≤ (4 * (M + 1) * (M + 1)) * ((2 * M + 1) * (2 * M)!) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * M + 3) * (2 * M + 2) * ((2 * M + 1) * (2 * M)!) := by
        apply Nat.mul_le_mul_right; nlinarith
      _ = (2 * (M + 1) + 1) * ((2 * M + 2) * ((2 * M + 1) * (2 * M)!)) := by ring

/-- ORACLE: spectral-theory/CentralBinomialBound.v : central_bounds_M3.
    The `M = 3` instance (`720 ≤ 2304 ≤ 5040`), as the same boolean the Coq file computes.
    A finite check, as its name says. -/
theorem central_bounds_M3 :
    (Nat.ble (6)! (4 ^ 3 * ((3)! * (3)!)) && Nat.ble (4 ^ 3 * ((3)! * (3)!)) ((2 * 3 + 1) * (6)!))
      = true := by
  decide

/-- `(2M)! = centralBinom M · (M!)²`. -/
theorem factorial_two_mul_eq (M : ℕ) : (2 * M)! = centralBinom M * (M ! * M !) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
  rw [show 2 * M - M = M by omega, ← centralBinom_eq_two_mul_choose] at h
  rw [← h]; ring

/-- `central_upper` derived from mathlib's `Nat.centralBinom_le_four_pow`. -/
theorem central_upper_of_mathlib (M : ℕ) : (2 * M)! ≤ 4 ^ M * (M ! * M !) := by
  rw [factorial_two_mul_eq]
  exact Nat.mul_le_mul_right _ (centralBinom_le_four_pow M)

/-- `central_lower` derived from mathlib's `Nat.four_pow_le_two_mul_add_one_mul_central_binom`. -/
theorem central_lower_of_mathlib (M : ℕ) : 4 ^ M * (M ! * M !) ≤ (2 * M + 1) * (2 * M)! := by
  rw [factorial_two_mul_eq, ← mul_assoc (2 * M + 1)]
  refine Nat.mul_le_mul_right _ ?_
  rw [centralBinom_eq_two_mul_choose]
  exact four_pow_le_two_mul_add_one_mul_central_binom M

/-- The sandwich in binomial form: `4^M ≤ (2M+1) C(2M,M)` and `C(2M,M) ≤ 4^M`. -/
theorem central_binom_sandwich (M : ℕ) :
    4 ^ M ≤ (2 * M + 1) * centralBinom M ∧ centralBinom M ≤ 4 ^ M := by
  refine ⟨?_, centralBinom_le_four_pow M⟩
  have h := central_lower M
  rw [factorial_two_mul_eq, ← mul_assoc (2 * M + 1)] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (factorial_pos M) (factorial_pos M))

end TDLean.Spectral.CentralBinomialBound
