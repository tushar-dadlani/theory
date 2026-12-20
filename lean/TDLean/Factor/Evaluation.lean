/-
  TDLean.Factor.Evaluation -- **graphs as positive integers** (handoff §7, items P6, P7, A8).

  `eval g = ∏_{i<len} pᵢ^{gᵢ}` with `pᵢ = nthPrime i`.
  * `eval_eq`: independent of the representative (any stage bound computes it); `eval_one`,
    `eval_mul` (a monoid homomorphism to `ℕ`), `eval_pos`;
  * P6 `eval_primorial`: the primorial graph evaluates to the product of the first `n` primes;
  * `eval_split`: `eval g = pᵢ^{gᵢ} · rest` with `pᵢ ∤ rest` (Euclid, `prime_dvd_mul`);
  * **A8** `extends_iff_dvd_eval`: `Extends a b ↔ eval a ∣ eval b`: the extension order is
    divisibility, not the size order;
  * P7 `eval_injective` (unique factorisation);
  * `ofNat` (least-prime-factor recursion) with `eval_ofNat`, and the equivalence
    `evalEquiv : FactorGraph ≃ {n // 0 < n}`, both directions as data.

  Everything except the `Nat.Prime` forms below and `evalEquiv` is in
  `TDLean.Factor.EvaluationCore` (no Mathlib), under the same names.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.Graph
import TDLean.Factor.Primes
import TDLean.Factor.EvaluationCore
import Mathlib.Logic.Equiv.Defs

namespace TDLean.Factor

open TDLean.Factor.EuclidLoop (IsPrime)

private theorem isPrime_of_prime {p : Nat} (hp : p.Prime) : IsPrime p :=
  ⟨hp.two_le, fun d hd => hp.eq_one_or_self_of_dvd d hd⟩

/-- A prime dividing a power divides the base. -/
theorem prime_dvd_of_dvd_pow {q p : Nat} (hq : q.Prime) : ∀ k, q ∣ p ^ k → q ∣ p :=
  prime_dvd_of_dvd_pow_core (isPrime_of_prime hq)

theorem not_dvd_prodTo {q : Nat} (hq : q.Prime) {f : Nat → Nat} : ∀ n, (∀ j, j < n → ¬ q ∣ f j) → ¬ q ∣ prodTo f n :=
  not_dvd_prodTo_core (isPrime_of_prime hq)

/-- `p^a ∣ p^b · R`, `p ∤ R` ⇒ `a ≤ b`. -/
theorem exp_le_of_dvd {p a b R : Nat} (hp : p.Prime) (hR : ¬ p ∣ R) (hRpos : 0 < R) (h : p ^ a ∣ p ^ b * R) : a ≤ b :=
  exp_le_of_dvd_core (isPrime_of_prime hp) hR hRpos h

namespace FactorGraph

theorem primeIdx_spec {q : Nat} (hq : q.Prime) : nthPrime (primeIdx q) = q :=
  primeIdx_spec_core (isPrime_of_prime hq)

/-- **Graphs are the positive integers**: `eval` and `ofNat` are inverse. -/
def evalEquiv : FactorGraph ≃ {n : Nat // 0 < n} where
  toFun g := ⟨eval g, eval_pos g⟩
  invFun n := ofNat n.1
  left_inv g := eval_injective (eval_ofNat _ (eval_pos g))
  right_inv n := Subtype.ext (eval_ofNat n.1 n.2)

end FactorGraph

end TDLean.Factor
