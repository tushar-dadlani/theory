/-
  TDLean.Factor.EuclidBridge -- **the axiom-free Euclid loop meets the factor graphs.**

  `TDLean.Factor.EuclidLoop` uses no axioms at all; the rest of `TDLean/Factor` is choice-free but
  uses `propext` (through mathlib's `Nat.Prime`, `%` and `simp`). This file is the one place where
  the two meet, so `propext` enters here and nowhere in the loop itself.

  * `isPrime_iff`: the loop's `IsPrime` is mathlib's `Nat.Prime`.
  * `lf_eq_ldiv`, `step_eq_ldiv`, `primeAbove_eq`: the loop's operator is wave 2's least divisor
    `ldiv`, and `primeAbove B` is wave 2's Euclid prime `ldiv (B! + 1)`.
  * `stepIdx`: each new prime has its index in the enumeration as data, `nthPrime (stepIdx S) = p`;
    `euclid_idx`: the first seven turns land at indices `2, 15, 5, 13, 3, 1, 0`.
  * `stageGraph`: a stage as a factor graph, `eval (stageGraph S) = ∏ S`.
  * `stageGraph_extend`: a turn of the loop multiplies the graph by the single new coordinate,
    so **`stepCert S = extendBy (stageGraph S) (single i 1)`** is a `CertifiedExtension` of graphs
    whose target is the next stage's graph (`stepCert_after`);
  * `fresh_coord`: that coordinate was **zero** before the turn: the loop extends the graph in a
    direction it did not have.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.EuclidLoop
import TDLean.Factor.Evaluation

namespace TDLean.Factor.EuclidLoop

open TDLean.Factor (ldiv ldiv_spec bfind_least nthPrime)

/-- **The loop's primes are mathlib's primes.** -/
theorem isPrime_iff (p : Nat) : IsPrime p ↔ p.Prime := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hd => ?_⟩
    rcases h m hd with e | e
    · exact e
    · omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge d p with hlt | hge
    · exact .inl (h d hlt hd)
    · exact .inr (by omega)

/-- The least factor is unique. -/
theorem least_unique {n r r' : Nat} (h : LeastFactor n r) (h' : LeastFactor n r') : r = r' := by
  rcases Nat.lt_trichotomy r r' with hlt | e | hgt
  · exact absurd h.2.1 (h'.2.2 r h.1 hlt)
  · exact e
  · exact absurd h'.2.1 (h.2.2 r' h'.1 hgt)

/-- Wave 2's `ldiv` is a least factor. -/
theorem ldiv_least {N : Nat} (hN : 2 ≤ N) : LeastFactor N (ldiv N) := by
  obtain ⟨hd, h2, _⟩ := ldiv_spec hN
  refine ⟨h2, Nat.dvd_of_mod_eq_zero hd, fun j hj hjl hjd => ?_⟩
  have := bfind_least (fun d => N % d == 0) (N - 2) 2 j hj hjl
  simp only [beq_eq_false_iff_ne, ne_eq] at this
  exact this (Nat.mod_eq_zero_of_dvd hjd)

/-- **The loop's search is wave 2's least divisor.** -/
theorem lf_eq_ldiv {N : Nat} (hN : 2 ≤ N) : lf N = ldiv N :=
  least_unique (lf_spec hN) (ldiv_least hN)

theorem step_eq_ldiv (S : Stage) : step S.primes = ldiv (prod S.primes + 1) :=
  lf_eq_ldiv (two_le_succ_prod S.prime)

theorem fact_eq : ∀ B, fact B = B.factorial
  | 0 => rfl
  | B + 1 => by rw [Nat.factorial_succ, ← fact_eq B]; rfl

/-- **`primeAbove` is wave 2's Euclid prime** `ldiv (B! + 1)` (`exists_prime_gt`). -/
theorem primeAbove_eq (B : Nat) : primeAbove B = ldiv (B.factorial + 1) := by
  rw [← fact_eq]; exact lf_eq_ldiv (Nat.succ_le_succ (fact_pos B))

/-! ### Indices in the enumeration -/

/-- The index of the new prime in `nthPrime`. -/
def stepIdx (S : Stage) : Nat := FactorGraph.primeIdx (stepExt S).p

theorem stepIdx_spec (S : Stage) : nthPrime (stepIdx S) = (stepExt S).p :=
  FactorGraph.primeIdx_spec ((isPrime_iff _).mp (stepExt S).prime)

/-- The first seven turns, as indices:
`2 = p₀, 3 = p₁, 7 = p₃, 43 = p₁₃, 13 = p₅, 53 = p₁₅, 5 = p₂`. -/
theorem euclid_idx : (euclid 7).map FactorGraph.primeIdx = [2, 15, 5, 13, 3, 1, 0] := by decide

/-! ### Stages as factor graphs -/

/-- **A stage as a factor graph**: the graph of its product. -/
def stageGraph (s : List Nat) : FactorGraph := FactorGraph.ofNat (prod s)

theorem eval_stageGraph (S : Stage) : FactorGraph.eval (stageGraph S.primes) = prod S.primes :=
  FactorGraph.eval_ofNat _ (prod_pos _ S.prime)

/-- **One turn of the loop on graphs**: multiply by the single new coordinate. -/
theorem stageGraph_extend (S : Stage) (E : PrimeExt S.primes) :
    stageGraph (S.extend E).primes =
      stageGraph S.primes * FactorGraph.single (FactorGraph.primeIdx E.p) 1 := by
  apply FactorGraph.eval_injective
  rw [FactorGraph.eval_mul, FactorGraph.eval_single_one,
    FactorGraph.primeIdx_spec ((isPrime_iff _).mp E.prime), eval_stageGraph,
    eval_stageGraph, prod_extend]

/-- **The loop's turn as a certified extension of graphs.** -/
def stepCert (S : Stage) : FactorGraph.CertifiedExtension :=
  FactorGraph.extendBy (stageGraph S.primes) (FactorGraph.single (stepIdx S) 1)

theorem stepCert_before (S : Stage) : (stepCert S).before = stageGraph S.primes := rfl

theorem stepCert_after (S : Stage) :
    (stepCert S).after = stageGraph (S.extend (stepExt S)).primes :=
  (stageGraph_extend S (stepExt S)).symm

/-- **The new coordinate was empty**: before the turn, the stage graph has exponent `0` at the
new prime's index -- the extension goes in a new direction. -/
theorem fresh_coord (S : Stage) (E : PrimeExt S.primes) :
    FactorGraph.exp (stageGraph S.primes) (FactorGraph.primeIdx E.p) = 0 := by
  have hp := (isPrime_iff _).mp E.prime
  by_cases h0 : FactorGraph.exp (stageGraph S.primes) (FactorGraph.primeIdx E.p) = 0
  · exact h0
  · exfalso
    have hext : FactorGraph.Extends (FactorGraph.single (FactorGraph.primeIdx E.p) 1)
        (stageGraph S.primes) := fun j => by
      rw [FactorGraph.exp_single]
      split
      · subst_vars; omega
      · exact Nat.zero_le _
    have hd := (FactorGraph.extends_iff_dvd_eval _ _).mp hext
    rw [FactorGraph.eval_single_one, FactorGraph.primeIdx_spec hp, eval_stageGraph] at hd
    exact not_dvd_succ E.prime.1 hd E.witness

end TDLean.Factor.EuclidLoop
