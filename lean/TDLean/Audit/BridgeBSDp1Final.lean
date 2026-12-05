/-
  TDLean.Audit.BridgeBSDp1Final -- **BSD (rank part) for `E_p : y² = x³ − p²x` at the primes
  `p ≡ 1 (mod 8)` with `(−4)^{(p−1)/8} ≢ 1 (mod p)`, given `S_p ≠ 0`** (classical).

  * **`BSD_Ep1_of_S`**: `∀ p, IsPrime p → p % 8 = 1 → P1.Zhao p → K41.S p ≠ (0, 0) →
    ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`. Inputs: `rank (Ep p)(ℚ) = 0`
    (`BridgeBSDp1Rank.Ep1_rank`, the second descent), the root number `rootNP p = 1`
    (`V2.rootNP_p1`), `Λ_p(1)` apart from `0` from Birch's formula (`MCx.LamP_one_apart`), the
    generic bridge `BridgeBSDpL.BSDAt_Wp_of_apart` and the minimal model `Wp_minimal`.
  * **`BSD_Ep1_of_C1`**: the same with `S_p ≠ 0` replaced by conjecture C1 and
    `h(−4p) ≡ 4 (mod 8)` (`V2.S_ne_of_C1`).
  * `BSD_Ep1_of_C1_lt20000`: for `p < 20000`, `h(−4p) ≡ 4 (mod 8)` from `p ≠ x² + 32y²` by the
    kernel check `ClassNo.bc_lt_20000`; the hypotheses left are C1 and the two (equivalent, by
    Barrucand–Cohn) forms `Zhao p` and `p ≠ x² + 32y²` of the quartic condition.
  * `BSD_Ep17`: `p = 17`, unconditional (`S_17 ≠ 0` by kernel evaluation).

  What is open for the family: a uniform `S_p ≠ 0` (C1, or Zhao's theorem formalised).
-/
import TDLean.Audit.BridgeBSDp1Rank
import TDLean.Audit.BridgeBSDpL
import TDLean.Millennium.BSDpV2Chain

namespace TDLean.Audit.BridgeBSDp1Final

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDpL TDLean.Audit.BridgeBSDp1Rank
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **BSD (rank part) for `y² = x³ − p²x`, uniformly over the primes `p ≡ 1 (mod 8)` with
`(−4)^{(p−1)/8} ≢ 1 (mod p)` and `S_p ≠ 0`.** -/
theorem BSD_Ep1_of_S (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (hS : K41.S p ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  ⟨CF.Wp p, Wp_minimal hp (by omega),
    BSDAt_Wp_of_apart hp (V2.three_le1 hp h8) (Ep1_rank hp h8 hQ)
      (MCx.LamP_one_apart hp (V2.three_le1 hp h8) (V2.rootNP_p1 hp h8) hS)⟩

/-- **BSD for `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, `Zhao p`, from C1 and `h(−4p) ≡ 4 (mod 8)`.** -/
theorem BSD_Ep1_of_C1 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p) (hC : V2.C1 p)
    (hBC : TDLean.Millennium.ClassNo.classNo (4 * p) % 8 = 4) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 hQ (V2.S_ne_of_C1 hC hBC)

/-- **BSD for `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, `p < 20000`, `p ≠ x² + 32y²`, from C1** (with the
quartic condition in the form `Zhao p` as well). -/
theorem BSD_Ep1_of_C1_lt20000 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hQ : P1.Zhao p) (hC : V2.C1 p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_C1 p hp h8 hQ hC (TDLean.Millennium.ClassNo.bc_lt_20000 hp h8 hlt hne)

theorem S17_ne : K41.S 17 ≠ (0, 0) := by decide +kernel

/-- **BSD (rank part) for `y² = x³ − 289x`**: rank `0` (second descent) and `L(E, 1) ≠ 0`. -/
theorem BSD_Ep17 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 17) ∧ BSDAt W (Ep 17) :=
  BSD_Ep1_of_S 17 P1.isPrime17 (by decide) P1.zhao_17 S17_ne

end TDLean.Audit.BridgeBSDp1Final

/-- info: 'TDLean.Audit.BridgeBSDp1Final.BSD_Ep1_of_S' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Final.BSD_Ep1_of_S

/-- info: 'TDLean.Audit.BridgeBSDp1Final.BSD_Ep1_of_C1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Final.BSD_Ep1_of_C1

/-- info: 'TDLean.Audit.BridgeBSDp1Final.BSD_Ep1_of_C1_lt20000' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Final.BSD_Ep1_of_C1_lt20000

/-- info: 'TDLean.Audit.BridgeBSDp1Final.S17_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Final.S17_ne

/-- info: 'TDLean.Audit.BridgeBSDp1Final.BSD_Ep17' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Final.BSD_Ep17
