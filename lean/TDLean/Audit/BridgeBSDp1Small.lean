/-
  TDLean.Audit.BridgeBSDp1Small -- **BSD (rank part) for `E_p : y² = x³ − p²x`, `p ≡ 1 (mod 8)`,
  small `p`** (classical).

  * `BSD_Ep1_of_C1_lt20000'`: `BridgeBSDp1Final.BSD_Ep1_of_C1_lt20000` with only one form of the
    quartic condition, `p ≠ x² + 32y²`: the other, `Zhao p`, follows by the kernel-checked
    Barrucand–Cohn equivalence `ZC.zhao_iff_lt20000`. `BSD_Ep1_of_C1_lt20000Q`: the same from
    `Zhao p`. The only remaining hypothesis is conjecture C1 at `p`.
  * **`BSD_Ep1_lt5000`**: unconditional for every prime `p ≡ 1 (mod 8)`, `p < 5000`,
    `p ≠ x² + 32y²` (the 80 primes of `ZC.zhaoL5000`), from `BSD_Ep1_of_S` and the kernel
    evaluations `ZC.S_ne_lt5000` of Birch's sum. `BSD_Ep1_lt5000Q`: the same with `Zhao p`.
-/
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Millennium.BSDp1SmallSAll

namespace TDLean.Audit.BridgeBSDp1Small

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDpL TDLean.Audit.BridgeBSDp1Rank TDLean.Audit.BridgeBSDp1Final
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **BSD for `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, `p < 20000`, `p ≠ x² + 32y²`, from C1.** -/
theorem BSD_Ep1_of_C1_lt20000' (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hC : V2.C1 p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_C1_lt20000 p hp h8 hlt hne (ZC.zhao_of_ne_lt20000 hp h8 hlt hne) hC

/-- **BSD for `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, `p < 20000`, `Zhao p`, from C1.** -/
theorem BSD_Ep1_of_C1_lt20000Q (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hQ : P1.Zhao p) (hC : V2.C1 p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_C1_lt20000 p hp h8 hlt (ZC.ne_of_zhao_lt20000 hp h8 hlt hQ) hQ hC

/-- **BSD (rank part) for `y² = x³ − p²x`, unconditionally, at every prime `p ≡ 1 (mod 8)` with
`(−4)^{(p−1)/8} ≢ 1 (mod p)` below `5000`** (80 primes). -/
theorem BSD_Ep1_lt5000Q (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 5000)
    (hQ : P1.Zhao p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 hQ (ZC.S_ne_lt5000 hlt hp h8 hQ)

/-- **BSD (rank part) for `y² = x³ − p²x`, unconditionally, at every prime `p ≡ 1 (mod 8)`,
`p < 5000`, that is not `x² + 32y²`** (80 primes). -/
theorem BSD_Ep1_lt5000 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 5000)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_lt5000Q p hp h8 hlt (ZC.zhao_of_ne_lt20000 hp h8 (by omega) hne)

end TDLean.Audit.BridgeBSDp1Small

/-- info: 'TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_of_C1_lt20000'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_of_C1_lt20000'

/-- info: 'TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_of_C1_lt20000Q' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_of_C1_lt20000Q

/-- info: 'TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_lt5000Q' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_lt5000Q

/-- info: 'TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_lt5000' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Small.BSD_Ep1_lt5000
