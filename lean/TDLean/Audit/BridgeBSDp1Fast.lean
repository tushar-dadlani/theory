/-
  TDLean.Audit.BridgeBSDp1Fast -- **BSD (rank part) for `E_p : y² = x³ − p²x`, `p ≡ 1 (mod 8)`,
  `p < 20000`, unconditionally** (classical).

  * **`BSD_Ep1_lt20000`**: for every prime `p ≡ 1 (mod 8)`, `p < 20000`, `p ≠ x² + 32y²`
    (the 285 primes of `ZC.zhaoL5000` and `ZF.zhaoL20000F`), from `BSD_Ep1_of_S`, the
    Barrucand–Cohn equivalence `ZC.zhao_of_ne_lt20000` and the kernel evaluations
    `ZF.S_ne_lt20000` of Birch's sum (fast evaluator `BSDp1FastS`, blocks in
    `BSDp1FastS1`–`BSDp1FastS14`). `BSD_Ep1_lt20000Q`: the same with `Zhao p`.

  This removes conjecture C1 from `BridgeBSDp1Small.BSD_Ep1_of_C1_lt20000'` on its whole range.
-/
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Millennium.BSDp1FastSAll

namespace TDLean.Audit.BridgeBSDp1Fast

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDpL TDLean.Audit.BridgeBSDp1Rank TDLean.Audit.BridgeBSDp1Final
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **BSD (rank part) for `y² = x³ − p²x`, unconditionally, at every prime `p ≡ 1 (mod 8)` with
`(−4)^{(p−1)/8} ≢ 1 (mod p)` below `20000`** (285 primes). -/
theorem BSD_Ep1_lt20000Q (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hQ : P1.Zhao p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 hQ (ZF.S_ne_lt20000 hlt hp h8 hQ)

/-- **BSD (rank part) for `y² = x³ − p²x`, unconditionally, at every prime `p ≡ 1 (mod 8)`,
`p < 20000`, that is not `x² + 32y²`** (285 primes). -/
theorem BSD_Ep1_lt20000 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_lt20000Q p hp h8 hlt (ZC.zhao_of_ne_lt20000 hp h8 hlt hne)

end TDLean.Audit.BridgeBSDp1Fast

/-- info: 'TDLean.Audit.BridgeBSDp1Fast.BSD_Ep1_lt20000Q' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Fast.BSD_Ep1_lt20000Q

/-- info: 'TDLean.Audit.BridgeBSDp1Fast.BSD_Ep1_lt20000' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Fast.BSD_Ep1_lt20000
