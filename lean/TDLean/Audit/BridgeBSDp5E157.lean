import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E157b

/-!
# BSD (rank part) for `E₁₅₇ : y² = x³ − 24649x` (rank 1), unconditionally (classical)

**`BSD_E157 : ∃ W, IsMinimalModel W (Ep 157) ∧ BSDAt W (Ep 157)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(x₀, y₀)` of `BSD_E157` coming from Zagier's
congruent triangle for `157`, numerators of 95 resp. 142 digits, `Λ₁₅₇(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₅₇′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD157_cert`, from `Re Λ₁₅₇′(1) = 2 Re I′(1) ≥ 200`, `Millennium/BSDp5Gen4`, `BSDp5E157a`, `BSDp5E157b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_157 : IsPrime 157 := Nat.prime_def.mp (by decide)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 24649x`** (rank part, the Clay
statement, at the curve `E₁₅₇` of rank 1). -/
theorem BSD_E157 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 157) ∧ BSDAt W (Ep 157) :=
  BSD_Ep5_of_point_deriv isPrime_157 (by decide) (x := 50356938758080675904478428415148993121355253942510969278703974330010718396658421418332558705681 / 317718665887162537529860429204893522122457849878951860106775096212089198787035991271029955600) (y := 1548616181298169880777451821254497592088286706140607667695490578911344370370316746742366964641682143788391459064022954920089150197174410844921 / 5663228636854371118584217137665519918311943556302945829335083838035718801382198151719030980697506677380001948051603225222113641246302296000)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD157_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E157' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E157
