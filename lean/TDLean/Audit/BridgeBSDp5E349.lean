import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E349b

/-!
# BSD (rank part) for `E₃₄₉ : y² = x³ − 121801x` (rank 1), unconditionally (classical)

**`BSD_E349 : ∃ W, IsMinimalModel W (Ep 349) ∧ BSDAt W (Ep 349)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(6765705603409/12934512900)`, `13108410776581925327/1471042152117000)`, `Λ₃₄₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₃₄₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD349_cert`, from `Re Λ₃₄₉′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E349a0`, `BSDp5E349a1`, `BSDp5E349a2`, `BSDp5E349a3`, `BSDp5E349a`, `BSDp5E349b0`, `BSDp5E349b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_349 : IsPrime 349 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 121801x`** (rank part, the Clay
statement, at the curve `E₃₄₉` of rank 1). -/
theorem BSD_E349 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 349) ∧ BSDAt W (Ep 349) :=
  BSD_Ep5_of_point_deriv isPrime_349 (by decide) (x := 6765705603409 / 12934512900) (y := 13108410776581925327 / 1471042152117000)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD349_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E349' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E349
