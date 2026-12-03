import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E53b

/-!
# BSD (rank part) for `E₅₃ : y² = x³ − 2809x` (rank 1), unconditionally (classical)

**`BSD_E53 : ∃ W, IsMinimalModel W (Ep 53) ∧ BSDAt W (Ep 53)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-1158313156/35343025)`, `50101876246422/210114283625)`, `Λ₅₃(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₅₃′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD53_cert`, from `Re Λ₅₃′(1) = 2 Re I′(1) ≥ 40`, `Millennium/BSDp5Gen1`, `BSDp5E53a`, `BSDp5E53b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_53 : IsPrime 53 := Nat.prime_def.mp (by decide)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 2809x`** (rank part, the Clay
statement, at the curve `E₅₃` of rank 1). -/
theorem BSD_E53 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 53) ∧ BSDAt W (Ep 53) :=
  BSD_Ep5_of_point_deriv isPrime_53 (by decide) (x := -1158313156 / 35343025) (y := 50101876246422 / 210114283625)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD53_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E53
