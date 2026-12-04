import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E397b

/-!
# BSD (rank part) for `E₃₉₇ : y² = x³ − 157609x` (rank 1), unconditionally (classical)

**`BSD_E397 : ∃ W, IsMinimalModel W (Ep 397) ∧ BSDAt W (Ep 397)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(1874098992448225/4280901693156)`, `34193911062595777214615/8857331153797331304)`, `Λ₃₉₇(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₃₉₇′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD397_cert`, from `Re Λ₃₉₇′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E397a0`, `BSDp5E397a1`, `BSDp5E397a2`, `BSDp5E397a3`, `BSDp5E397a4`, `BSDp5E397a`, `BSDp5E397b0`, `BSDp5E397b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_397 : IsPrime 397 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 157609x`** (rank part, the Clay
statement, at the curve `E₃₉₇` of rank 1). -/
theorem BSD_E397 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 397) ∧ BSDAt W (Ep 397) :=
  BSD_Ep5_of_point_deriv isPrime_397 (by decide) (x := 1874098992448225 / 4280901693156) (y := 34193911062595777214615 / 8857331153797331304)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD397_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E397' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E397
