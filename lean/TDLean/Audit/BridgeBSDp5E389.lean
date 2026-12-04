import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E389b

/-!
# BSD (rank part) for `E₃₈₉ : y² = x³ − 151321x` (rank 1), unconditionally (classical)

**`BSD_E389 : ∃ W, IsMinimalModel W (Ep 389) ∧ BSDAt W (Ep 389)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(32695365868561837276913005605625/5237316101673450088070309764)`, `186588349550340191306336046833106985074125305275/379020918943309235437522419215745276478088)`, `Λ₃₈₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₃₈₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD389_cert`, from `Re Λ₃₈₉′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E389a0`, `BSDp5E389a1`, `BSDp5E389a2`, `BSDp5E389a3`, `BSDp5E389a`, `BSDp5E389b0`, `BSDp5E389b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_389 : IsPrime 389 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 151321x`** (rank part, the Clay
statement, at the curve `E₃₈₉` of rank 1). -/
theorem BSD_E389 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 389) ∧ BSDAt W (Ep 389) :=
  BSD_Ep5_of_point_deriv isPrime_389 (by decide) (x := 32695365868561837276913005605625 / 5237316101673450088070309764) (y := 186588349550340191306336046833106985074125305275 / 379020918943309235437522419215745276478088)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD389_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E389' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E389
