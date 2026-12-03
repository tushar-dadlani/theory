import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E61b

/-!
# BSD (rank part) for `E₆₁ : y² = x³ − 3721x` (rank 1), unconditionally (classical)

**`BSD_E61 : ∃ W, IsMinimalModel W (Ep 61) ∧ BSDAt W (Ep 61)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-10227204/198025)`, `20556753594/88121125)`, `Λ₆₁(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₆₁′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD61_cert`, from `Re Λ₆₁′(1) = 2 Re I′(1) ≥ 20`, `Millennium/BSDp5Gen3`, `BSDp5E61a`, `BSDp5E61b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_61 : IsPrime 61 := Nat.prime_def.mp (by decide)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 3721x`** (rank part, the Clay
statement, at the curve `E₆₁` of rank 1). -/
theorem BSD_E61 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 61) ∧ BSDAt W (Ep 61) :=
  BSD_Ep5_of_point_deriv isPrime_61 (by decide) (x := -10227204 / 198025) (y := 20556753594 / 88121125)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD61_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E61
