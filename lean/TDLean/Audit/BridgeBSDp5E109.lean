import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E109b

/-!
# BSD (rank part) for `E₁₀₉ : y² = x³ − 11881x` (rank 1), unconditionally (classical)

**`BSD_E109 : ∃ W, IsMinimalModel W (Ep 109) ∧ BSDAt W (Ep 109)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-1764/25)`, `87234/125)`, `Λ₁₀₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₀₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD109_cert`, from `Re Λ₁₀₉′(1) = 2 Re I′(1) ≥ 40`, `Millennium/BSDp5Gen4`, `BSDp5E109a`, `BSDp5E109b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_109 : IsPrime 109 := Nat.prime_def.mp (by decide)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 11881x`** (rank part, the Clay
statement, at the curve `E₁₀₉` of rank 1). -/
theorem BSD_E109 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 109) ∧ BSDAt W (Ep 109) :=
  BSD_Ep5_of_point_deriv isPrime_109 (by decide) (x := -1764 / 25) (y := 87234 / 125)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD109_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E109' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E109
