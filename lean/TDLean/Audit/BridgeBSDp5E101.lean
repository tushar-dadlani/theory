import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E101b

/-!
# BSD (rank part) for `E₁₀₁ : y² = x³ − 10201x` (rank 1), unconditionally (classical)

**`BSD_E101 : ∃ W, IsMinimalModel W (Ep 101) ∧ BSDAt W (Ep 101)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-3975302500/442723681)`, `2808122994457950/9315348971921)`, `Λ₁₀₁(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₀₁′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD101_cert`, from `Re Λ₁₀₁′(1) = 2 Re I′(1) ≥ 10`, `Millennium/BSDp5Gen3`, `BSDp5E101a`, `BSDp5E101b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_101 : IsPrime 101 := Nat.prime_def.mp (by decide)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 10201x`** (rank part, the Clay
statement, at the curve `E₁₀₁` of rank 1). -/
theorem BSD_E101 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 101) ∧ BSDAt W (Ep 101) :=
  BSD_Ep5_of_point_deriv isPrime_101 (by decide) (x := -3975302500 / 442723681) (y := 2808122994457950 / 9315348971921)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD101_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E101
