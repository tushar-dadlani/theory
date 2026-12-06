import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E317b

/-!
# BSD (rank part) for `E₃₁₇ : y² = x³ − 100489x` (rank 1), unconditionally (classical)

**`BSD_E317 : ∃ W, IsMinimalModel W (Ep 317) ∧ BSDAt W (Ep 317)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(875317231141814141235025/283607850589557281956)`, `-814601667274785492461200456864416945/4776143564916911009724447720104)`, `Λ₃₁₇(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₃₁₇′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD317_cert`, from `Re Λ₃₁₇′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E317a0`, `BSDp5E317a1`, `BSDp5E317a`, `BSDp5E317b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_317 : IsPrime 317 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 100489x`** (rank part, the Clay
statement, at the curve `E₃₁₇` of rank 1). -/
theorem BSD_E317 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 317) ∧ BSDAt W (Ep 317) :=
  BSD_Ep5_of_point_deriv isPrime_317 (by decide) (x := 875317231141814141235025 / 283607850589557281956) (y := -814601667274785492461200456864416945 / 4776143564916911009724447720104)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD317_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E317' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E317
