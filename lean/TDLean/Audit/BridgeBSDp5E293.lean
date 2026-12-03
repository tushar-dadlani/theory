import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E293b

/-!
# BSD (rank part) for `E₂₉₃ : y² = x³ − 85849x` (rank 1), unconditionally (classical)

**`BSD_E293 : ∃ W, IsMinimalModel W (Ep 293) ∧ BSDAt W (Ep 293)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(4601653874431946349504756025/14764613336211576651809284)`, `106410256301508926619284002927264547871195/56732656112408966872835301710746728952)`, `Λ₂₉₃(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₂₉₃′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD293_cert`, from `Re Λ₂₉₃′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E293a0`, `BSDp5E293a`, `BSDp5E293b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_293 : IsPrime 293 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 85849x`** (rank part, the Clay
statement, at the curve `E₂₉₃` of rank 1). -/
theorem BSD_E293 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 293) ∧ BSDAt W (Ep 293) :=
  BSD_Ep5_of_point_deriv isPrime_293 (by decide) (x := 4601653874431946349504756025 / 14764613336211576651809284) (y := 106410256301508926619284002927264547871195 / 56732656112408966872835301710746728952)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD293_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E293' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E293
