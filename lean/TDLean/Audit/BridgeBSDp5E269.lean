import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E269b

/-!
# BSD (rank part) for `E₂₆₉ : y² = x³ − 72361x` (rank 1), unconditionally (classical)

**`BSD_E269 : ∃ W, IsMinimalModel W (Ep 269) ∧ BSDAt W (Ep 269)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(530914050619476787016430625/6841040196454710370084)`, `-12233020956260336245904673619625855390025/565826408759522099572905249937448)`, `Λ₂₆₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₂₆₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD269_cert`, from `Re Λ₂₆₉′(1) = 2 Re I′(1) ≥ 200`, `Millennium/BSDp5Gen4`, `BSDp5E269a`, `BSDp5E269b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_269 : IsPrime 269 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 72361x`** (rank part, the Clay
statement, at the curve `E₂₆₉` of rank 1). -/
theorem BSD_E269 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 269) ∧ BSDAt W (Ep 269) :=
  BSD_Ep5_of_point_deriv isPrime_269 (by decide) (x := 530914050619476787016430625 / 6841040196454710370084) (y := -12233020956260336245904673619625855390025 / 565826408759522099572905249937448)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD269_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E269' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E269
