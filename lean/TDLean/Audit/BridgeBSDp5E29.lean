import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E29b

/-!
# BSD (rank part) for `E₂₉ : y² = x³ − 841x` (rank 1), unconditionally (classical)

**`BSD_E29 : ∃ W, IsMinimalModel W (Ep 29) ∧ BSDAt W (Ep 29)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(−4900/13², 6930/13³)`, `Λ₂₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₂₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD29_cert`, from `Re Λ₂₉′(1) = 2 Re I′(1) ≥ 14`, `Millennium/BSDp5Gen1`,
`BSDp5E29a`, `BSDp5E29b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 841x`** (rank part, the Clay
statement, at the curve `E₂₉` of rank 1). -/
theorem BSD_E29 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 29) ∧ BSDAt W (Ep 29) :=
  BSD_Ep5_of_point_deriv isPrime_29 (by decide) (x := -4900 / 169) (y := 6930 / 2197) (by norm_num)
    (by norm_num) (k := 0) MCx.LamPD29_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E29
