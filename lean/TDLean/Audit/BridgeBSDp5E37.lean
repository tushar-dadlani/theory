import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E37b

/-!
# BSD (rank part) for `E₃₇ : y² = x³ − 1369x` (rank 1), unconditionally (classical)

**`BSD_E37 : ∃ W, IsMinimalModel W (Ep 37) ∧ BSDAt W (Ep 37)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(−1764/145², 32672766/145³)`, `Λ₃₇(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₃₇′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD37_cert`, from `Re Λ₃₇′(1) = 2 Re I′(1) ≥ 20`, `Millennium/BSDp5Gen1`,
`BSDp5E37a`, `BSDp5E37b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 1369x`** (rank part, the Clay
statement, at the curve `E₃₇` of rank 1). -/
theorem BSD_E37 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 37) ∧ BSDAt W (Ep 37) :=
  BSD_Ep5_of_point_deriv isPrime_37 (by decide) (x := -1764 / 21025) (y := 32672766 / 3048625) (by norm_num)
    (by norm_num) (k := 0) MCx.LamPD37_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E37
