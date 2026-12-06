import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E421b

/-!
# BSD (rank part) for `E₄₂₁ : y² = x³ − 177241x` (rank 1), unconditionally (classical)

**`BSD_E421 : ∃ W, IsMinimalModel W (Ep 421) ∧ BSDAt W (Ep 421)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(190531197037391784025/36031587602493924)`, `2621611517193799111787005901035/6839511706978059559396968)`, `Λ₄₂₁(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₄₂₁′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD421_cert`, from `Re Λ₄₂₁′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E421a0`, `BSDp5E421a1`, `BSDp5E421a2`, `BSDp5E421a3`, `BSDp5E421a4`, `BSDp5E421a`, `BSDp5E421b0`, `BSDp5E421b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_421 : IsPrime 421 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 177241x`** (rank part, the Clay
statement, at the curve `E₄₂₁` of rank 1). -/
theorem BSD_E421 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 421) ∧ BSDAt W (Ep 421) :=
  BSD_Ep5_of_point_deriv isPrime_421 (by decide) (x := 190531197037391784025 / 36031587602493924) (y := 2621611517193799111787005901035 / 6839511706978059559396968)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD421_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E421' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E421
