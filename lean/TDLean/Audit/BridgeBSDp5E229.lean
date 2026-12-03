import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E229b

/-!
# BSD (rank part) for `E₂₂₉ : y² = x³ − 52441x` (rank 1), unconditionally (classical)

**`BSD_E229 : ∃ W, IsMinimalModel W (Ep 229) ∧ BSDAt W (Ep 229)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-7574220900/3818374849)`, `76096859332689630/235948837044257)`, `Λ₂₂₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₂₂₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD229_cert`, from `Re Λ₂₂₉′(1) = 2 Re I′(1) ≥ 200`, `Millennium/BSDp5Gen4`, `BSDp5E229a`, `BSDp5E229b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_229 : IsPrime 229 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 52441x`** (rank part, the Clay
statement, at the curve `E₂₂₉` of rank 1). -/
theorem BSD_E229 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 229) ∧ BSDAt W (Ep 229) :=
  BSD_Ep5_of_point_deriv isPrime_229 (by decide) (x := -7574220900 / 3818374849) (y := 76096859332689630 / 235948837044257)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD229_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E229' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E229
