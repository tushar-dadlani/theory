import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E149b

/-!
# BSD (rank part) for `E₁₄₉ : y² = x³ − 22201x` (rank 1), unconditionally (classical)

**`BSD_E149 : ∃ W, IsMinimalModel W (Ep 149) ∧ BSDAt W (Ep 149)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-56644/625)`, `17592246/15625)`, `Λ₁₄₉(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₄₉′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD149_cert`, from `Re Λ₁₄₉′(1) = 2 Re I′(1) ≥ 80`, `Millennium/BSDp5Gen4`, `BSDp5E149a`, `BSDp5E149b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_149 : IsPrime 149 := Nat.prime_def.mp (by decide)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 22201x`** (rank part, the Clay
statement, at the curve `E₁₄₉` of rank 1). -/
theorem BSD_E149 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 149) ∧ BSDAt W (Ep 149) :=
  BSD_Ep5_of_point_deriv isPrime_149 (by decide) (x := -56644 / 625) (y := 17592246 / 15625)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD149_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E149' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E149
