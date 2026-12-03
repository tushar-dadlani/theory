import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E197b

/-!
# BSD (rank part) for `E₁₉₇ : y² = x³ − 38809x` (rank 1), unconditionally (classical)

**`BSD_E197 : ∃ W, IsMinimalModel W (Ep 197) ∧ BSDAt W (Ep 197)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(392290477717831225/103880003159716)`, `-245369125615489159282350885/1058760989724312068264)`, `Λ₁₉₇(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₉₇′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD197_cert`, from `Re Λ₁₉₇′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E197a`, `BSDp5E197b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_197 : IsPrime 197 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 38809x`** (rank part, the Clay
statement, at the curve `E₁₉₇` of rank 1). -/
theorem BSD_E197 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 197) ∧ BSDAt W (Ep 197) :=
  BSD_Ep5_of_point_deriv isPrime_197 (by decide) (x := 392290477717831225 / 103880003159716) (y := -245369125615489159282350885 / 1058760989724312068264)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD197_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E197' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E197
