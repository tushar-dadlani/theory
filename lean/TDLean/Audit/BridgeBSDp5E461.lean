import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E461b

/-!
# BSD (rank part) for `E₄₆₁ : y² = x³ − 212521x` (rank 1), unconditionally (classical)

**`BSD_E461 : ∃ W, IsMinimalModel W (Ep 461) ∧ BSDAt W (Ep 461)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(23383888340783838524780914561/36304957961648911912322500)`, `-2497262066718327562426953627844797294228441/218750425934419666026895625000495875000)`, `Λ₄₆₁(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₄₆₁′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD461_cert`, from `Re Λ₄₆₁′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E461a0`, `BSDp5E461a1`, `BSDp5E461a2`, `BSDp5E461a3`, `BSDp5E461a4`, `BSDp5E461a`, `BSDp5E461b0`, `BSDp5E461b1`, `BSDp5E461b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_461 : IsPrime 461 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 212521x`** (rank part, the Clay
statement, at the curve `E₄₆₁` of rank 1). -/
theorem BSD_E461 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 461) ∧ BSDAt W (Ep 461) :=
  BSD_Ep5_of_point_deriv isPrime_461 (by decide) (x := 23383888340783838524780914561 / 36304957961648911912322500) (y := -2497262066718327562426953627844797294228441 / 218750425934419666026895625000495875000)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD461_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E461' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E461
