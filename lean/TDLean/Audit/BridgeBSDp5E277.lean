import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E277b

/-!
# BSD (rank part) for `E₂₇₇ : y² = x³ − 76729x` (rank 1), unconditionally (classical)

**`BSD_E277 : ∃ W, IsMinimalModel W (Ep 277) ∧ BSDAt W (Ep 277)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(4150528688366460900818747842777225/1065773764946955463053657843204)`, `-266718873390067538455132692246492376966046988318365/1100265608382631062457397301590699020127449608)`, `Λ₂₇₇(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₂₇₇′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD277_cert`, from `Re Λ₂₇₇′(1) = 2 Re I′(1) ≥ 200`, `Millennium/BSDp5Gen4`, `BSDp5E277a`, `BSDp5E277b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_277 : IsPrime 277 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 76729x`** (rank part, the Clay
statement, at the curve `E₂₇₇` of rank 1). -/
theorem BSD_E277 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 277) ∧ BSDAt W (Ep 277) :=
  BSD_Ep5_of_point_deriv isPrime_277 (by decide) (x := 4150528688366460900818747842777225 / 1065773764946955463053657843204) (y := -266718873390067538455132692246492376966046988318365 / 1100265608382631062457397301590699020127449608)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD277_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E277' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E277
