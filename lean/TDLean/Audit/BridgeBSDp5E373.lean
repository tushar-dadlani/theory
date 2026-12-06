import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E373b

/-!
# BSD (rank part) for `E₃₇₃ : y² = x³ − 139129x` (rank 1), unconditionally (classical)

**`BSD_E373 : ∃ W, IsMinimalModel W (Ep 373) ∧ BSDAt W (Ep 373)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(943092350702245722995837376456551379234025/268218643743370556175474368869395176964)`, `-910696811032838378731097698122876582832891107799042901982923245/4392719209147493606743426946445054750499354843240462968312)`, `Λ₃₇₃(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₃₇₃′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD373_cert`, from `Re Λ₃₇₃′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E373a0`, `BSDp5E373a1`, `BSDp5E373a2`, `BSDp5E373a`, `BSDp5E373b0`, `BSDp5E373b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_373 : IsPrime 373 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 139129x`** (rank part, the Clay
statement, at the curve `E₃₇₃` of rank 1). -/
theorem BSD_E373 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 373) ∧ BSDAt W (Ep 373) :=
  BSD_Ep5_of_point_deriv isPrime_373 (by decide) (x := 943092350702245722995837376456551379234025 / 268218643743370556175474368869395176964) (y := -910696811032838378731097698122876582832891107799042901982923245 / 4392719209147493606743426946445054750499354843240462968312)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD373_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E373' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E373
