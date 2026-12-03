import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E173b

/-!
# BSD (rank part) for `E₁₇₃ : y² = x³ − 29929x` (rank 1), unconditionally (classical)

**`BSD_E173 : ∃ W, IsMinimalModel W (Ep 173) ∧ BSDAt W (Ep 173)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(416003412059112065853025/2367961190733987384484)`, `46687820446894806279392927859092055/115229020574986713812378417067352)`, `Λ₁₇₃(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₇₃′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD173_cert`, from `Re Λ₁₇₃′(1) = 2 Re I′(1) ≥ 200`, `Millennium/BSDp5Gen4`, `BSDp5E173a`, `BSDp5E173b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_173 : IsPrime 173 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 29929x`** (rank part, the Clay
statement, at the curve `E₁₇₃` of rank 1). -/
theorem BSD_E173 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 173) ∧ BSDAt W (Ep 173) :=
  BSD_Ep5_of_point_deriv isPrime_173 (by decide) (x := 416003412059112065853025 / 2367961190733987384484) (y := 46687820446894806279392927859092055 / 115229020574986713812378417067352)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD173_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E173' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E173
