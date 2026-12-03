import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E181b

/-!
# BSD (rank part) for `E₁₈₁ : y² = x³ − 32761x` (rank 1), unconditionally (classical)

**`BSD_E181 : ∃ W, IsMinimalModel W (Ep 181) ∧ BSDAt W (Ep 181)`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `(-1221502500/16982641)`, `98584619083950/69985463561)`, `Λ₁₈₁(1) = 0`
from the root number `−1`) takes the certificate `Re Λ₁₈₁′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD181_cert`, from `Re Λ₁₈₁′(1) = 2 Re I′(1) ≥ 100`, `Millennium/BSDp5Gen4`, `BSDp5E181a`, `BSDp5E181b`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_181 : IsPrime 181 := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 32761x`** (rank part, the Clay
statement, at the curve `E₁₈₁` of rank 1). -/
theorem BSD_E181 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 181) ∧ BSDAt W (Ep 181) :=
  BSD_Ep5_of_point_deriv isPrime_181 (by decide) (x := -1221502500 / 16982641) (y := 98584619083950 / 69985463561)
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD181_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E181' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E181
