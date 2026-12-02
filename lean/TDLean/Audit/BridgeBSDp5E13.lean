import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5LOne4

/-!
# BSD (rank part) for `E₁₃ : y² = x³ − 169x` (conductor `5408`, rank 1), unconditionally (classical)

**`BSD_E13 : ∃ W, IsMinimalModel W (Ep 13) ∧ BSDAt W (Ep 13)`**. The bridge
`BridgeBSDp5.BSD_E13_of_deriv` (rank `1` from the point `(−36/25, 1938/125)`, `Λ₁₃(1) = 0` from the
root number `−1`) takes the certificate `Re Λ₁₃′(1) ≥ 1/(k+1)`; the choice-free tower supplies it with
`k = 0` (`MCx.LamPD13_cert`, from `Re Λ₁₃′(1) = 2 Re I′(1) ≥ 16`, `Millennium/BSDp5LOne2`–`4`).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − 169x`** (rank part, the Clay
statement, at the curve `E₁₃` of rank 1). -/
theorem BSD_E13 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 13) ∧ BSDAt W (Ep 13) :=
  BSD_E13_of_deriv (k := 0) MCx.LamPD13_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E13
