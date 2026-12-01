/-
  TDLean.Audit.BridgeBSDnTheta -- **BSD (rank part) for `E_{pq} : y² = x³ − (pq)²x`, conditional only on
  `Λ_{pq}(1)` apart from `0`** (classical): `BridgeBSDnL.BSD_Epq_of_theta` with the theta transformation
  discharged by the choice-free `MCx.ThetaFEPQ_holds` (`BSDnTheta3`).

  What remains for an unconditional statement is Birch's formula for `pq` (`Apart0 (Λ_{pq}(1))` from
  `KN.SN p q ≠ 0`).
-/
import TDLean.Audit.BridgeBSDnL
import TDLean.Millennium.BSDnTheta3

namespace TDLean.Audit.BridgeBSDnTheta

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **BSD (rank part) for `y² = x³ − (pq)²x`**, `p ≠ q` primes `≡ 3 (mod 8)`, given `Λ_{pq}(1)` apart
from `0`. -/
theorem BSD_Epq_of_apart (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) (a : Cx.Apart0 (MCx.LamPQ p q (by omega) MCx.oneB)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (TDLean.Audit.BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (TDLean.Audit.BridgeBSDpRank.Ep (p * q)) :=
  BridgeBSDnL.BSD_Epq_of_theta p q hp hq hp8 hq8 hpq (MCx.ThetaFEPQ_holds hp hq hp8 hq8 hpq) a

/-- `F_{pq} = BSD.L (CF.Wp (p * q))` on `Re s > 3/2`, unconditionally. -/
theorem FPQ_eq_L' {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) {s : ℂ} (hs : 3 / 2 < s.re) :
    BridgeBSDnL.FPQ (q := q) (p := p) (by omega) s = L (CF.Wp (p * q)) s :=
  BridgeBSDnL.FPQ_eq_L hp hq (by omega) (by omega) (MCx.ThetaFEPQ_holds hp hq hp8 hq8 hpq) hs

end TDLean.Audit.BridgeBSDnTheta

/-- info: 'TDLean.Audit.BridgeBSDnTheta.BSD_Epq_of_apart' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnTheta.BSD_Epq_of_apart

/-- info: 'TDLean.Audit.BridgeBSDnTheta.FPQ_eq_L'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnTheta.FPQ_eq_L'
