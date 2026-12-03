import sys
from fractions import Fraction as F
p=int(sys.argv[1]); xs=sys.argv[2]; ys=sys.argv[3]; files=sys.argv[4]; L=sys.argv[5]
x=F(xs); y=F(ys)
assert y*y==x**3-p*p*x and y!=0
import collections
class _D(dict):
    def __missing__(self,k): return "".join("₀₁₂₃₄₅₆₇₈₉"[int(c)] for c in str(k))
names=_D()
sub=names[p]
xl=f"-{-x.numerator} / {x.denominator}" if x<0 else f"{x.numerator} / {x.denominator}"
yl=f"-{-y.numerator} / {y.denominator}" if y<0 else f"{y.numerator} / {y.denominator}"
print(f"""import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5E{p}b

/-!
# BSD (rank part) for `E{sub} : y² = x³ − {p*p}x` (rank 1), unconditionally (classical)

**`BSD_E{p} : ∃ W, IsMinimalModel W (Ep {p}) ∧ BSDAt W (Ep {p})`**. The parametric bridge
`BridgeBSDp5.BSD_Ep5_of_point_deriv` (rank `1` from the point `({x})`, `{y})`, `Λ{sub}(1) = 0`
from the root number `−1`) takes the certificate `Re Λ{sub}′(1) ≥ 1/(k+1)`; the choice-free tower supplies
it with `k = 0` (`MCx.LamPD{p}_cert`, from `Re Λ{sub}′(1) = 2 Re I′(1) ≥ {L}`, {files}).
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime_{p} : IsPrime {p} := Nat.prime_def.mp (by decide +kernel)

/-- **The Birch and Swinnerton-Dyer conjecture holds for `y² = x³ − {p*p}x`** (rank part, the Clay
statement, at the curve `E{sub}` of rank 1). -/
theorem BSD_E{p} : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep {p}) ∧ BSDAt W (Ep {p}) :=
  BSD_Ep5_of_point_deriv isPrime_{p} (by decide) (x := {xl}) (y := {yl})
    (by norm_num) (by norm_num) (k := 0) MCx.LamPD{p}_cert

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E{p}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E{p}""")
