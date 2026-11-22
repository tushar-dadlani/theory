/-
  TDLean.Constructive.CxBudMom -- **W1247: three moment conditions do not make the archimedean place positive on
  `PWL(1)`** (move 20, axis B, item C5).

  * **`Cx.buMomC`** `= (−680, 520, 1000, 0, −1000, −520, 680)`: the spline `f = Σ_j c_j·hat(4(x − j/4))` on `[−1/4, 7/4]`
    (support length 2, i.e. `PWL(1)` after centring at `3/4`);
  * **`Cx.buMomC_odd`**: `f` is odd about `3/4` (`c` reversed is `−c`), hence `∫f = 0` and `∫f·(x − 3/4)² = 0`;
    **`Cx.buMomC_mom`**: `Σ_j c_j (j − 3) = 0`, i.e. `∫f·(x − 3/4) dx = (1/16)·Σ_j c_j (j − 3) = 0`;
  * **`Cx.arch_mom_neg`**: `Re gwInf(budG 7 [buMomC] [y]) ≤ −260000·y²` for every real `y` — the archimedean part of
    Weil's form is negative at `f` (value `≈ -2.686e+05`, i.e. `≈ -0.141·π‖f‖²`; the converged odd value with
    `∫f·x = 0` is `≈ −0.213·π‖f‖²`). So the three moment conditions `∫f·xʲ = 0`, `j ≤ 2`, although as many as
    `ν_∅(PWL(1)) = 3` (W1244), do not give archimedean positivity.

  Unconditional; about the archimedean place alone. Not progress on RH; RH stays open. Nothing here uses
  `Classical.choice`.
-/
import TDLean.Constructive.CxBudNeg3

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-- The coefficient vector of the C5 test function. -/
def buMomC : List Int := [(-680), 520, 1000, 0, (-1000), (-520), 680]

/-- **Odd about the centre.** -/
theorem buMomC_odd : buMomC.reverse = buMomC.map (fun n => -n) := by decide

/-- **First moment about the centre vanishes**: `Σ_j c_j (j − 3) = 0`. -/
theorem buMomC_mom : ((List.range 7).zip buMomC).foldr (fun p s => p.2 * ((p.1 : Int) - 3) + s) 0 = 0 := by decide

abbrev budC5 : Q := qi 260000
def buNlC5 : List PureReal.Q := [(PureReal.Q.frac 75591922743655075 8796093022207)]
def buNhC5 : List PureReal.Q := [(PureReal.Q.frac 75591922768995625 8796093022207)]
def buKC5 : List (List PureReal.Z) := [[⟨8593806655463,0⟩]]
def buRhoC5 : List (List PureReal.Z) := [[⟨1442,0⟩]]
theorem buRC5 : bRowOK buD buDp 7 budLo budHi [buMomC] budC5 0 (List.range 1) buNlC5 buNhC5 = true := by decide +kernel
theorem buGC5 : PureReal.Ram.gramCert 1 1000000000 1442 8595 buKC5 buRhoC5 [buNlC5] [buNhC5] = true := by decide +kernel

/-- **The archimedean part is negative at the odd, moment-free `f`**: for every real `y`,
    `Re gwInf(budG 7 [buMomC] [y]) ≤ −260000·y²` (`budG 7 [buMomC] [y]` is the weight of `f ∗ f̃` for `y·f`). -/
theorem arch_mom_neg (y : R) : R.Le (gwInf (budG 7 [buMomC] [y])).re (-(R.ofQ budC5 * innerC [y] [y])) :=
  budNeg_of buD buDp 7 budLo budHi (fun l hl => budBox l (Nat.lt_of_lt_of_le hl (by decide))) [buMomC] budC5
    (LO := [buNlC5]) (HI := [buNhC5]) ⟨buRC5, trivial⟩ buGC5 [y] rfl

end Cx

end TDLean.Constructive
