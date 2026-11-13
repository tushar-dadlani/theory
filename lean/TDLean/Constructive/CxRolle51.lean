/-
  TDLean.Constructive.CxRolle51 -- **Rolle on the concrete sample below height 51.5** (W767).

  The sample `Cx.sample51` of W766 (forty signed heights `±14, …, ±50`, `V = 20`) is fed to the Rolle link of
  `CxXiRolle`.

  * `Cx.rolle51`: the derivative sample is a certified sample of `Ξ′` on `[−50, 50]`, with strict signs of
    margin `1/(dK+1)`, `dK = 8·50·(10²¹+1)` (`Cx.rolle51_dK`).
  * `Cx.rolle51_len`: it has **20 points**; `Cx.rolle51_V`: its signs have **19 sign changes**.
  * `Cx.rolle51_zeros`, `Cx.rolle51_zeros_len`: for every `k`, **19 rationals** in `[−50, 50]`, increasing,
    with `|Ξ′| ≤ 1/(k+1)`.
  * The upper half `Cx.sample51_up` (`V = 10`): 10 points, 9 sign changes (`Cx.rolle51_up_len`,
    `Cx.rolle51_up_V`).

  The counts are proved from `V = 20` by the general theorem; the Rolle points themselves are never computed
  (the search behind them runs over a grid of astronomically many points). Nothing here counts the zeros of
  `ξ′` or bounds the sign changes of `Ξ′` from above: 19 is a lower bound for the sign changes of `Ξ′` on
  `[−50, 50]`, the one Rolle's theorem gives. Nothing new about the zeros of `ζ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiRolle
import TDLean.Constructive.CxSignSample51

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V)

namespace Cx

theorem rolle51_T : sample51.T = 50 := rfl

theorem rolle51_dK : sample51.dK = 8 * 50 * (mXi + 1) := rfl

/-- **The derivative sample of `sample51` is a certified sample of `Ξ′`.** -/
theorem rolle51 : DWf sample51.dK sample51.T sample51.dpts := sample51.rolle

/-- **It has 20 points.** -/
theorem rolle51_len : sample51.dpts.length = 20 := by
  rw [SSample.rolle_len, sample51_V]

/-- **Its signs change 19 times.** -/
theorem rolle51_V : SV.V sample51.dsigns = 19 := by
  rw [SSample.rolle_V, sample51_V]

/-- **Approximate critical points of `Ξ` on `[−50, 50]`**, for every accuracy. -/
theorem rolle51_zeros (k : Nat) : ZWf sample51.T k (sample51.zpts k) := sample51.rolle_zeros k

/-- **There are 19 of them.** -/
theorem rolle51_zeros_len (k : Nat) : (sample51.zpts k).length = 19 := by
  rw [SSample.rolle_zeros_len, sample51_V]

/-- The upper half: 10 points. -/
theorem rolle51_up_len : sample51_up.dpts.length = 10 := by
  rw [SSample.rolle_len, sample51_up_V]

/-- The upper half: 9 sign changes of the derivative sample. -/
theorem rolle51_up_V : SV.V sample51_up.dsigns = 9 := by
  rw [SSample.rolle_V, sample51_up_V]

end Cx

end TDLean.Constructive
