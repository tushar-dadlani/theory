/-
  TDLean.Constructive.CxRSZero1000 -- **a zero of `ζ` on the critical line between heights `999.5` and `1000.5`**, from the
  two Riemann–Siegel certificates `Ξ(999.5) ≥ 0` (`CxRS9995`) and `Ξ(1000.5) ≤ 0` (`CxRS1000`) and the exact intermediate
  value theorem of `CxHardyFin.zero_between` (W593, Riemann–Siegel RS8). The zero is `γ ≈ 1000.0·`: the first zero of `ζ`
  certified at `O(√t log t)` cost rather than the `O(t² log t)` of the Euler–Maclaurin certificates.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRS1000
import TDLean.Constructive.CxRS9995
import TDLean.Constructive.CxHardyFin

namespace TDLean.Constructive

open Q

namespace Cx

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [999.5, 1000.5]`.** -/
theorem zeta_zero_9995_10005 :
    ∃ γ : R, R.Le (R.ofQ tCxRS9995) γ ∧ R.Le γ (R.ofQ tCxRS1000) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 1001) (by decide) (by decide) (Or.inr ⟨rsSignCxRS9995, rsSignCxRS1000⟩)

end Cx

end TDLean.Constructive
