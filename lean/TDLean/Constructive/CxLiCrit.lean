/-
  TDLean.Constructive.CxLiCrit -- **W1069: Li's criterion, `RH ⇔ ∀ n ≥ 1, λ_n ≥ 0`** (move 14, L3 + L4).

  **`Cx.rh_iff_li`**: the Riemann Hypothesis holds iff every Li coefficient `λ_n` (`n ≥ 1`) is nonnegative.
  The direction `⇐` is `Cx.li_rh` (W1050, no zeros or Hadamard product); `⇒` is `Cx.rh_li_nonneg` (W1068, the
  Gaussian-damped contour of W1056–W1067 with the parameters of `Cx.li_small`).

  This is a **reformulation**: it proves neither RH nor its negation, and RH stays open. Certified `λ_n > 0` for
  finitely many `n` (move 14, L2) do not imply RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiSmall
import TDLean.Constructive.CxLiRH

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Li's criterion**: `RH ⇔ ∀ n ≥ 1, λ_n ≥ 0`. A reformulation; RH stays open. -/
theorem rh_iff_li : RiemannHypothesis ↔ ∀ n, 1 ≤ n → R.Le (R.ofQ 0) (liL n) :=
  rh_iff_li_of li_small li_rh

end Cx

end TDLean.Constructive
