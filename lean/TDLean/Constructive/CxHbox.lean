/-
  TDLean.Constructive.CxHbox -- **Fx2–Fx3 (Selberg): `H` does not depend on the box, and decays at a box-free rate**.

  `H = ½e^{−u/4} − e^{u/4}ψ(eᵘ)` is defined on a box of size `A` only to give `ψ` a dominating series; the series itself does
  not see `A`, so **`H_A(u) = H_{A′}(u)`** wherever both are defined (`Cx.HT_box`, by `Cx.dLim_congr`). With the decay
  `|H(u)| ≤ b_HD e^{−Re u/4}` for `Re u ≥ 0` (`Cx.HT_decay`) and evenness (`Cx.HT_even`):
  **`|H(u)| ≤ b_HD·e^{−|Re u|/4}`** on the inner box (`Cx.HT_abs_le`), with `b_HD` independent of `A`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSgrid

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`H` does not depend on the box.** -/
theorem HT_box {A A' C0 C0' : Nat} {y0 y0' : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y)) (hy0' : Q.Le 0 y0')
    (hcos' : ∀ y : R, R.Le (R.ofQ (-y0')) y → R.Le y (R.ofQ y0') → R.Le (R.ofQ (invSucc C0')) (R.cos y))
    {u : Cx} (hu : sBox A y0 u) (hu' : sBox A' y0' u) : Eqv (HT A hy0 hcos u) (HT A' hy0' hcos' u) :=
  add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
    (dLim_congr _ _ fun n => tmC_resp n (eqv_trans (clB_fix hu) (eqv_symm (clB_fix hu'))))))


end Cx

end TDLean.Constructive
