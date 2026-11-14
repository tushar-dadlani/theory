/-
  TDLean.Constructive.CxSignConv -- **convexity on a window gives the sign on the window**: if
  `Re (ξ″·conj ξ) + |ξ′|² ≥ 0` on `1/4 ≤ Re w ≤ 5/4`, `y₁ ≤ Im w ≤ y₂`, then `Re (ξ′·conj ξ) ≥ 0` there, and every zero
  of `ξ` in the window is on the critical line (a criterion with a hypothesis; no instance here; RH stays open).

  `Re (ξ″·conj ξ) + |ξ′|²` is the derivative of `Re (ξ′·conj ξ)` in `x` along `x + iy` (`Cx.xi_mixed_deriv`, W801),
  that is half the second derivative of `|ξ(x + iy)|²`, so the hypothesis says that `|ξ(x + iy)|²` is convex in `x`
  on the window. On the line `Re (ξ′·conj ξ) = 0` (`Cx.xi_mixed_line`), so the derivative bound gives the sign to the
  right of it (`Cx.R.far_mono_of_deriv`).

  * **`Cx.XiConvW y₁ y₂`**: the convexity statement on the window.
  * **`Cx.conv_sign`**: `XiConvW y₁ y₂ → XiSignW y₁ y₂`.
  * **`Cx.conv_online`**: under `XiConvW y₁ y₂`, every zero of `ξ` with `y₁ ≤ Im w ≤ y₂` has `Re w = 1/4`
    (`Cx.sw_online`, W804).

  Why this form: `Re (ξ′·conj ξ)` vanishes on the line, so it has no positive lower bound next to the line, while the
  convexity expression is an entire-function quantity that is positive on the whole window, with a relative margin
  (about 0.17 for `5 ≤ Im w ≤ 10` in floating point; not a proof). An instance needs certified enclosures of `ξ`,
  `ξ′`, `ξ″` on tiles; none is built here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSignWindow
import TDLean.Constructive.CxLaguerre

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- **Convexity on a window**: `Re (ξ″(w)·conj ξ(w)) + |ξ′(w)|² ≥ 0` for `1/4 ≤ Re w ≤ 5/4`, `y₁ ≤ Im w ≤ y₂`. -/
def XiConvW (y1 y2 : Q) : Prop :=
  ∀ w : Cx, R.Le (R.ofQ (invSucc 3)) w.re → R.Le w.re (R.ofQ (mq 5 * invSucc 3)) →
    R.Le (R.ofQ y1) w.im → R.Le w.im (R.ofQ y2) →
    R.Le (R.ofQ 0) ((Xidd w * conj (Xi w)).re + normSq (Xid w))

/-- **Convexity on a window gives the sign on the window.** -/
theorem conv_sign {y1 y2 : Q} (hC : XiConvW y1 y2) : XiSignW y1 y2 := by
  intro w h1 h2 hy1 hy2
  obtain ⟨ω, hN⟩ := xi_mixed_deriv w.im (R.dom2 (R.ofQ (invSucc 3)) w.re)
  have hmono := R.far_mono_of_deriv hN (fun e => mixed_respects ⟨e, R.eqv_refl _⟩)
    (by unfold R.dom2; omega) (R.dom2_left _ _) (R.dom2_right _ _) h1
    (fun t _ hxt hty => hC ⟨t, w.im⟩ hxt (R.le_trans hty h2) hy1 hy2)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (xi_mixed_line w.im))) hmono

/-- **The criterion in convexity form**: under `XiConvW y₁ y₂`, every zero of `ξ` with `y₁ ≤ Im w ≤ y₂` has
  `Re w = 1/4`. -/
theorem conv_online {y1 y2 : Q} (hC : XiConvW y1 y2) {w : Cx}
    (hy1 : R.Le (R.ofQ y1) w.im) (hy2 : R.Le w.im (R.ofQ y2)) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  sw_online (conv_sign hC) hy1 hy2 h0

end Cx

end TDLean.Constructive
