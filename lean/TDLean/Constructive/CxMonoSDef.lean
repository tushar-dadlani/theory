/-
  TDLean.Constructive.CxMonoSDef -- **two further forms of the monotonicity statement, stated** (reformulation side;
  RH stays open).

  * **`Cx.XiMonoS`**: monotonicity with a rate. For rational `γ > 0`, `X ≥ 4 + γ` and `κ` with
    `2κ·(X − (1/4 + γ/2)) ≤ γ/5`, and every `w` with `1/4 + γ/2 ≤ Re w ≤ X`,
    `exp(2κ·(Re w − (1/4 + γ/2)))·|ξ(w − γ)|² ≤ |ξ(w)|²` (coordinate `w = s/2` of `Cx.Xi`). With `κ = 0` this is
    `Cx.XiMono` (`TDLean.Constructive.CxMonoDef`) on `Re w ≤ X`.
  * **`Cx.XiSign`**: the sign of the logarithmic derivative, without a division. For every `w` with `Re w ≥ 1/4`,
    `Re (ξ′(w)·conj ξ(w)) ≥ 0`.

  Only the statements are here; neither is proved in this module.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoDef
import TDLean.Constructive.CxXiSym

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Monotonicity with a rate**: for rational `γ > 0`, `X ≥ 4 + γ` and `κ` with `2κ·(X − (1/4 + γ/2)) ≤ γ/5`, and
  every `w` with `1/4 + γ/2 ≤ Re w ≤ X`, `exp(2κ·(Re w − (1/4 + γ/2)))·|ξ(w − γ)|² ≤ |ξ(w)|²`. -/
def XiMonoS : Prop :=
  ∀ γ X κ : Q, Q.Lt 0 γ → Q.Le (mq 4 + γ) X →
    Q.Le ((κ + κ) * (X + -(invSucc 3 + γ * invSucc 1))) (invSucc 4 * γ) →
    ∀ w : Cx, R.Le (R.ofQ (invSucc 3 + γ * invSucc 1)) w.re → R.Le w.re (R.ofQ X) →
      R.Le (R.exp (R.ofQ (κ + κ) * (w.re + -R.ofQ (invSucc 3 + γ * invSucc 1))) *
          normSq (Xi (w + -ofR (R.ofQ γ)))) (normSq (Xi w))

/-- **The sign of the logarithmic derivative right of the line**, without a division: `Re (ξ′(w)·conj ξ(w)) ≥ 0`
  for `Re w ≥ 1/4`. -/
def XiSign : Prop :=
  ∀ w : Cx, R.Le (R.ofQ (invSucc 3)) w.re → R.Le (R.ofQ 0) (Xid w * conj (Xi w)).re

end Cx

end TDLean.Constructive
