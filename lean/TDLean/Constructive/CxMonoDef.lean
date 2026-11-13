/-
  TDLean.Constructive.CxMonoDef -- **the monotonicity form of the Riemann hypothesis, stated**
  (reformulation (one direction); RH stays open).

  * **`Cx.XiMono`** (Sondow–Dumitrescu 2010): for every rational `γ > 0` and every `w` with `Re w ≥ 1/4 + γ/2`,
    `|ξ(w − γ)| ≤ |ξ(w)|`, in the coordinate `w = s/2` of `Cx.Xi` (in `s`: `|ξ(s − c)| ≤ |ξ(s)|` for `c = 2γ > 0` and
    `Re s ≥ (1 + c)/2`). Only the statement is here. `Cx.mono_rh` (`TDLean.Constructive.CxMonoConv`) proves
    `XiMono → RiemannHypothesis`; neither statement is proved.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The monotonicity form** (Sondow–Dumitrescu): for every rational `γ > 0` and every `w` with `Re w ≥ 1/4 + γ/2`,
  `|ξ(w − γ)| ≤ |ξ(w)|` (in `s = 2w`: `|ξ(s − c)| ≤ |ξ(s)|` for `c = 2γ > 0` and `Re s ≥ (1 + c)/2`). -/
def XiMono : Prop :=
  ∀ γ : Q, Q.Lt 0 γ → ∀ w : Cx, R.Le (R.ofQ (invSucc 3 + γ * invSucc 1)) w.re →
    R.Le (normSq (Xi (w + -ofR (R.ofQ γ)))) (normSq (Xi w))

end Cx

end TDLean.Constructive
