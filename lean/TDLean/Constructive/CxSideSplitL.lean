/-
  TDLean.Constructive.CxSideSplitL -- **the `log|ξ| = log|G| + log|ζ(2w)|` split along one side, with side-local hypotheses**
  (W633, Turing's bound TB5, part 20).

  `Cx.sideUs_split` (W620) asked for the lower bounds of `|G|`, `|ζ(2w)|`, `|ξ|` and the strip conditions on the whole
  rectangle, although it uses them only on the side; a lower bound of `ζ` on the whole rectangle cannot hold when there
  are zeros inside. Here every hypothesis is stated at the points `hp y x₁ x₂ t` of the side only (`Cx.sideUs_splitL`),
  which is what Turing's rectangle provides (the unconditional heights of `Cx.zC_line`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiSplit

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Along a horizontal side, `½ log|ξ|² = ½ log|G|² + ½ log|ζ(2w)|²`**, with hypotheses at the side points only. -/
theorem sideUs_splitL {j S k : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w) {r : Rct} {y : Q}
    (hFD : ∀ t, FD j S k (hp y r.x1 r.x2 t)) (hrC : ∀ t, rC.In (hp y r.x1 r.x2 t)) {cG cZ cX : Nat}
    (hG : ∀ t, R.Le (R.ofQ (invSucc (c2i cG))) (normSq (GmT hC (hp y r.x1 r.x2 t))))
    (hZ : ∀ t, R.Le (R.ofQ (invSucc cZ)) (normSq (Zw (hFD t))))
    (hX : ∀ t, R.Le (R.ofQ (invSucc (c2i cX))) (normSq (Xi (hp y r.x1 r.x2 t)))) (t : R) :
    R.Eqv (sideUs Xi r y cX t) (sideUs (GmT hC) r y cG t + R.ofQ qhalf * R.logC cZ (normSq (Zw (hFD t)))) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (xi_logsplit hC (hFD t) (hrC t) (hG t) (hZ t) (hX t))) (half_add_alg _ _)

end Cx

end TDLean.Constructive
