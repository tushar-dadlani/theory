/-
  TDLean.Constructive.CxPsiInU -- **W906: the digamma term of Weil's explicit formula, enclosed unconditionally**
  (Move 10).

  `Cx.wPsi_in` (W905) encloses `wPsi` given the enclosure of Euler's constant as a hypothesis (`GamIn`), because
  `CxEulerVal` could not be imported into that chain (a clash on `wQ`, renamed `eulwQ`). Here the hypothesis is
  discharged by `Cx.eulerGamma_in` (W885):

  * **`Cx.wPsi_in'`**: `wPsi.re ∈ [wPL, wPU]` (width about 4·10⁻¹³) and `wPsi.im = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiIn
import TDLean.Constructive.CxEulerVal

namespace TDLean.Constructive

namespace Cx

/-- **The digamma term, certified**: `wPsi` lies in a rational interval of width about `4·10⁻¹³`. -/
theorem wPsi_in' : (R.Le (R.ofQ wPL) wPsi.re ∧ R.Le wPsi.re (R.ofQ wPU)) ∧ R.Eqv wPsi.im (R.ofQ 0) :=
  wPsi_in eulerGamma_in

end Cx

end TDLean.Constructive
