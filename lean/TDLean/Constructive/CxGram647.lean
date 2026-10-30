/-
  TDLean.Constructive.CxGram647 -- **the Gram point `g_647` near height `999.24`** (W594 instance): `θ(g) = 647π` to within
  `ε = 3.52e-04` at the rational `g = 1249045197/1250000` (`Cx.GramNear`), from a phase datum at `g` (`Cx.gram_near_of`; the width is the
  Stirling remainder bound `rhoBd` of the phase box, the Newton residual of `θ₀(g) − 647π` is `-9.4e-08`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaRS

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option maxRecDepth 100000

/-- The rational Gram abscissa. -/
abbrev gCxGram647 : Q := ⟨1249045197, 1250000, by decide⟩
/-- `ε`. -/
abbrev epsCxGram647 : Q := ⟨3523, 10000000, by decide⟩

/-- The phase datum at `g`. -/
def phCxGram647 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨1560114294773768809, 6250000000000, by decide⟩, ⟨3756038279329691202192603, 302231454903657293676544, by decide⟩, ⟨3756038279329691806655513, 302231454903657293676544, by decide⟩, ⟨625000, 1249045197, by decide⟩, ⟨302462463333088436551, 604462909807314587353088, by decide⟩, 498⟩

theorem phCxGram647_ok : phOK gCxGram647 phCxGram647 = true := by decide +kernel

/-- **`|θ(g) − 647π| ≤ ε`**: `g ≈ 999.2362` is the Gram point `g_647` to within the Stirling remainder. -/
theorem gramCxGram647 : GramNear 647 gCxGram647 epsCxGram647 :=
  gram_near_of phCxGram647 phCxGram647_ok (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
