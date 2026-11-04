/-
  TDLean.Constructive.CxTuringZRe235 -- **the numeric boundary input of Turing's criterion at height `235`** (W700).

  `Re ζ(σ + 235i) ≥ ½` on `σ ∈ [½, 33/16]` (`re_zeta_seg_235`, thirty-four pieces) is `ZSegHalf 235` (`zseg235`), hence
  `ZReNum (235/2) 3` (`zre1175`, by `zre_num_of`), as `zseg100`, `zseg200`, `zre50`, `zre100` (W692).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringZRe
import TDLean.Constructive.CxZetaSeg235

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`Re ζ(σ + 235i) ≥ ½` on `σ ∈ [½, 33/16]`.** -/
theorem zseg235 : ZSegHalf (235 : Q) := fun h1 h2 _ _ hs hS a => re_zeta_seg_235 h1 h2 hs hS a

theorem zre1175 : ZReNum ⟨235, 2, by decide⟩ 3 := zre_num_of (by decide) zseg235

end Cx

end TDLean.Constructive
