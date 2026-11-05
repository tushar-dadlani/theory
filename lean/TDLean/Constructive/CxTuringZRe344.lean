/-
  TDLean.Constructive.CxTuringZRe344 -- **the numeric boundary input of Turing's criterion at height `344`** (W739).

  `Re ζ(σ + 344i) ≥ ½` on `σ ∈ [½, 33/16]` (`re_zeta_seg_344`, 52 pieces) is `ZSegHalf 344` (`zseg344`), hence
  `ZReNum 172 3` (`zre172`, by `zre_num_of`), as `zseg235`, `zre1175` (W700).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringZRe
import TDLean.Constructive.CxZetaSeg344

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`Re ζ(σ + 344i) ≥ ½` on `σ ∈ [½, 33/16]`.** -/
theorem zseg344 : ZSegHalf (344 : Q) := fun h1 h2 _ _ hs hS a => re_zeta_seg_344 h1 h2 hs hS a

theorem zre172 : ZReNum (172 : Q) 3 := zre_num_of (by decide) zseg344

end Cx

end TDLean.Constructive
