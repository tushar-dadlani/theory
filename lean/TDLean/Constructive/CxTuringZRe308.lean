/-
  TDLean.Constructive.CxTuringZRe308 -- **the numeric boundary input of Turing's criterion at height `308`** (W739).

  `Re ζ(σ + 308i) ≥ ½` on `σ ∈ [½, 33/16]` (`re_zeta_seg_308`, 54 pieces) is `ZSegHalf 308` (`zseg308`), hence
  `ZReNum 154 3` (`zre154`, by `zre_num_of`), as `zseg235`, `zre1175` (W700).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringZRe
import TDLean.Constructive.CxZetaSeg308

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`Re ζ(σ + 308i) ≥ ½` on `σ ∈ [½, 33/16]`.** -/
theorem zseg308 : ZSegHalf (308 : Q) := fun h1 h2 _ _ hs hS a => re_zeta_seg_308 h1 h2 hs hS a

theorem zre154 : ZReNum (154 : Q) 3 := zre_num_of (by decide) zseg308

end Cx

end TDLean.Constructive
