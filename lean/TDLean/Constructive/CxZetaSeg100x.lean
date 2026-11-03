/-
  TDLean.Constructive.CxZetaSeg100x -- **Backlund's condition at height `100`: `Re ζ(σ + 100i) ≥ 1/2` for every real
  `σ ∈ [2047/1024, 33/16]`** (W692, generator of W575). The `1` overlapping σ-intervals of the pieces `CxZetaSeg100xP0` … `P0` cover it;
  a real `x` is placed in one of them by cotransitivity (`R.Lt.cotrans`, `Cx.ltQ`) along the chain of overlaps of width
  `1/1024`. Each piece is a kernel certificate uniform in `σ` (`Cx.zseg_re_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSeg100xP0

namespace TDLean.Constructive

open Q

namespace Cx

-- One kernel call per term; synchronous elaboration (asynchronous theorem elaboration makes each
-- `decide +kernel` slower by ~0.3 s per preceding theorem in the file: 45 min instead of 90 s here).
set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

abbrev t100x : Q := (100 : Q)

/-- **`1/2 ≤ Re ζ(x + 100i)` for every real `x ∈ [2047/1024, 33/16]`**, for any strip data of `ζ_C`. -/
theorem re_zeta_seg_100x {x : R} (hx1 : R.Le (R.ofQ ⟨2047, 1024, by decide⟩) x) (hx2 : R.Le x (R.ofQ ⟨33, 16, by decide⟩)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ t100x⟩) (hS : R.Le (norm ⟨x, R.ofQ t100x⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ t100x⟩ (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc 1)) (zetaC j S ⟨x, R.ofQ t100x⟩ hs hS a).re := by
  exact piece100x_0 hx1 hx2 hs hS a

end Cx

end TDLean.Constructive
