/-
  TDLean.Constructive.CxTuringZRe -- **the numeric boundary inputs of Turing's criterion at heights `100` and `200`**
  (W692).

  `turing_certify_wide` (W691) asks, at each height `T = 2y` of a horizontal side, for `Re ζ(σ + iT) ≥ 1/(e+1)` on
  `σ ∈ [½, 33/16]` (`ZReNum y e`), and the near-side bound `|ζ(σ + iT)| ≥ 1/(c+1)` on `σ ∈ [½, 17/10]` (`hl`).
  Both follow from `Re ζ ≥ ½` on the segment: at `T = 100` from `re_zeta_seg_100` (W583, `σ ≤ 2`)
  and one more piece on `[2047/1024, 33/16]` (`re_zeta_seg_100x`), at `T = 200` from `re_zeta_seg_200` (W575, `σ ≤ 2`) and one more piece on
  `[2047/1024, 33/16]` (`re_zeta_seg_200x`), each glued by cotransitivity (`zseg100`, `zseg200`). `zre_num_of` moves a
  segment bound at `T` to `ZReNum y 3` for `y + y = T`, and `zseg_low_of` gives `hl` with `c = 1` (`|ζ| ≥ Re ζ`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLowWide
import TDLean.Constructive.CxZetaSeg100
import TDLean.Constructive.CxZetaSeg100x
import TDLean.Constructive.CxZetaSeg200
import TDLean.Constructive.CxZetaSeg200x

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false

/-- `Re ζ(x + iT) ≥ ½` for every real `x ∈ [½, 33/16]`, any strip data. -/
abbrev ZSegHalf (t : Q) : Prop :=
  ∀ {x : R}, R.Le (R.ofQ (invSucc 1)) x → R.Le x (R.ofQ ⟨33, 16, by decide⟩) → ∀ {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ t⟩) (hS : R.Le (norm ⟨x, R.ofQ t⟩) (R.ofQ (mq S)))
    (a : Apart ⟨x, R.ofQ t⟩ (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc 1)) (zetaC j S ⟨x, R.ofQ t⟩ hs hS a).re

/-- A segment bound at `T = y + y` is the input `ZReNum y 3` of `xi_low_wide`. -/
theorem zre_num_of {y t : Q} (hyt : Q.Eqv (y + y) t) (hseg : ZSegHalf t) : ZReNum y 3 := by
  intro x h1 h2 j S hs hS a
  have e : Eqv (⟨x, R.ofQ (y + y)⟩ : Cx) ⟨x, R.ofQ t⟩ := ⟨R.eqv_refl _, R.ofQ_eqv hyt⟩
  have hS' : R.Le (norm ⟨x, R.ofQ t⟩) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e))) hS
  have a' : Apart ⟨x, R.ofQ t⟩ (ofR (R.ofQ 1)) := Apart0.congr a (add_respects e (eqv_refl _))
  refine R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 3) (invSucc 1))) ?_
  exact R.le_of_le_of_eqv (hseg h1 h2 hs hS' a') (zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _).1

/-- A segment bound at `T = h` gives `|ζ(σ + ih)| ≥ ½` along the near side `σ ∈ [½, 17/10]` (`hl`). -/
theorem zseg_low_of {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (mq H)) (hseg : ZSegHalf h) (x : R) :
    R.Le (R.ofQ (invSucc 1)) (norm (zseg h H hh1 hhH x)) :=
  R.le_trans (hseg (x := R.clampQ (invSucc 1) s17 x) (R.clampQ_lo _ _ x)
    (R.le_trans (R.clampQ_hi (by decide) x) (R.ofQ_le (by decide))) (zsp_strip h x) (zsp_norm hhH x) (zsp_apart hh1 x))
    (re_le_norm _)

/-! ## The two heights -/

/-- **`Re ζ(σ + 100i) ≥ ½` on `σ ∈ [½, 33/16]`**: W583 below `2`, one more piece above `2047/1024`. -/
theorem zseg100 : ZSegHalf (100 : Q) := by
  intro x h1 h2 j S hs hS a
  rcases (ltQ (a := ⟨2047, 1024, by decide⟩) (b := 2) 2048 (by decide)).cotrans x with hA | hB
  · exact re_zeta_seg_100x (R.le_of_lt hA) h2 hs hS a
  · exact re_zeta_seg_100 h1 (R.le_of_lt hB) hs hS a

/-- **`Re ζ(σ + 200i) ≥ ½` on `σ ∈ [½, 33/16]`**: W575 below `2`, one more piece above `2047/1024`. -/
theorem zseg200 : ZSegHalf (200 : Q) := by
  intro x h1 h2 j S hs hS a
  rcases (ltQ (a := ⟨2047, 1024, by decide⟩) (b := 2) 2048 (by decide)).cotrans x with hA | hB
  · exact re_zeta_seg_200x (R.le_of_lt hA) h2 hs hS a
  · exact re_zeta_seg_200 h1 (R.le_of_lt hB) hs hS a

theorem zre50 : ZReNum (50 : Q) 3 := zre_num_of (by decide) zseg100
theorem zre100 : ZReNum (100 : Q) 3 := zre_num_of (by decide) zseg200

end Cx

end TDLean.Constructive
