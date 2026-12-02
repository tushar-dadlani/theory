/-
  TDLean.Millennium.GRHp3Strip94 -- **GRH for `E_3 : y² = x³ − 9x` up to height 9.4, in the whole plane.**

  **`E3_grh_strip_upto94G`**: every zero of `Λ(E_3, w)` with `|Im w| ≤ 47/5` has `Re w = 1`. This combines the
  box count `E3_grh_upto94G` (`1/4 ≤ Re w ≤ 7/4`, winding number 14: the zeros near 1.62, 3.26, 4.70, 6.00, 6.63,
  8.15, 8.95 and their conjugates) with the zero-free half-planes `LamE3_ne_right` / `LamE3_ne_left` (Euler
  product and functional equation), via `E3_box_reduce`. Choice-free.
-/
import TDLean.Millennium.GRHp3CCountG
import TDLean.Millennium.GRHp3EulerStrip

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- **GRH for `E_3` up to height 9.4, in the whole plane.** -/
theorem E3_grh_strip_upto94G {w : Cx}
    (h3 : R.Le (R.ofQ (-⟨47, 5, by decide⟩)) w.im) (h4 : R.Le w.im (R.ofQ ⟨47, 5, by decide⟩))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ 1) :=
  R.le_antisymm
    (E3_box_reduce h0 fun h1 h2 => R.le_of_eqv (E3_grh_upto94G h1 h2 h3 h4 h0))
    (E3_box_reduce h0 fun h1 h2 => R.le_of_eqv (R.eqv_symm (E3_grh_upto94G h1 h2 h3 h4 h0)))

end TDLean.Millennium.BSD.MCx
