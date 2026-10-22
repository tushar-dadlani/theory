/-
  TDLean.PureReal.RingBench -- **the R2 checkpoint**: the integer identities behind `Rat.lean`'s
  `ring` calls, each closed by `pring` with no axioms.

  A rational law, after unfolding cross-multiplication (`a/b = c/d ↔ a·d = c·b`) and the
  operations (`a/b + c/d = (a·d + c·b)/(b·d)`, `−(a/b) = (−a)/b`, `(a/b)(c/d) = ac/(bd)`), is an
  integer identity in the numerators `xn` and denominators `xd`. These are the identities the
  port of `Rat.lean` (R3) will need; their sizes are those of the original.

  Guards: `TDLean/Audit/PureRealWave2.lean`.
-/
import TDLean.PureReal.PRing

namespace TDLean.PureReal.Bench

open Z

variable (an ad bn bd cn cd dn dd en ed a'd b'd n : Z)

-- `eqv_trans`, `le_trans`, `le_of_eqv_of_le` (calc steps)
theorem r01 : Eqv (an * cd * bd) ((an * bd) * cd) := by pring
theorem r02 : Eqv ((bn * cd) * ad) (bn * cd * ad) := by pring
-- `add_comm`
theorem r03 : Eqv ((an * bd + bn * ad) * (bd * ad)) ((bn * ad + an * bd) * (ad * bd)) := by pring
-- `add_assoc`
theorem r04 : Eqv (((an * bd + bn * ad) * cd + cn * (ad * bd)) * (ad * (bd * cd)))
    ((an * (bd * cd) + (bn * cd + cn * bd) * ad) * (ad * bd * cd)) := by pring
-- `mul_comm`, `mul_assoc`
theorem r05 : Eqv (an * bn * (bd * ad)) (bn * an * (ad * bd)) := by pring
theorem r06 : Eqv (an * bn * cn * (ad * (bd * cd))) (an * (bn * cn) * (ad * bd * cd)) := by pring
-- `mul_add`
theorem r07 : Eqv (an * (bn * cd + cn * bd) * (ad * bd * (ad * cd)))
    ((an * bn * (ad * cd) + an * cn * (ad * bd)) * (ad * (bd * cd))) := by pring
-- `add_neg_self`
theorem r08 : Eqv ((an * ad + -an * ad) * 1) (0 * (ad * ad)) := by pring
-- `add_respects`, `mul_respects` (calc steps)
theorem r09 : Eqv ((an * bd + bn * ad) * (a'd * b'd))
    ((an * a'd) * bd * b'd + (bn * b'd) * ad * a'd) := by pring
theorem r10 : Eqv (an * bn * (a'd * b'd)) ((an * a'd) * (bn * b'd)) := by pring
-- `sub_add_sub`: `(a + b) − (c + d) = (a − c) + (b − d)`
theorem r11 : Eqv
    (((an * bd + bn * ad) * (cd * dd) + -(cn * dd + dn * cd) * (ad * bd)) * ((ad * cd) * (bd * dd)))
    (((an * cd + -cn * ad) * (bd * dd) + (bn * dd + -dn * bd) * (ad * cd)) * ((ad * bd) * (cd * dd))) := by
  pring
-- `neg_sub_neg`: `−a − (−b) = −(a − b)`
theorem r12 : Eqv ((-an * bd + -(-bn) * ad) * (ad * bd)) (-(an * bd + -bn * ad) * (ad * bd)) := by pring
-- `sub_comm`: `a − b = −(b − a)`
theorem r13 : Eqv ((an * bd + -bn * ad) * (bd * ad)) (-(bn * ad + -an * bd) * (ad * bd)) := by pring
-- `add_add_add_comm`
theorem r14 : Eqv
    (((an * bd + bn * ad) * (cd * dd) + (cn * dd + dn * cd) * (ad * bd)) * ((ad * cd) * (bd * dd)))
    (((an * cd + cn * ad) * (bd * dd) + (bn * dd + dn * bd) * (ad * cd)) * ((ad * bd) * (cd * dd))) := by
  pring
-- `eq_add_sub`: `a = b + (a − b)`
theorem r15 : Eqv (an * (bd * (ad * bd))) ((bn * (ad * bd) + (an * bd + -bn * ad) * bd) * ad) := by pring
-- `sub_split`: `a − c = (a − b) + (b − c)`
theorem r16 : Eqv ((an * cd + -cn * ad) * ((ad * bd) * (bd * cd)))
    (((an * bd + -bn * ad) * (bd * cd) + (bn * cd + -cn * bd) * (ad * bd)) * (ad * cd)) := by pring
-- `mul_sub_mul`: `ab − cd = a(b − d) + d(a − c)`
theorem r17 : Eqv
    ((an * bn * (cd * dd) + -(cn * dn) * (ad * bd)) * ((ad * (bd * dd)) * (dd * (ad * cd))))
    ((an * (bn * dd + -dn * bd) * (dd * (ad * cd)) + dn * (an * cd + -cn * ad) * (ad * (bd * dd)))
      * ((ad * bd) * (cd * dd))) := by pring
-- `le_add_of_nonneg_right` (calc steps)
theorem r18 : Eqv (an * (ad * bd)) (an * bd * ad) := by pring
theorem r19 : Eqv ((an * bd + bn * ad) * ad) (an * bd * ad + bn * ad * ad) := by pring
-- `invSucc_double`: `1/(2n+2) + 1/(2n+2) = 1/(n+1)`
theorem r20 : Eqv ((1 * (2 * n + 2) + 1 * (2 * n + 2)) * (n + 1)) (1 * ((2 * n + 2) * (2 * n + 2))) := by
  pring
-- `telescope` (five variables): `a − e = (a − b) + (b − c) + (c − d) + (d − e)`
theorem r21 : Eqv
    ((an * ed + -en * ad) * ((((ad * bd) * (bd * cd)) * (cd * dd)) * (dd * ed)))
    (((((an * bd + -bn * ad) * (bd * cd) + (bn * cd + -cn * bd) * (ad * bd)) * (cd * dd)
      + (cn * dd + -dn * cd) * ((ad * bd) * (bd * cd))) * (dd * ed)
      + (dn * ed + -en * dd) * (((ad * bd) * (bd * cd)) * (cd * dd))) * (ad * ed)) := by pring

end TDLean.PureReal.Bench
