/-
  TDLean.Spectral.ZfunSigns

  ORACLE: spectral-theory/ZfunSigns.v

  WHAT THE ROCQ FILE PROVES. With `XirSignZ.xir_sign_Z` (`Ξ(t) = −c(t) Z(t)`, `c(t) > 0`), the
  four certified signs of `Ξ` become signs of Hardy's `Z`: `Zfun_10_neg : Z(10) < 0`,
  `Zfun_16_pos : 0 < Z(16)`, `Zfun_22_neg : Z(22) < 0`, `Zfun_26_pos : 0 < Z(26)`, and
  `Zfun_alternates`, their conjunction.

  PORT. All five ported with their names, confirmed, unconditional. The four signs coincide
  with `XirSignZ.Zfun_10_neg`, `Zfun_16_pos`, `Zfun_22_neg`, `Zfun_26_pos` (already in Lean
  without an oracle line); here they are re-derived from the Rocq-named signs of `Ξ`
  (`FirstZeroT10`, `FirstZeroT16`, `SecondZeroT22`, `ThirdZeroT26`).

  WHAT `Zfun` IS. `XirSignZ.Zfun` is Hardy's `Z`: `|Z(t)| = |ζ(½ + it)|` and
  `Z(t) = 0 ↔ ζ(½ + it) = 0` (`XirSignZ.abs_Zfun`, `Zfun_eq_zero_iff`, `ζ = TDLean.Zeta.zetaCont`).

  BEYOND ROCQ. `Zfun_zero_10_16`: the alternation gives a zero of `Z` itself (not only of `Ξ`)
  in `(10, 16)` (the ζ zero of `FirstZero.first_zero_exists_zeta`, through
  `XirSignZ.Zfun_eq_zero_iff`).

  FINDINGS. True as stated. The Rocq header calls this a regression test (four independent
  interval computations against the symbolic `xir_sign_Z`); in Lean the four `Ξ` signs are
  likewise independent kernel computations. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XirSignZ
import TDLean.Spectral.FirstZero
import TDLean.Spectral.SecondZeroT22
import TDLean.Spectral.ThirdZeroT26

namespace TDLean.Spectral.ZfunSigns

open Complex
open TDLean.Spectral.XirSignZ (Zfun xir_pos_iff_Z_neg xir_neg_iff_Z_pos)

/-- ORACLE: spectral-theory/ZfunSigns.v : Zfun_10_neg. `Z(10) < 0`. -/
theorem Zfun_10_neg : Zfun 10 < 0 := (xir_pos_iff_Z_neg 10).1 FirstZeroT10.xir_10_pos

/-- ORACLE: spectral-theory/ZfunSigns.v : Zfun_16_pos. `0 < Z(16)`. -/
theorem Zfun_16_pos : 0 < Zfun 16 := (xir_neg_iff_Z_pos 16).1 FirstZeroT16.xir_16_neg

/-- ORACLE: spectral-theory/ZfunSigns.v : Zfun_22_neg. `Z(22) < 0`. -/
theorem Zfun_22_neg : Zfun 22 < 0 := (xir_pos_iff_Z_neg 22).1 SecondZeroT22.xir_22_pos

/-- ORACLE: spectral-theory/ZfunSigns.v : Zfun_26_pos. `0 < Z(26)`. -/
theorem Zfun_26_pos : 0 < Zfun 26 := (xir_neg_iff_Z_pos 26).1 ThirdZeroT26.xir_26_neg

/-- ORACLE: spectral-theory/ZfunSigns.v : Zfun_alternates.
`Z(10) < 0 < Z(16)`, `Z(22) < 0 < Z(26)`. -/
theorem Zfun_alternates : Zfun 10 < 0 ∧ 0 < Zfun 16 ∧ Zfun 22 < 0 ∧ 0 < Zfun 26 :=
  ⟨Zfun_10_neg, Zfun_16_pos, Zfun_22_neg, Zfun_26_pos⟩

/-- Beyond Rocq. Hardy's `Z` vanishes somewhere in `(10, 16)` (equivalently `ζ(½ + it) = 0`). -/
theorem Zfun_zero_10_16 : ∃ t, (10 < t ∧ t < 16) ∧ Zfun t = 0 := by
  obtain ⟨t, ht, -, -, hz, -⟩ := FirstZero.first_zero_exists_zeta
  exact ⟨t, ht, (XirSignZ.Zfun_eq_zero_iff t).2 hz⟩

end TDLean.Spectral.ZfunSigns
