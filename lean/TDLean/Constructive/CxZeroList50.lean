/-
  TDLean.Constructive.CxZeroList50 -- **ten zeros of `ζ` on the critical line below `50`, from the certificates** (W574):
  the sign of `Ξ` at the integer heights 14, 15, 21, 22, 25, 26, 30, 31, 32, 33, 37, 38, 40, 41, 43, 44, 47, 485, 49, 50 (`Cx.xi_nonpos_of_boxes`,
  `Cx.xi_nonneg_of_boxes` on the `ζ` boxes and phase brackets of `CxZetaHalfNN`, `CxPhaseHalfNN`), and a sign change
  on each of the ten intervals (`Cx.zero_between`). The zeros are `γ₁ ≈ 14.13, …, γ₁₀ ≈ 49.77`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaZero30
import TDLean.Constructive.CxZetaHalf14
import TDLean.Constructive.CxPhaseHalf14
import TDLean.Constructive.CxZetaHalf15
import TDLean.Constructive.CxPhaseHalf15
import TDLean.Constructive.CxZetaHalf21
import TDLean.Constructive.CxPhaseHalf21
import TDLean.Constructive.CxZetaHalf22
import TDLean.Constructive.CxPhaseHalf22
import TDLean.Constructive.CxZetaHalf25
import TDLean.Constructive.CxPhaseHalf25
import TDLean.Constructive.CxZetaHalf26
import TDLean.Constructive.CxPhaseHalf26
import TDLean.Constructive.CxZetaHalf32
import TDLean.Constructive.CxPhaseHalf32
import TDLean.Constructive.CxZetaHalf33
import TDLean.Constructive.CxPhaseHalf33
import TDLean.Constructive.CxZetaHalf37
import TDLean.Constructive.CxPhaseHalf37
import TDLean.Constructive.CxZetaHalf38
import TDLean.Constructive.CxPhaseHalf38
import TDLean.Constructive.CxZetaHalf40
import TDLean.Constructive.CxPhaseHalf40
import TDLean.Constructive.CxZetaHalf41
import TDLean.Constructive.CxPhaseHalf41
import TDLean.Constructive.CxZetaHalf43
import TDLean.Constructive.CxPhaseHalf43
import TDLean.Constructive.CxZetaHalf44
import TDLean.Constructive.CxPhaseHalf44
import TDLean.Constructive.CxZetaHalf47
import TDLean.Constructive.CxPhaseHalf47
import TDLean.Constructive.CxZetaHalf485
import TDLean.Constructive.CxPhaseHalf485
import TDLean.Constructive.CxZetaHalf49
import TDLean.Constructive.CxPhaseHalf49
import TDLean.Constructive.CxZetaHalf50
import TDLean.Constructive.CxPhaseHalf50

namespace TDLean.Constructive

open Q

namespace Cx

abbrev zb14 : ZBox := ((⟨4201, 200000, by decide⟩, ⟨23519, 1000000, by decide⟩), (⟨-52259, 500000, by decide⟩, ⟨-20401, 200000, by decide⟩))

theorem zline14_box : InZB (zLine (R.ofQ t14)) zb14 :=
  ⟨zeta_half14.1, zeta_half14.2.1, zeta_half14.2.2.1, zeta_half14.2.2.2⟩

/-- `Ξ(14) ≥ 0`: `phX(14) ≈ -0.106`. -/
theorem xi14_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t14)) :=
  xi_nonneg_of_boxes (m := 1) (k := 0) phase_half14 zline14_box (by decide +kernel) (by decide +kernel)

abbrev zb15 : ZBox := ((⟨145797, 1000000, by decide⟩, ⟨74207, 500000, by decide⟩), (⟨87933, 125000, by decide⟩, ⟨706081, 1000000, by decide⟩))

theorem zline15_box : InZB (zLine (R.ofQ t15)) zb15 :=
  ⟨zeta_half15.1, zeta_half15.2.1, zeta_half15.2.2.1, zeta_half15.2.2.2⟩

/-- `Ξ(15) ≤ 0`: `phX(15) ≈ +0.720`. -/
theorem xi15_nonpos : R.Le (RXi (R.ofQ t15)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 1) (k := 0) phase_half15 zline15_box (by decide +kernel) (by decide +kernel)

abbrev zb21 : ZBox := ((⟨-1679, 250000, by decide⟩, ⟨-1787, 500000, by decide⟩), (⟨-26127, 1000000, by decide⟩, ⟨-11493, 500000, by decide⟩))

theorem zline21_box : InZB (zLine (R.ofQ t21)) zb21 :=
  ⟨zeta_half21.1, zeta_half21.2.1, zeta_half21.2.2.1, zeta_half21.2.2.2⟩

/-- `Ξ(21) ≤ 0`: `phX(21) ≈ +0.025`. -/
theorem xi21_nonpos : R.Le (RXi (R.ofQ t21)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 0) phase_half21 zline21_box (by decide +kernel) (by decide +kernel)

abbrev zb22 : ZBox := ((⟨71931, 100000, by decide⟩, ⟨722527, 1000000, by decide⟩), (⟨668021, 1000000, by decide⟩, ⟨335619, 500000, by decide⟩))

theorem zline22_box : InZB (zLine (R.ofQ t22)) zb22 :=
  ⟨zeta_half22.1, zeta_half22.2.1, zeta_half22.2.2.1, zeta_half22.2.2.2⟩

/-- `Ξ(22) ≥ 0`: `phX(22) ≈ -0.984`. -/
theorem xi22_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t22)) :=
  xi_nonneg_of_boxes (m := 0) (k := 0) phase_half22 zline22_box (by decide +kernel) (by decide +kernel)

abbrev zb25 : ZBox := ((⟨41, 12500, by decide⟩, ⟨839, 125000, by decide⟩), (⟨-246, 15625, by decide⟩, ⟨-1539, 125000, by decide⟩))

theorem zline25_box : InZB (zLine (R.ofQ t25)) zb25 :=
  ⟨zeta_half25.1, zeta_half25.2.1, zeta_half25.2.2.1, zeta_half25.2.2.2⟩

/-- `Ξ(25) ≥ 0`: `phX(25) ≈ -0.015`. -/
theorem xi25_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t25)) :=
  xi_nonneg_of_boxes (m := 0) (k := 0) phase_half25 zline25_box (by decide +kernel) (by decide +kernel)

abbrev zb26 : ZBox := ((⟨498779, 1000000, by decide⟩, ⟨251139, 500000, by decide⟩), (⟨166723, 125000, by decide⟩, ⟨1337283, 1000000, by decide⟩))

theorem zline26_box : InZB (zLine (R.ofQ t26)) zb26 :=
  ⟨zeta_half26.1, zeta_half26.2.1, zeta_half26.2.2.1, zeta_half26.2.2.2⟩

/-- `Ξ(26) ≤ 0`: `phX(26) ≈ +1.426`. -/
theorem xi26_nonpos : R.Le (RXi (R.ofQ t26)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 0) phase_half26 zline26_box (by decide +kernel) (by decide +kernel)

abbrev zb32 : ZBox := ((⟨842257, 1000000, by decide⟩, ⟨846129, 1000000, by decide⟩), (⟨-39723, 200000, by decide⟩, ⟨-194743, 1000000, by decide⟩))

theorem zline32_box : InZB (zLine (R.ofQ t32)) zb32 :=
  ⟨zeta_half32.1, zeta_half32.2.1, zeta_half32.2.2.1, zeta_half32.2.2.2⟩

/-- `Ξ(32) ≥ 0`: `phX(32) ≈ -0.867`. -/
theorem xi32_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t32)) :=
  xi_nonneg_of_boxes (m := 0) (k := 1) phase_half32 zline32_box (by decide +kernel) (by decide +kernel)

abbrev zb33 : ZBox := ((⟨-47347, 1000000, by decide⟩, ⟨-43417, 1000000, by decide⟩), (⟨15447, 200000, by decide⟩, ⟨16233, 200000, by decide⟩))

theorem zline33_box : InZB (zLine (R.ofQ t33)) zb33 :=
  ⟨zeta_half33.1, zeta_half33.2.1, zeta_half33.2.2.1, zeta_half33.2.2.2⟩

/-- `Ξ(33) ≤ 0`: `phX(33) ≈ +0.091`. -/
theorem xi33_nonpos : R.Le (RXi (R.ofQ t33)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 1) phase_half33 zline33_box (by decide +kernel) (by decide +kernel)

abbrev zb37 : ZBox := ((⟨258881, 1000000, by decide⟩, ⟨32879, 125000, by decide⟩), (⟨-281601, 250000, by decide⟩, ⟨-561127, 500000, by decide⟩))

theorem zline37_box : InZB (zLine (R.ofQ t37)) zb37 :=
  ⟨zeta_half37.1, zeta_half37.2.1, zeta_half37.2.2.1, zeta_half37.2.2.2⟩

/-- `Ξ(37) ≤ 0`: `phX(37) ≈ +1.154`. -/
theorem xi37_nonpos : R.Le (RXi (R.ofQ t37)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 2) phase_half37 zline37_box (by decide +kernel) (by decide +kernel)

abbrev zb38 : ZBox := ((⟨231077, 500000, by decide⟩, ⟨466357, 1000000, by decide⟩), (⟨294887, 500000, by decide⟩, ⟨296989, 500000, by decide⟩))

theorem zline38_box : InZB (zLine (R.ofQ t38)) zb38 :=
  ⟨zeta_half38.1, zeta_half38.2.1, zeta_half38.2.2.1, zeta_half38.2.2.2⟩

/-- `Ξ(38) ≥ 0`: `phX(38) ≈ -0.752`. -/
theorem xi38_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t38)) :=
  xi_nonneg_of_boxes (m := 0) (k := 2) phase_half38 zline38_box (by decide +kernel) (by decide +kernel)

abbrev zb40 : ZBox := ((⟨6327, 8000, by decide⟩, ⟨397591, 500000, by decide⟩), (⟨-1043431, 1000000, by decide⟩, ⟨-259781, 250000, by decide⟩))

theorem zline40_box : InZB (zLine (R.ofQ t40)) zb40 :=
  ⟨zeta_half40.1, zeta_half40.2.1, zeta_half40.2.2.1, zeta_half40.2.2.2⟩

/-- `Ξ(40) ≥ 0`: `phX(40) ≈ -1.309`. -/
theorem xi40_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t40)) :=
  xi_nonneg_of_boxes (m := 0) (k := 2) phase_half40 zline40_box (by decide +kernel) (by decide +kernel)

abbrev zb41 : ZBox := ((⟨6207, 200000, by decide⟩, ⟨35393, 1000000, by decide⟩), (⟨28249, 250000, by decide⟩, ⟨58677, 500000, by decide⟩))

theorem zline41_box : InZB (zLine (R.ofQ t41)) zb41 :=
  ⟨zeta_half41.1, zeta_half41.2.1, zeta_half41.2.2.1, zeta_half41.2.2.2⟩

/-- `Ξ(41) ≤ 0`: `phX(41) ≈ +0.120`. -/
theorem xi41_nonpos : R.Le (RXi (R.ofQ t41)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 2) phase_half41 zline41_box (by decide +kernel) (by decide +kernel)

abbrev zb43 : ZBox := ((⟨435543, 1000000, by decide⟩, ⟨11, 25, by decide⟩), (⟨-307979, 1000000, by decide⟩, ⟨-151761, 500000, by decide⟩))

theorem zline43_box : InZB (zLine (R.ofQ t43)) zb43 :=
  ⟨zeta_half43.1, zeta_half43.2.1, zeta_half43.2.2.1, zeta_half43.2.2.2⟩

/-- `Ξ(43) ≤ 0`: `phX(43) ≈ +0.534`. -/
theorem xi43_nonpos : R.Le (RXi (R.ofQ t43)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 3) phase_half43 zline43_box (by decide +kernel) (by decide +kernel)

abbrev zb44 : ZBox := ((⟨657, 100000, by decide⟩, ⟨2769, 250000, by decide⟩), (⟨1396243, 1000000, by decide⟩, ⟨1400749, 1000000, by decide⟩))

theorem zline44_box : InZB (zLine (R.ofQ t44)) zb44 :=
  ⟨zeta_half44.1, zeta_half44.2.1, zeta_half44.2.2.1, zeta_half44.2.2.2⟩

/-- `Ξ(44) ≥ 0`: `phX(44) ≈ -1.399`. -/
theorem xi44_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t44)) :=
  xi_nonneg_of_boxes (m := 0) (k := 3) phase_half44 zline44_box (by decide +kernel) (by decide +kernel)

abbrev zb47 : ZBox := ((⟨81733, 250000, by decide⟩, ⟨16579, 50000, by decide⟩), (⟨-984757, 500000, by decide⟩, ⟨-982433, 500000, by decide⟩))

theorem zline47_box : InZB (zLine (R.ofQ t47)) zb47 :=
  ⟨zeta_half47.1, zeta_half47.2.1, zeta_half47.2.2.1, zeta_half47.2.2.2⟩

/-- `Ξ(47) ≥ 0`: `phX(47) ≈ -1.995`. -/
theorem xi47_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t47)) :=
  xi_nonneg_of_boxes (m := 0) (k := 3) phase_half47 zline47_box (by decide +kernel) (by decide +kernel)

abbrev zb485 : ZBox := ((⟨562563, 1000000, by decide⟩, ⟨141779, 250000, by decide⟩), (⟨12143, 100000, by decide⟩, ⟨125983, 1000000, by decide⟩))

theorem zline485_box : InZB (zLine (R.ofQ t485)) zb485 :=
  ⟨zeta_half485.1, zeta_half485.2.1, zeta_half485.2.2.1, zeta_half485.2.2.2⟩

/-- `Ξ(485) ≤ 0`: `phX(485) ≈ +0.578`. -/
theorem xi485_nonpos : R.Le (RXi (R.ofQ t485)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 3) phase_half485 zline485_box (by decide +kernel) (by decide +kernel)

abbrev zb49 : ZBox := ((⟨16601, 25000, by decide⟩, ⟨668781, 1000000, by decide⟩), (⟨-206047, 1000000, by decide⟩, ⟨-100653, 500000, by decide⟩))

theorem zline49_box : InZB (zLine (R.ofQ t49)) zb49 :=
  ⟨zeta_half49.1, zeta_half49.2.1, zeta_half49.2.2.1, zeta_half49.2.2.2⟩

/-- `Ξ(49) ≤ 0`: `phX(49) ≈ +0.697`. -/
theorem xi49_nonpos : R.Le (RXi (R.ofQ t49)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 4) phase_half49 zline49_box (by decide +kernel) (by decide +kernel)

abbrev zb50 : ZBox := ((⟨-42051, 500000, by decide⟩, ⟨-79317, 1000000, by decide⟩), (⟨5131, 15625, by decide⟩, ⟨33317, 100000, by decide⟩))

theorem zline50_box : InZB (zLine (R.ofQ t50)) zb50 :=
  ⟨zeta_half50.1, zeta_half50.2.1, zeta_half50.2.2.1, zeta_half50.2.2.2⟩

/-- `Ξ(50) ≥ 0`: `phX(50) ≈ -0.341`. -/
theorem xi50_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t50)) :=
  xi_nonneg_of_boxes (m := 0) (k := 4) phase_half50 zline50_box (by decide +kernel) (by decide +kernel)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [14, 15]`.** -/
theorem zeta_zero_14_15 : ∃ γ : R, R.Le (R.ofQ t14) γ ∧ R.Le γ (R.ofQ t15) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inr ⟨xi14_nonneg, xi15_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [21, 22]`.** -/
theorem zeta_zero_21_22 : ∃ γ : R, R.Le (R.ofQ t21) γ ∧ R.Le γ (R.ofQ t22) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inl ⟨xi21_nonpos, xi22_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [25, 26]`.** -/
theorem zeta_zero_25_26 : ∃ γ : R, R.Le (R.ofQ t25) γ ∧ R.Le γ (R.ofQ t26) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inr ⟨xi25_nonneg, xi26_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [32, 33]`.** -/
theorem zeta_zero_32_33 : ∃ γ : R, R.Le (R.ofQ t32) γ ∧ R.Le γ (R.ofQ t33) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inr ⟨xi32_nonneg, xi33_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [37, 38]`.** -/
theorem zeta_zero_37_38 : ∃ γ : R, R.Le (R.ofQ t37) γ ∧ R.Le γ (R.ofQ t38) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inl ⟨xi37_nonpos, xi38_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [40, 41]`.** -/
theorem zeta_zero_40_41 : ∃ γ : R, R.Le (R.ofQ t40) γ ∧ R.Le γ (R.ofQ t41) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inr ⟨xi40_nonneg, xi41_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [43, 44]`.** -/
theorem zeta_zero_43_44 : ∃ γ : R, R.Le (R.ofQ t43) γ ∧ R.Le γ (R.ofQ t44) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inl ⟨xi43_nonpos, xi44_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [47, 97/2]`.** -/
theorem zeta_zero_47_485 : ∃ γ : R, R.Le (R.ofQ t47) γ ∧ R.Le γ (R.ofQ t485) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inr ⟨xi47_nonneg, xi485_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [49, 50]`.** -/
theorem zeta_zero_49_50 : ∃ γ : R, R.Le (R.ofQ t49) γ ∧ R.Le γ (R.ofQ t50) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 50) (by decide) (by decide) (Or.inl ⟨xi49_nonpos, xi50_nonneg⟩)

/-- **Ten zeros on the critical line below `50`**, one in each of the disjoint intervals. -/
theorem ten_zeros_50 :
    (∃ γ : R, R.Le (R.ofQ t14) γ ∧ R.Le γ (R.ofQ t15) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t21) γ ∧ R.Le γ (R.ofQ t22) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t25) γ ∧ R.Le γ (R.ofQ t26) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t30) γ ∧ R.Le γ (R.ofQ t31) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t32) γ ∧ R.Le γ (R.ofQ t33) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t37) γ ∧ R.Le γ (R.ofQ t38) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t40) γ ∧ R.Le γ (R.ofQ t41) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t43) γ ∧ R.Le γ (R.ofQ t44) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t47) γ ∧ R.Le γ (R.ofQ t485) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t49) γ ∧ R.Le γ (R.ofQ t50) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) :=
  ⟨zeta_zero_14_15, zeta_zero_21_22, zeta_zero_25_26, zeta_zero_30_31, zeta_zero_32_33, zeta_zero_37_38, zeta_zero_40_41, zeta_zero_43_44, zeta_zero_47_485, zeta_zero_49_50⟩

end Cx

end TDLean.Constructive
