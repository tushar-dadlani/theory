/-
  TDLean.Constructive.CxPiCert -- **certified bounds for `π`**: `3.1415926534 ≤ π ≤ 3.1415926536`, and
  (W564) `3.141592653589793238 ≤ π ≤ 3.141592653589793240`,
  from the signs of `cos` at two rationals near `π/2` (exact Taylor sums with the tail `2^K/K!`,
  checked by the kernel) and the monotonicity of `cos` on `[1, 2]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiReal

namespace TDLean.Constructive

open Q

namespace Cx

/-- `1.5707963267`. -/
abbrev qpiL : Q := ⟨15707963267, 10000000000, by decide⟩
/-- `1.5707963268`. -/
abbrev qpiU : Q := ⟨15707963268, 10000000000, by decide⟩

theorem cos_qpiL_pos : Q.Le 0 (cosT qpiL 26 + -(tm (mq 2) 26)) := by decide +kernel

theorem cos_qpiU_neg : Q.Le (cosT qpiU 26 + tm (mq 2) 26) 0 := by decide +kernel

theorem piHalf_ge_cert : R.Le (R.ofQ qpiL) R.piHalf :=
  R.le_piHalf_of_cos (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (R.ofQ_le cos_qpiL_pos)
    (R.ofSeries_ofQ_ge cosSeries (by unfold Q.abs Q.Le mq ofInt; decide) (by decide)))

theorem piHalf_le_cert : R.Le R.piHalf (R.ofQ qpiU) :=
  R.le_of_cos_le R.piHalf_le_two (R.ofQ_le (by unfold Q.Le; decide))
    (R.le_trans (R.le_trans (R.ofSeries_ofQ_le cosSeries (by unfold Q.abs Q.Le mq ofInt; decide) (by decide))
      (R.ofQ_le cos_qpiU_neg)) (R.le_of_eqv (R.eqv_symm R.cos_piHalf)))

/-- **`3.1415926534 ≤ π`.** -/
theorem pi_ge_cert : R.Le (R.ofQ (qpiL + qpiL)) R.pi :=
  R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add piHalf_ge_cert piHalf_ge_cert)

/-- **`π ≤ 3.1415926536`.** -/
theorem pi_le_cert : R.Le R.pi (R.ofQ (qpiU + qpiU)) :=
  R.le_trans (R.add_le_add piHalf_le_cert piHalf_le_cert) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

/-! ## The sharper brackets `1.570796326794896619 ≤ π/2 ≤ 1.570796326794896620` (width `10⁻¹⁸`) -/

abbrev qpiL2 : Q := ⟨1570796326794896619, 1000000000000000000, by decide⟩
abbrev qpiU2 : Q := ⟨1570796326794896620, 1000000000000000000, by decide⟩

set_option maxRecDepth 10000 in
theorem cos_qpiL2_pos : Q.Le 0 (cosT qpiL2 30 + -(tm (mq 2) 30)) := by decide +kernel

set_option maxRecDepth 10000 in
theorem cos_qpiU2_neg : Q.Le (cosT qpiU2 30 + tm (mq 2) 30) 0 := by decide +kernel

theorem piHalf_ge_cert2 : R.Le (R.ofQ qpiL2) R.piHalf :=
  R.le_piHalf_of_cos (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (R.ofQ_le cos_qpiL2_pos)
    (R.ofSeries_ofQ_ge cosSeries (by unfold Q.abs Q.Le mq ofInt; decide) (by decide)))

theorem piHalf_le_cert2 : R.Le R.piHalf (R.ofQ qpiU2) :=
  R.le_of_cos_le R.piHalf_le_two (R.ofQ_le (by unfold Q.Le; decide))
    (R.le_trans (R.le_trans (R.ofSeries_ofQ_le cosSeries (by unfold Q.abs Q.Le mq ofInt; decide) (by decide))
      (R.ofQ_le cos_qpiU2_neg)) (R.le_of_eqv (R.eqv_symm R.cos_piHalf)))

/-- **`3.141592653589793238 ≤ π`.** -/
theorem pi_ge_cert2 : R.Le (R.ofQ (qpiL2 + qpiL2)) R.pi :=
  R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add piHalf_ge_cert2 piHalf_ge_cert2)

/-- **`π ≤ 3.141592653589793240`.** -/
theorem pi_le_cert2 : R.Le R.pi (R.ofQ (qpiU2 + qpiU2)) :=
  R.le_trans (R.add_le_add piHalf_le_cert2 piHalf_le_cert2) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

end Cx

end TDLean.Constructive
