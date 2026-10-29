/-
  TDLean.Constructive.CxZeroList200 -- **zeros of `ζ` on the critical line, from the certificates** (W584):
  the sign of `Ξ` at the heights 101, 1015, 1035, 104, 10525, 10575, 107, 1075, 11075, 11125, 11175, 11225, 114, 1145, 116, 1165, 1185, 119, 121, 1215, 12275, 12325, 124, 1245, 12725, 12775, 1295, 130, 131, 1315, 13325, 13375, 1345, 135, 138, 1385, 1395, 140, 141, 1415, 143, 1435, 14575, 14625, 147, 1475, 14975, 15025, 15075, 15125, 15275, 15325, 156, 1565, 1575, 158, 1585, 159, 161, 1615, 163, 1635, 1655, 166, 167, 1675, 16875, 16925, 16975, 17025, 173, 1735, 1745, 175, 176, 1765, 178, 1785, 1795, 180, 182, 1825, 1845, 185, 1855, 186, 187, 1875, 18925, 18975, 19175, 19225, 19275, 1935, 195, 19575, 1965, 19725, 19775, 19825 (`Cx.xi_nonpos_of_boxes`,
  `Cx.xi_nonneg_of_boxes` on the `ζ` boxes and phase brackets of `CxZetaHalfNN`, `CxPhaseHalfNN`), and a sign change
  on each of the intervals (`Cx.zero_between`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZetaHalf101
import TDLean.Constructive.CxPhaseHalf101
import TDLean.Constructive.CxZetaHalf1015
import TDLean.Constructive.CxPhaseHalf1015
import TDLean.Constructive.CxZetaHalf1035
import TDLean.Constructive.CxPhaseHalf1035
import TDLean.Constructive.CxZetaHalf104
import TDLean.Constructive.CxPhaseHalf104
import TDLean.Constructive.CxZetaHalf10525
import TDLean.Constructive.CxPhaseHalf10525
import TDLean.Constructive.CxZetaHalf10575
import TDLean.Constructive.CxPhaseHalf10575
import TDLean.Constructive.CxZetaHalf107
import TDLean.Constructive.CxPhaseHalf107
import TDLean.Constructive.CxZetaHalf1075
import TDLean.Constructive.CxPhaseHalf1075
import TDLean.Constructive.CxZetaHalf11075
import TDLean.Constructive.CxPhaseHalf11075
import TDLean.Constructive.CxZetaHalf11125
import TDLean.Constructive.CxPhaseHalf11125
import TDLean.Constructive.CxZetaHalf11175
import TDLean.Constructive.CxPhaseHalf11175
import TDLean.Constructive.CxZetaHalf11225
import TDLean.Constructive.CxPhaseHalf11225
import TDLean.Constructive.CxZetaHalf114
import TDLean.Constructive.CxPhaseHalf114
import TDLean.Constructive.CxZetaHalf1145
import TDLean.Constructive.CxPhaseHalf1145
import TDLean.Constructive.CxZetaHalf116
import TDLean.Constructive.CxPhaseHalf116
import TDLean.Constructive.CxZetaHalf1165
import TDLean.Constructive.CxPhaseHalf1165
import TDLean.Constructive.CxZetaHalf1185
import TDLean.Constructive.CxPhaseHalf1185
import TDLean.Constructive.CxZetaHalf119
import TDLean.Constructive.CxPhaseHalf119
import TDLean.Constructive.CxZetaHalf121
import TDLean.Constructive.CxPhaseHalf121
import TDLean.Constructive.CxZetaHalf1215
import TDLean.Constructive.CxPhaseHalf1215
import TDLean.Constructive.CxZetaHalf12275
import TDLean.Constructive.CxPhaseHalf12275
import TDLean.Constructive.CxZetaHalf12325
import TDLean.Constructive.CxPhaseHalf12325
import TDLean.Constructive.CxZetaHalf124
import TDLean.Constructive.CxPhaseHalf124
import TDLean.Constructive.CxZetaHalf1245
import TDLean.Constructive.CxPhaseHalf1245
import TDLean.Constructive.CxZetaHalf12725
import TDLean.Constructive.CxPhaseHalf12725
import TDLean.Constructive.CxZetaHalf12775
import TDLean.Constructive.CxPhaseHalf12775
import TDLean.Constructive.CxZetaHalf1295
import TDLean.Constructive.CxPhaseHalf1295
import TDLean.Constructive.CxZetaHalf130
import TDLean.Constructive.CxPhaseHalf130
import TDLean.Constructive.CxZetaHalf131
import TDLean.Constructive.CxPhaseHalf131
import TDLean.Constructive.CxZetaHalf1315
import TDLean.Constructive.CxPhaseHalf1315
import TDLean.Constructive.CxZetaHalf13325
import TDLean.Constructive.CxPhaseHalf13325
import TDLean.Constructive.CxZetaHalf13375
import TDLean.Constructive.CxPhaseHalf13375
import TDLean.Constructive.CxZetaHalf1345
import TDLean.Constructive.CxPhaseHalf1345
import TDLean.Constructive.CxZetaHalf135
import TDLean.Constructive.CxPhaseHalf135
import TDLean.Constructive.CxZetaHalf138
import TDLean.Constructive.CxPhaseHalf138
import TDLean.Constructive.CxZetaHalf1385
import TDLean.Constructive.CxPhaseHalf1385
import TDLean.Constructive.CxZetaHalf1395
import TDLean.Constructive.CxPhaseHalf1395
import TDLean.Constructive.CxZetaHalf140
import TDLean.Constructive.CxPhaseHalf140
import TDLean.Constructive.CxZetaHalf141
import TDLean.Constructive.CxPhaseHalf141
import TDLean.Constructive.CxZetaHalf1415
import TDLean.Constructive.CxPhaseHalf1415
import TDLean.Constructive.CxZetaHalf143
import TDLean.Constructive.CxPhaseHalf143
import TDLean.Constructive.CxZetaHalf1435
import TDLean.Constructive.CxPhaseHalf1435
import TDLean.Constructive.CxZetaHalf14575
import TDLean.Constructive.CxPhaseHalf14575
import TDLean.Constructive.CxZetaHalf14625
import TDLean.Constructive.CxPhaseHalf14625
import TDLean.Constructive.CxZetaHalf147
import TDLean.Constructive.CxPhaseHalf147
import TDLean.Constructive.CxZetaHalf1475
import TDLean.Constructive.CxPhaseHalf1475
import TDLean.Constructive.CxZetaHalf14975
import TDLean.Constructive.CxPhaseHalf14975
import TDLean.Constructive.CxZetaHalf15025
import TDLean.Constructive.CxPhaseHalf15025
import TDLean.Constructive.CxZetaHalf15075
import TDLean.Constructive.CxPhaseHalf15075
import TDLean.Constructive.CxZetaHalf15125
import TDLean.Constructive.CxPhaseHalf15125
import TDLean.Constructive.CxZetaHalf15275
import TDLean.Constructive.CxPhaseHalf15275
import TDLean.Constructive.CxZetaHalf15325
import TDLean.Constructive.CxPhaseHalf15325
import TDLean.Constructive.CxZetaHalf156
import TDLean.Constructive.CxPhaseHalf156
import TDLean.Constructive.CxZetaHalf1565
import TDLean.Constructive.CxPhaseHalf1565
import TDLean.Constructive.CxZetaHalf1575
import TDLean.Constructive.CxPhaseHalf1575
import TDLean.Constructive.CxZetaHalf158
import TDLean.Constructive.CxPhaseHalf158
import TDLean.Constructive.CxZetaHalf1585
import TDLean.Constructive.CxPhaseHalf1585
import TDLean.Constructive.CxZetaHalf159
import TDLean.Constructive.CxPhaseHalf159
import TDLean.Constructive.CxZetaHalf161
import TDLean.Constructive.CxPhaseHalf161
import TDLean.Constructive.CxZetaHalf1615
import TDLean.Constructive.CxPhaseHalf1615
import TDLean.Constructive.CxZetaHalf163
import TDLean.Constructive.CxPhaseHalf163
import TDLean.Constructive.CxZetaHalf1635
import TDLean.Constructive.CxPhaseHalf1635
import TDLean.Constructive.CxZetaHalf1655
import TDLean.Constructive.CxPhaseHalf1655
import TDLean.Constructive.CxZetaHalf166
import TDLean.Constructive.CxPhaseHalf166
import TDLean.Constructive.CxZetaHalf167
import TDLean.Constructive.CxPhaseHalf167
import TDLean.Constructive.CxZetaHalf1675
import TDLean.Constructive.CxPhaseHalf1675
import TDLean.Constructive.CxZetaHalf16875
import TDLean.Constructive.CxPhaseHalf16875
import TDLean.Constructive.CxZetaHalf16925
import TDLean.Constructive.CxPhaseHalf16925
import TDLean.Constructive.CxZetaHalf16975
import TDLean.Constructive.CxPhaseHalf16975
import TDLean.Constructive.CxZetaHalf17025
import TDLean.Constructive.CxPhaseHalf17025
import TDLean.Constructive.CxZetaHalf173
import TDLean.Constructive.CxPhaseHalf173
import TDLean.Constructive.CxZetaHalf1735
import TDLean.Constructive.CxPhaseHalf1735
import TDLean.Constructive.CxZetaHalf1745
import TDLean.Constructive.CxPhaseHalf1745
import TDLean.Constructive.CxZetaHalf175
import TDLean.Constructive.CxPhaseHalf175
import TDLean.Constructive.CxZetaHalf176
import TDLean.Constructive.CxPhaseHalf176
import TDLean.Constructive.CxZetaHalf1765
import TDLean.Constructive.CxPhaseHalf1765
import TDLean.Constructive.CxZetaHalf178
import TDLean.Constructive.CxPhaseHalf178
import TDLean.Constructive.CxZetaHalf1785
import TDLean.Constructive.CxPhaseHalf1785
import TDLean.Constructive.CxZetaHalf1795
import TDLean.Constructive.CxPhaseHalf1795
import TDLean.Constructive.CxZetaHalf180
import TDLean.Constructive.CxPhaseHalf180
import TDLean.Constructive.CxZetaHalf182
import TDLean.Constructive.CxPhaseHalf182
import TDLean.Constructive.CxZetaHalf1825
import TDLean.Constructive.CxPhaseHalf1825
import TDLean.Constructive.CxZetaHalf1845
import TDLean.Constructive.CxPhaseHalf1845
import TDLean.Constructive.CxZetaHalf185
import TDLean.Constructive.CxPhaseHalf185
import TDLean.Constructive.CxZetaHalf1855
import TDLean.Constructive.CxPhaseHalf1855
import TDLean.Constructive.CxZetaHalf186
import TDLean.Constructive.CxPhaseHalf186
import TDLean.Constructive.CxZetaHalf187
import TDLean.Constructive.CxPhaseHalf187
import TDLean.Constructive.CxZetaHalf1875
import TDLean.Constructive.CxPhaseHalf1875
import TDLean.Constructive.CxZetaHalf18925
import TDLean.Constructive.CxPhaseHalf18925
import TDLean.Constructive.CxZetaHalf18975
import TDLean.Constructive.CxPhaseHalf18975
import TDLean.Constructive.CxZetaHalf19175
import TDLean.Constructive.CxPhaseHalf19175
import TDLean.Constructive.CxZetaHalf19225
import TDLean.Constructive.CxPhaseHalf19225
import TDLean.Constructive.CxZetaHalf19275
import TDLean.Constructive.CxPhaseHalf19275
import TDLean.Constructive.CxZetaHalf1935
import TDLean.Constructive.CxPhaseHalf1935
import TDLean.Constructive.CxZetaHalf195
import TDLean.Constructive.CxPhaseHalf195
import TDLean.Constructive.CxZetaHalf19575
import TDLean.Constructive.CxPhaseHalf19575
import TDLean.Constructive.CxZetaHalf1965
import TDLean.Constructive.CxPhaseHalf1965
import TDLean.Constructive.CxZetaHalf19725
import TDLean.Constructive.CxPhaseHalf19725
import TDLean.Constructive.CxZetaHalf19775
import TDLean.Constructive.CxPhaseHalf19775
import TDLean.Constructive.CxZetaHalf19825
import TDLean.Constructive.CxPhaseHalf19825

namespace TDLean.Constructive

open Q

namespace Cx

abbrev zb101 : ZBox := ((⟨5411, 31250, by decide⟩, ⟨179819, 1000000, by decide⟩), (⟨-494713, 500000, by decide⟩, ⟨-982759, 1000000, by decide⟩))

theorem zline101_box : InZB (zLine (R.ofQ t101)) zb101 :=
  ⟨zeta_half101.1, zeta_half101.2.1, zeta_half101.2.2.1, zeta_half101.2.2.2⟩

/-- `Ξ(101) ≤ 0`: `phX(101) ≈ +1.002`. -/
theorem xi101_nonpos : R.Le (RXi (R.ofQ t101)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 14) phase_half101 zline101_box (by decide +kernel) (by decide +kernel)

abbrev zb1015 : ZBox := ((⟨273757, 1000000, by decide⟩, ⟨140161, 500000, by decide⟩), (⟨48303, 100000, by decide⟩, ⟨97919, 200000, by decide⟩))

theorem zline1015_box : InZB (zLine (R.ofQ t1015)) zb1015 :=
  ⟨zeta_half1015.1, zeta_half1015.2.1, zeta_half1015.2.2.1, zeta_half1015.2.2.2⟩

/-- `Ξ(1015) ≥ 0`: `phX(1015) ≈ -0.560`. -/
theorem xi1015_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1015)) :=
  xi_nonneg_of_boxes (m := 0) (k := 14) phase_half1015 zline1015_box (by decide +kernel) (by decide +kernel)

abbrev zb1035 : ZBox := ((⟨-88977, 1000000, by decide⟩, ⟨-20587, 250000, by decide⟩), (⟨-50769, 100000, by decide⟩, ⟨-501061, 1000000, by decide⟩))

theorem zline1035_box : InZB (zLine (R.ofQ t1035)) zb1035 :=
  ⟨zeta_half1035.1, zeta_half1035.2.1, zeta_half1035.2.2.1, zeta_half1035.2.2.2⟩

/-- `Ξ(1035) ≥ 0`: `phX(1035) ≈ -0.512`. -/
theorem xi1035_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1035)) :=
  xi_nonneg_of_boxes (m := 0) (k := 14) phase_half1035 zline1035_box (by decide +kernel) (by decide +kernel)

abbrev zb104 : ZBox := ((⟨403647, 1000000, by decide⟩, ⟨410407, 1000000, by decide⟩), (⟨340537, 1000000, by decide⟩, ⟨173649, 500000, by decide⟩))

theorem zline104_box : InZB (zLine (R.ofQ t104)) zb104 :=
  ⟨zeta_half104.1, zeta_half104.2.1, zeta_half104.2.2.1, zeta_half104.2.2.2⟩

/-- `Ξ(104) ≤ 0`: `phX(104) ≈ +0.533`. -/
theorem xi104_nonpos : R.Le (RXi (R.ofQ t104)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 14) phase_half104 zline104_box (by decide +kernel) (by decide +kernel)

abbrev zb10525 : ZBox := ((⟨171831, 1000000, by decide⟩, ⟨178459, 1000000, by decide⟩), (⟨-156567, 500000, by decide⟩, ⟨-153253, 500000, by decide⟩))

theorem zline10525_box : InZB (zLine (R.ofQ t10525)) zb10525 :=
  ⟨zeta_half10525.1, zeta_half10525.2.1, zeta_half10525.2.2.1, zeta_half10525.2.2.2⟩

/-- `Ξ(10525) ≤ 0`: `phX(10525) ≈ +0.356`. -/
theorem xi10525_nonpos : R.Le (RXi (R.ofQ t10525)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 15) phase_half10525 zline10525_box (by decide +kernel) (by decide +kernel)

abbrev zb10575 : ZBox := ((⟨10247, 100000, by decide⟩, ⟨109227, 1000000, by decide⟩), (⟨272531, 500000, by decide⟩, ⟨275909, 500000, by decide⟩))

theorem zline10575_box : InZB (zLine (R.ofQ t10575)) zb10575 :=
  ⟨zeta_half10575.1, zeta_half10575.2.1, zeta_half10575.2.2.1, zeta_half10575.2.2.2⟩

/-- `Ξ(10575) ≥ 0`: `phX(10575) ≈ -0.559`. -/
theorem xi10575_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t10575)) :=
  xi_nonneg_of_boxes (m := 0) (k := 15) phase_half10575 zline10575_box (by decide +kernel) (by decide +kernel)

abbrev zb107 : ZBox := ((⟨20951, 50000, by decide⟩, ⟨26617, 62500, by decide⟩), (⟨-176101, 1000000, by decide⟩, ⟨-169249, 1000000, by decide⟩))

theorem zline107_box : InZB (zLine (R.ofQ t107)) zb107 :=
  ⟨zeta_half107.1, zeta_half107.2.1, zeta_half107.2.2.1, zeta_half107.2.2.2⟩

/-- `Ξ(107) ≥ 0`: `phX(107) ≈ -0.456`. -/
theorem xi107_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t107)) :=
  xi_nonneg_of_boxes (m := 0) (k := 15) phase_half107 zline107_box (by decide +kernel) (by decide +kernel)

abbrev zb1075 : ZBox := ((⟨-259383, 500000, by decide⟩, ⟨-128003, 250000, by decide⟩), (⟨1002649, 1000000, by decide⟩, ⟨1009403, 1000000, by decide⟩))

theorem zline1075_box : InZB (zLine (R.ofQ t1075)) zb1075 :=
  ⟨zeta_half1075.1, zeta_half1075.2.1, zeta_half1075.2.2.1, zeta_half1075.2.2.2⟩

/-- `Ξ(1075) ≤ 0`: `phX(1075) ≈ +1.130`. -/
theorem xi1075_nonpos : R.Le (RXi (R.ofQ t1075)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 15) phase_half1075 zline1075_box (by decide +kernel) (by decide +kernel)

abbrev zb11075 : ZBox := ((⟨-100997, 200000, by decide⟩, ⟨-124519, 250000, by decide⟩), (⟨-77241, 250000, by decide⟩, ⟨-60411, 200000, by decide⟩))

theorem zline11075_box : InZB (zLine (R.ofQ t11075)) zb11075 :=
  ⟨zeta_half11075.1, zeta_half11075.2.1, zeta_half11075.2.2.1, zeta_half11075.2.2.2⟩

/-- `Ξ(11075) ≤ 0`: `phX(11075) ≈ +0.587`. -/
theorem xi11075_nonpos : R.Le (RXi (R.ofQ t11075)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 16) phase_half11075 zline11075_box (by decide +kernel) (by decide +kernel)

abbrev zb11125 : ZBox := ((⟨62111, 250000, by decide⟩, ⟨255257, 1000000, by decide⟩), (⟨-732, 15625, by decide⟩, ⟨-8007, 200000, by decide⟩))

theorem zline11125_box : InZB (zLine (R.ofQ t11125)) zb11125 :=
  ⟨zeta_half11125.1, zeta_half11125.2.1, zeta_half11125.2.2.1, zeta_half11125.2.2.2⟩

/-- `Ξ(11125) ≥ 0`: `phX(11125) ≈ -0.256`. -/
theorem xi11125_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t11125)) :=
  xi_nonneg_of_boxes (m := 0) (k := 16) phase_half11125 zline11125_box (by decide +kernel) (by decide +kernel)

abbrev zb11175 : ZBox := ((⟨91397, 1000000, by decide⟩, ⟨3073, 31250, by decide⟩), (⟨-120531, 1000000, by decide⟩, ⟨-14199, 125000, by decide⟩))

theorem zline11175_box : InZB (zLine (R.ofQ t11175)) zb11175 :=
  ⟨zeta_half11175.1, zeta_half11175.2.1, zeta_half11175.2.2.1, zeta_half11175.2.2.2⟩

/-- `Ξ(11175) ≥ 0`: `phX(11175) ≈ -0.151`. -/
theorem xi11175_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t11175)) :=
  xi_nonneg_of_boxes (m := 0) (k := 16) phase_half11175 zline11175_box (by decide +kernel) (by decide +kernel)

abbrev zb11225 : ZBox := ((⟨21077, 1000000, by decide⟩, ⟨27921, 1000000, by decide⟩), (⟨310961, 500000, by decide⟩, ⟨314383, 500000, by decide⟩))

theorem zline11225_box : InZB (zLine (R.ofQ t11225)) zb11225 :=
  ⟨zeta_half11225.1, zeta_half11225.2.1, zeta_half11225.2.2.1, zeta_half11225.2.2.2⟩

/-- `Ξ(11225) ≤ 0`: `phX(11225) ≈ +0.626`. -/
theorem xi11225_nonpos : R.Le (RXi (R.ofQ t11225)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 16) phase_half11225 zline11225_box (by decide +kernel) (by decide +kernel)

abbrev zb114 : ZBox := ((⟨212569, 500000, by decide⟩, ⟨432199, 1000000, by decide⟩), (⟨-333849, 500000, by decide⟩, ⟨-660637, 1000000, by decide⟩))

theorem zline114_box : InZB (zLine (R.ofQ t114)) zb114 :=
  ⟨zeta_half114.1, zeta_half114.2.1, zeta_half114.2.2.1, zeta_half114.2.2.2⟩

/-- `Ξ(114) ≤ 0`: `phX(114) ≈ +0.790`. -/
theorem xi114_nonpos : R.Le (RXi (R.ofQ t114)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 17) phase_half114 zline114_box (by decide +kernel) (by decide +kernel)

abbrev zb1145 : ZBox := ((⟨64711, 1000000, by decide⟩, ⟨71677, 1000000, by decide⟩), (⟨6903, 15625, by decide⟩, ⟨224379, 500000, by decide⟩))

theorem zline1145_box : InZB (zLine (R.ofQ t1145)) zb1145 :=
  ⟨zeta_half1145.1, zeta_half1145.2.1, zeta_half1145.2.2.1, zeta_half1145.2.2.2⟩

/-- `Ξ(1145) ≥ 0`: `phX(1145) ≈ -0.450`. -/
theorem xi1145_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1145)) :=
  xi_nonneg_of_boxes (m := 0) (k := 17) phase_half1145 zline1145_box (by decide +kernel) (by decide +kernel)

abbrev zb116 : ZBox := ((⟨470623, 1000000, by decide⟩, ⟨477743, 1000000, by decide⟩), (⟨-228527, 500000, by decide⟩, ⟨-224967, 500000, by decide⟩))

theorem zline116_box : InZB (zLine (R.ofQ t116)) zb116 :=
  ⟨zeta_half116.1, zeta_half116.2.1, zeta_half116.2.2.1, zeta_half116.2.2.2⟩

/-- `Ξ(116) ≥ 0`: `phX(116) ≈ -0.656`. -/
theorem xi116_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t116)) :=
  xi_nonneg_of_boxes (m := 0) (k := 17) phase_half116 zline116_box (by decide +kernel) (by decide +kernel)

abbrev zb1165 : ZBox := ((⟨-73013, 1000000, by decide⟩, ⟨-16497, 250000, by decide⟩), (⟨110381, 125000, by decide⟩, ⟨890073, 1000000, by decide⟩))

theorem zline1165_box : InZB (zLine (R.ofQ t1165)) zb1165 :=
  ⟨zeta_half1165.1, zeta_half1165.2.1, zeta_half1165.2.2.1, zeta_half1165.2.2.2⟩

/-- `Ξ(1165) ≤ 0`: `phX(1165) ≈ +0.889`. -/
theorem xi1165_nonpos : R.Le (RXi (R.ofQ t1165)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 17) phase_half1165 zline1165_box (by decide +kernel) (by decide +kernel)

abbrev zb1185 : ZBox := ((⟨158307, 500000, by decide⟩, ⟨161849, 500000, by decide⟩), (⟨-214281, 200000, by decide⟩, ⟨-1064321, 1000000, by decide⟩))

theorem zline1185_box : InZB (zLine (R.ofQ t1185)) zb1185 :=
  ⟨zeta_half1185.1, zeta_half1185.2.1, zeta_half1185.2.2.1, zeta_half1185.2.2.2⟩

/-- `Ξ(1185) ≤ 0`: `phX(1185) ≈ +1.115`. -/
theorem xi1185_nonpos : R.Le (RXi (R.ofQ t1185)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 18) phase_half1185 zline1185_box (by decide +kernel) (by decide +kernel)

abbrev zb119 : ZBox := ((⟨169091, 500000, by decide⟩, ⟨34539, 100000, by decide⟩), (⟨715823, 1000000, by decide⟩, ⟨72303, 100000, by decide⟩))

theorem zline119_box : InZB (zLine (R.ofQ t119)) zb119 :=
  ⟨zeta_half119.1, zeta_half119.2.1, zeta_half119.2.2.1, zeta_half119.2.2.2⟩

/-- `Ξ(119) ≥ 0`: `phX(119) ≈ -0.796`. -/
theorem xi119_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t119)) :=
  xi_nonneg_of_boxes (m := 0) (k := 18) phase_half119 zline119_box (by decide +kernel) (by decide +kernel)

abbrev zb121 : ZBox := ((⟨-7547, 31250, by decide⟩, ⟨-234239, 1000000, by decide⟩), (⟨-464683, 500000, by decide⟩, ⟨-461051, 500000, by decide⟩))

theorem zline121_box : InZB (zLine (R.ofQ t121)) zb121 :=
  ⟨zeta_half121.1, zeta_half121.2.1, zeta_half121.2.2.1, zeta_half121.2.2.2⟩

/-- `Ξ(121) ≥ 0`: `phX(121) ≈ -0.956`. -/
theorem xi121_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t121)) :=
  xi_nonneg_of_boxes (m := 0) (k := 18) phase_half121 zline121_box (by decide +kernel) (by decide +kernel)

abbrev zb1215 : ZBox := ((⟨229177, 1000000, by decide⟩, ⟨236349, 1000000, by decide⟩), (⟨3717, 25000, by decide⟩, ⟨155851, 1000000, by decide⟩))

theorem zline1215_box : InZB (zLine (R.ofQ t1215)) zb1215 :=
  ⟨zeta_half1215.1, zeta_half1215.2.1, zeta_half1215.2.2.1, zeta_half1215.2.2.2⟩

/-- `Ξ(1215) ≤ 0`: `phX(1215) ≈ +0.278`. -/
theorem xi1215_nonpos : R.Le (RXi (R.ofQ t1215)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 18) phase_half1215 zline1215_box (by decide +kernel) (by decide +kernel)

abbrev zb12275 : ZBox := ((⟨42719, 500000, by decide⟩, ⟨92699, 1000000, by decide⟩), (⟨-29609, 100000, by decide⟩, ⟨-288829, 1000000, by decide⟩))

theorem zline12275_box : InZB (zLine (R.ofQ t12275)) zb12275 :=
  ⟨zeta_half12275.1, zeta_half12275.2.1, zeta_half12275.2.2.1, zeta_half12275.2.2.2⟩

/-- `Ξ(12275) ≤ 0`: `phX(12275) ≈ +0.306`. -/
theorem xi12275_nonpos : R.Le (RXi (R.ofQ t12275)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 19) phase_half12275 zline12275_box (by decide +kernel) (by decide +kernel)

abbrev zb12325 : ZBox := ((⟨91543, 500000, by decide⟩, ⟨11891, 62500, by decide⟩), (⟨192441, 500000, by decide⟩, ⟨98013, 250000, by decide⟩))

theorem zline12325_box : InZB (zLine (R.ofQ t12325)) zb12325 :=
  ⟨zeta_half12325.1, zeta_half12325.2.1, zeta_half12325.2.2.1, zeta_half12325.2.2.2⟩

/-- `Ξ(12325) ≥ 0`: `phX(12325) ≈ -0.431`. -/
theorem xi12325_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t12325)) :=
  xi_nonneg_of_boxes (m := 0) (k := 19) phase_half12325 zline12325_box (by decide +kernel) (by decide +kernel)

abbrev zb124 : ZBox := ((⟨468361, 1000000, by decide⟩, ⟨475711, 1000000, by decide⟩), (⟨-211, 200000, by decide⟩, ⟨1259, 200000, by decide⟩))

theorem zline124_box : InZB (zLine (R.ofQ t124)) zb124 :=
  ⟨zeta_half124.1, zeta_half124.2.1, zeta_half124.2.2.1, zeta_half124.2.2.2⟩

/-- `Ξ(124) ≥ 0`: `phX(124) ≈ -0.472`. -/
theorem xi124_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t124)) :=
  xi_nonneg_of_boxes (m := 0) (k := 19) phase_half124 zline124_box (by decide +kernel) (by decide +kernel)

abbrev zb1245 : ZBox := ((⟨-122389, 250000, by decide⟩, ⟨-241149, 500000, by decide⟩), (⟨440557, 1000000, by decide⟩, ⟨89563, 200000, by decide⟩))

theorem zline1245_box : InZB (zLine (R.ofQ t1245)) zb1245 :=
  ⟨zeta_half1245.1, zeta_half1245.2.1, zeta_half1245.2.2.1, zeta_half1245.2.2.2⟩

/-- `Ξ(1245) ≤ 0`: `phX(1245) ≈ +0.658`. -/
theorem xi1245_nonpos : R.Le (RXi (R.ofQ t1245)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 19) phase_half1245 zline1245_box (by decide +kernel) (by decide +kernel)

abbrev zb12725 : ZBox := ((⟨-168987, 1000000, by decide⟩, ⟨-80851, 500000, by decide⟩), (⟨-275241, 250000, by decide⟩, ⟨-1093679, 1000000, by decide⟩))

theorem zline12725_box : InZB (zLine (R.ofQ t12725)) zb12725 :=
  ⟨zeta_half12725.1, zeta_half12725.2.1, zeta_half12725.2.2.1, zeta_half12725.2.2.2⟩

/-- `Ξ(12725) ≤ 0`: `phX(12725) ≈ +1.110`. -/
theorem xi12725_nonpos : R.Le (RXi (R.ofQ t12725)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 20) phase_half12725 zline12725_box (by decide +kernel) (by decide +kernel)

abbrev zb12775 : ZBox := ((⟨329067, 500000, by decide⟩, ⟨665537, 1000000, by decide⟩), (⟨519211, 1000000, by decide⟩, ⟨526613, 1000000, by decide⟩))

theorem zline12775_box : InZB (zLine (R.ofQ t12775)) zb12775 :=
  ⟨zeta_half12775.1, zeta_half12775.2.1, zeta_half12775.2.2.1, zeta_half12775.2.2.2⟩

/-- `Ξ(12775) ≥ 0`: `phX(12775) ≈ -0.843`. -/
theorem xi12775_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t12775)) :=
  xi_nonneg_of_boxes (m := 0) (k := 20) phase_half12775 zline12775_box (by decide +kernel) (by decide +kernel)

abbrev zb1295 : ZBox := ((⟨-38729, 500000, by decide⟩, ⟨-35029, 500000, by decide⟩), (⟨-177127, 1000000, by decide⟩, ⟨-169727, 1000000, by decide⟩))

theorem zline1295_box : InZB (zLine (R.ofQ t1295)) zb1295 :=
  ⟨zeta_half1295.1, zeta_half1295.2.1, zeta_half1295.2.2.1, zeta_half1295.2.2.2⟩

/-- `Ξ(1295) ≥ 0`: `phX(1295) ≈ -0.188`. -/
theorem xi1295_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1295)) :=
  xi_nonneg_of_boxes (m := 0) (k := 20) phase_half1295 zline1295_box (by decide +kernel) (by decide +kernel)

abbrev zb130 : ZBox := ((⟨36019, 50000, by decide⟩, ⟨363949, 500000, by decide⟩), (⟨6249, 20000, by decide⟩, ⟨9999, 31250, by decide⟩))

theorem zline130_box : InZB (zLine (R.ofQ t130)) zb130 :=
  ⟨zeta_half130.1, zeta_half130.2.1, zeta_half130.2.2.1, zeta_half130.2.2.2⟩

/-- `Ξ(130) ≤ 0`: `phX(130) ≈ +0.790`. -/
theorem xi130_nonpos : R.Le (RXi (R.ofQ t130)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 20) phase_half130 zline130_box (by decide +kernel) (by decide +kernel)

abbrev zb131 : ZBox := ((⟨84869, 1000000, by decide⟩, ⟨46207, 500000, by decide⟩), (⟨-180129, 1000000, by decide⟩, ⟨-21573, 125000, by decide⟩))

theorem zline131_box : InZB (zLine (R.ofQ t131)) zb131 :=
  ⟨zeta_half131.1, zeta_half131.2.1, zeta_half131.2.2.1, zeta_half131.2.2.2⟩

/-- `Ξ(131) ≤ 0`: `phX(131) ≈ +0.197`. -/
theorem xi131_nonpos : R.Le (RXi (R.ofQ t131)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 21) phase_half131 zline131_box (by decide +kernel) (by decide +kernel)

abbrev zb1315 : ZBox := ((⟨35879, 125000, by decide⟩, ⟨294487, 1000000, by decide⟩), (⟨478197, 500000, by decide⟩, ⟨19277, 20000, by decide⟩))

theorem zline1315_box : InZB (zLine (R.ofQ t1315)) zb1315 :=
  ⟨zeta_half1315.1, zeta_half1315.2.1, zeta_half1315.2.2.1, zeta_half1315.2.2.2⟩

/-- `Ξ(1315) ≥ 0`: `phX(1315) ≈ -1.003`. -/
theorem xi1315_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1315)) :=
  xi_nonneg_of_boxes (m := 0) (k := 21) phase_half1315 zline1315_box (by decide +kernel) (by decide +kernel)

abbrev zb13325 : ZBox := ((⟨104173, 1000000, by decide⟩, ⟨111627, 1000000, by decide⟩), (⟨-594127, 1000000, by decide⟩, ⟨-586673, 1000000, by decide⟩))

theorem zline13325_box : InZB (zLine (R.ofQ t13325)) zb13325 :=
  ⟨zeta_half13325.1, zeta_half13325.2.1, zeta_half13325.2.2.1, zeta_half13325.2.2.2⟩

/-- `Ξ(13325) ≥ 0`: `phX(13325) ≈ -0.600`. -/
theorem xi13325_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t13325)) :=
  xi_nonneg_of_boxes (m := 0) (k := 21) phase_half13325 zline13325_box (by decide +kernel) (by decide +kernel)

abbrev zb13375 : ZBox := ((⟨138003, 500000, by decide⟩, ⟨11343, 40000, by decide⟩), (⟨210113, 500000, by decide⟩, ⟨85559, 200000, by decide⟩))

theorem zline13375_box : InZB (zLine (R.ofQ t13375)) zb13375 :=
  ⟨zeta_half13375.1, zeta_half13375.2.1, zeta_half13375.2.2.1, zeta_half13375.2.2.2⟩

/-- `Ξ(13375) ≤ 0`: `phX(13375) ≈ +0.508`. -/
theorem xi13375_nonpos : R.Le (RXi (R.ofQ t13375)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 21) phase_half13375 zline13375_box (by decide +kernel) (by decide +kernel)

abbrev zb1345 : ZBox := ((⟨570291, 1000000, by decide⟩, ⟨577829, 1000000, by decide⟩), (⟨-96617, 1000000, by decide⟩, ⟨-44539, 500000, by decide⟩))

theorem zline1345_box : InZB (zLine (R.ofQ t1345)) zb1345 :=
  ⟨zeta_half1345.1, zeta_half1345.2.1, zeta_half1345.2.2.1, zeta_half1345.2.2.2⟩

/-- `Ξ(1345) ≤ 0`: `phX(1345) ≈ +0.582`. -/
theorem xi1345_nonpos : R.Le (RXi (R.ofQ t1345)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 22) phase_half1345 zline1345_box (by decide +kernel) (by decide +kernel)

abbrev zb135 : ZBox := ((⟨-478767, 1000000, by decide⟩, ⟨-471113, 1000000, by decide⟩), (⟨628689, 1000000, by decide⟩, ⟨79543, 125000, by decide⟩))

theorem zline135_box : InZB (zLine (R.ofQ t135)) zb135 :=
  ⟨zeta_half135.1, zeta_half135.2.1, zeta_half135.2.2.1, zeta_half135.2.2.2⟩

/-- `Ξ(135) ≥ 0`: `phX(135) ≈ -0.791`. -/
theorem xi135_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t135)) :=
  xi_nonneg_of_boxes (m := 0) (k := 22) phase_half135 zline135_box (by decide +kernel) (by decide +kernel)

abbrev zb138 : ZBox := ((⟨-145829, 500000, by decide⟩, ⟨-283923, 1000000, by decide⟩), (⟨-66509, 250000, by decide⟩, ⟨-258301, 1000000, by decide⟩))

theorem zline138_box : InZB (zLine (R.ofQ t138)) zb138 :=
  ⟨zeta_half138.1, zeta_half138.2.1, zeta_half138.2.2.1, zeta_half138.2.2.2⟩

/-- `Ξ(138) ≥ 0`: `phX(138) ≈ -0.389`. -/
theorem xi138_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t138)) :=
  xi_nonneg_of_boxes (m := 0) (k := 22) phase_half138 zline138_box (by decide +kernel) (by decide +kernel)

abbrev zb1385 : ZBox := ((⟨182013, 200000, by decide⟩, ⟨917713, 1000000, by decide⟩), (⟨-34877, 1000000, by decide⟩, ⟨-27229, 1000000, by decide⟩))

theorem zline1385_box : InZB (zLine (R.ofQ t1385)) zb1385 :=
  ⟨zeta_half1385.1, zeta_half1385.2.1, zeta_half1385.2.2.1, zeta_half1385.2.2.2⟩

/-- `Ξ(1385) ≤ 0`: `phX(1385) ≈ +0.914`. -/
theorem xi1385_nonpos : R.Le (RXi (R.ofQ t1385)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 22) phase_half1385 zline1385_box (by decide +kernel) (by decide +kernel)

abbrev zb1395 : ZBox := ((⟨-8819, 1000000, by decide⟩, ⟨-143, 125000, by decide⟩), (⟨-43767, 100000, by decide⟩, ⟨-85999, 200000, by decide⟩))

theorem zline1395_box : InZB (zLine (R.ofQ t1395)) zb1395 :=
  ⟨zeta_half1395.1, zeta_half1395.2.1, zeta_half1395.2.2.1, zeta_half1395.2.2.2⟩

/-- `Ξ(1395) ≤ 0`: `phX(1395) ≈ +0.434`. -/
theorem xi1395_nonpos : R.Le (RXi (R.ofQ t1395)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 23) phase_half1395 zline1395_box (by decide +kernel) (by decide +kernel)

abbrev zb140 : ZBox := ((⟨299689, 1000000, by decide⟩, ⟨307477, 1000000, by decide⟩), (⟨74681, 250000, by decide⟩, ⟨19157, 62500, by decide⟩))

theorem zline140_box : InZB (zLine (R.ofQ t140)) zb140 :=
  ⟨zeta_half140.1, zeta_half140.2.1, zeta_half140.2.2.1, zeta_half140.2.2.2⟩

/-- `Ξ(140) ≥ 0`: `phX(140) ≈ -0.429`. -/
theorem xi140_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t140)) :=
  xi_nonneg_of_boxes (m := 0) (k := 23) phase_half140 zline140_box (by decide +kernel) (by decide +kernel)

abbrev zb141 : ZBox := ((⟨165019, 1000000, by decide⟩, ⟨86417, 500000, by decide⟩), (⟨-167661, 1000000, by decide⟩, ⟨-79923, 500000, by decide⟩))

theorem zline141_box : InZB (zLine (R.ofQ t141)) zb141 :=
  ⟨zeta_half141.1, zeta_half141.2.1, zeta_half141.2.2.1, zeta_half141.2.2.2⟩

/-- `Ξ(141) ≥ 0`: `phX(141) ≈ -0.235`. -/
theorem xi141_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t141)) :=
  xi_nonneg_of_boxes (m := 0) (k := 23) phase_half141 zline141_box (by decide +kernel) (by decide +kernel)

abbrev zb1415 : ZBox := ((⟨-22591, 1000000, by decide⟩, ⟨-7431, 500000, by decide⟩), (⟨408721, 500000, by decide⟩, ⟨82517, 100000, by decide⟩))

theorem zline1415_box : InZB (zLine (R.ofQ t1415)) zb1415 :=
  ⟨zeta_half1415.1, zeta_half1415.2.1, zeta_half1415.2.2.1, zeta_half1415.2.2.2⟩

/-- `Ξ(1415) ≤ 0`: `phX(1415) ≈ +0.822`. -/
theorem xi1415_nonpos : R.Le (RXi (R.ofQ t1415)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 23) phase_half1415 zline1415_box (by decide +kernel) (by decide +kernel)

abbrev zb143 : ZBox := ((⟨291667, 1000000, by decide⟩, ⟨59907, 200000, by decide⟩), (⟨-11089, 40000, by decide⟩, ⟨-134679, 500000, by decide⟩))

theorem zline143_box : InZB (zLine (R.ofQ t143)) zb143 :=
  ⟨zeta_half143.1, zeta_half143.2.1, zeta_half143.2.2.1, zeta_half143.2.2.2⟩

/-- `Ξ(143) ≤ 0`: `phX(143) ≈ +0.403`. -/
theorem xi143_nonpos : R.Le (RXi (R.ofQ t143)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 24) phase_half143 zline143_box (by decide +kernel) (by decide +kernel)

abbrev zb1435 : ZBox := ((⟨-35577, 500000, by decide⟩, ⟨-15843, 250000, by decide⟩), (⟨195231, 125000, by decide⟩, ⟨1569631, 1000000, by decide⟩))

theorem zline1435_box : InZB (zLine (R.ofQ t1435)) zb1435 :=
  ⟨zeta_half1435.1, zeta_half1435.2.1, zeta_half1435.2.2.1, zeta_half1435.2.2.2⟩

/-- `Ξ(1435) ≥ 0`: `phX(1435) ≈ -1.567`. -/
theorem xi1435_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1435)) :=
  xi_nonneg_of_boxes (m := 0) (k := 24) phase_half1435 zline1435_box (by decide +kernel) (by decide +kernel)

abbrev zb14575 : ZBox := ((⟨-61353, 200000, by decide⟩, ⟨-149437, 500000, by decide⟩), (⟨-849893, 1000000, by decide⟩, ⟨-421001, 500000, by decide⟩))

theorem zline14575_box : InZB (zLine (R.ofQ t14575)) zb14575 :=
  ⟨zeta_half14575.1, zeta_half14575.2.1, zeta_half14575.2.2.1, zeta_half14575.2.2.2⟩

/-- `Ξ(14575) ≥ 0`: `phX(14575) ≈ -0.899`. -/
theorem xi14575_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t14575)) :=
  xi_nonneg_of_boxes (m := 0) (k := 24) phase_half14575 zline14575_box (by decide +kernel) (by decide +kernel)

abbrev zb14625 : ZBox := ((⟨311321, 500000, by decide⟩, ⟨630449, 1000000, by decide⟩), (⟨72883, 250000, by decide⟩, ⟨299339, 1000000, by decide⟩))

theorem zline14625_box : InZB (zLine (R.ofQ t14625)) zb14625 :=
  ⟨zeta_half14625.1, zeta_half14625.2.1, zeta_half14625.2.2.1, zeta_half14625.2.2.2⟩

/-- `Ξ(14625) ≤ 0`: `phX(14625) ≈ +0.693`. -/
theorem xi14625_nonpos : R.Le (RXi (R.ofQ t14625)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 24) phase_half14625 zline14625_box (by decide +kernel) (by decide +kernel)

abbrev zb147 : ZBox := ((⟨10972, 15625, by decide⟩, ⟨710181, 1000000, by decide⟩), (⟨-649641, 1000000, by decide⟩, ⟨-641669, 1000000, by decide⟩))

theorem zline147_box : InZB (zLine (R.ofQ t147)) zb147 :=
  ⟨zeta_half147.1, zeta_half147.2.1, zeta_half147.2.2.1, zeta_half147.2.2.2⟩

/-- `Ξ(147) ≤ 0`: `phX(147) ≈ +0.957`. -/
theorem xi147_nonpos : R.Le (RXi (R.ofQ t147)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 25) phase_half147 zline147_box (by decide +kernel) (by decide +kernel)

abbrev zb1475 : ZBox := ((⟨-13163, 1000000, by decide⟩, ⟨-211, 40000, by decide⟩), (⟨43541, 200000, by decide⟩, ⟨225593, 1000000, by decide⟩))

theorem zline1475_box : InZB (zLine (R.ofQ t1475)) zb1475 :=
  ⟨zeta_half1475.1, zeta_half1475.2.1, zeta_half1475.2.2.1, zeta_half1475.2.2.2⟩

/-- `Ξ(1475) ≥ 0`: `phX(1475) ≈ -0.222`. -/
theorem xi1475_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1475)) :=
  xi_nonneg_of_boxes (m := 0) (k := 25) phase_half1475 zline1475_box (by decide +kernel) (by decide +kernel)

abbrev zb14975 : ZBox := ((⟨-45577, 200000, by decide⟩, ⟨-219889, 1000000, by decide⟩), (⟨-571429, 1000000, by decide⟩, ⟨-281717, 500000, by decide⟩))

theorem zline14975_box : InZB (zLine (R.ofQ t14975)) zb14975 :=
  ⟨zeta_half14975.1, zeta_half14975.2.1, zeta_half14975.2.2.1, zeta_half14975.2.2.2⟩

/-- `Ξ(14975) ≥ 0`: `phX(14975) ≈ -0.610`. -/
theorem xi14975_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t14975)) :=
  xi_nonneg_of_boxes (m := 0) (k := 25) phase_half14975 zline14975_box (by decide +kernel) (by decide +kernel)

abbrev zb15025 : ZBox := ((⟨229569, 1000000, by decide⟩, ⟨237481, 1000000, by decide⟩), (⟨95267, 1000000, by decide⟩, ⟨103179, 1000000, by decide⟩))

theorem zline15025_box : InZB (zLine (R.ofQ t15025)) zb15025 :=
  ⟨zeta_half15025.1, zeta_half15025.2.1, zeta_half15025.2.2.1, zeta_half15025.2.2.2⟩

/-- `Ξ(15025) ≤ 0`: `phX(15025) ≈ +0.254`. -/
theorem xi15025_nonpos : R.Le (RXi (R.ofQ t15025)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 25) phase_half15025 zline15025_box (by decide +kernel) (by decide +kernel)

abbrev zb15075 : ZBox := ((⟨13019, 62500, by decide⟩, ⟨8653, 40000, by decide⟩), (⟨-91831, 1000000, by decide⟩, ⟨-8381, 100000, by decide⟩))

theorem zline15075_box : InZB (zLine (R.ofQ t15075)) zb15075 :=
  ⟨zeta_half15075.1, zeta_half15075.2.1, zeta_half15075.2.2.1, zeta_half15075.2.2.2⟩

/-- `Ξ(15075) ≤ 0`: `phX(15075) ≈ +0.230`. -/
theorem xi15075_nonpos : R.Le (RXi (R.ofQ t15075)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 26) phase_half15075 zline15075_box (by decide +kernel) (by decide +kernel)

abbrev zb15125 : ZBox := ((⟨-11983, 50000, by decide⟩, ⟨-115861, 500000, by decide⟩), (⟨579781, 1000000, by decide⟩, ⟨587719, 1000000, by decide⟩))

theorem zline15125_box : InZB (zLine (R.ofQ t15125)) zb15125 :=
  ⟨zeta_half15125.1, zeta_half15125.2.1, zeta_half15125.2.2.1, zeta_half15125.2.2.2⟩

/-- `Ξ(15125) ≥ 0`: `phX(15125) ≈ -0.630`. -/
theorem xi15125_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t15125)) :=
  xi_nonneg_of_boxes (m := 0) (k := 26) phase_half15125 zline15125_box (by decide +kernel) (by decide +kernel)

abbrev zb15275 : ZBox := ((⟨464677, 500000, by decide⟩, ⟨937427, 1000000, by decide⟩), (⟨-437721, 1000000, by decide⟩, ⟨-429649, 1000000, by decide⟩))

theorem zline15275_box : InZB (zLine (R.ofQ t15275)) zb15275 :=
  ⟨zeta_half15275.1, zeta_half15275.2.1, zeta_half15275.2.2.1, zeta_half15275.2.2.2⟩

/-- `Ξ(15275) ≥ 0`: `phX(15275) ≈ -1.029`. -/
theorem xi15275_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t15275)) :=
  xi_nonneg_of_boxes (m := 0) (k := 26) phase_half15275 zline15275_box (by decide +kernel) (by decide +kernel)

abbrev zb15325 : ZBox := ((⟨-340857, 1000000, by decide⟩, ⟨-332867, 1000000, by decide⟩), (⟨191063, 200000, by decide⟩, ⟨192661, 200000, by decide⟩))

theorem zline15325_box : InZB (zLine (R.ofQ t15325)) zb15325 :=
  ⟨zeta_half15325.1, zeta_half15325.2.1, zeta_half15325.2.2.1, zeta_half15325.2.2.2⟩

/-- `Ξ(15325) ≤ 0`: `phX(15325) ≈ +1.017`. -/
theorem xi15325_nonpos : R.Le (RXi (R.ofQ t15325)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 26) phase_half15325 zline15325_box (by decide +kernel) (by decide +kernel)

abbrev zb156 : ZBox := ((⟨-75673, 250000, by decide⟩, ⟨-294489, 1000000, by decide⟩), (⟨-57283, 250000, by decide⟩, ⟨-22093, 100000, by decide⟩))

theorem zline156_box : InZB (zLine (R.ofQ t156)) zb156 :=
  ⟨zeta_half156.1, zeta_half156.2.1, zeta_half156.2.2.1, zeta_half156.2.2.2⟩

/-- `Ξ(156) ≤ 0`: `phX(156) ≈ +0.374`. -/
theorem xi156_nonpos : R.Le (RXi (R.ofQ t156)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 27) phase_half156 zline156_box (by decide +kernel) (by decide +kernel)

abbrev zb1565 : ZBox := ((⟨423501, 500000, by decide⟩, ⟨855123, 1000000, by decide⟩), (⟨-34823, 250000, by decide⟩, ⟨-131171, 1000000, by decide⟩))

theorem zline1565_box : InZB (zLine (R.ofQ t1565)) zb1565 :=
  ⟨zeta_half1565.1, zeta_half1565.2.1, zeta_half1565.2.2.1, zeta_half1565.2.2.2⟩

/-- `Ξ(1565) ≥ 0`: `phX(1565) ≈ -0.862`. -/
theorem xi1565_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1565)) :=
  xi_nonneg_of_boxes (m := 0) (k := 27) phase_half1565 zline1565_box (by decide +kernel) (by decide +kernel)

abbrev zb1575 : ZBox := ((⟨-9429, 250000, by decide⟩, ⟨-2957, 100000, by decide⟩), (⟨-86779, 500000, by decide⟩, ⟨-41353, 250000, by decide⟩))

theorem zline1575_box : InZB (zLine (R.ofQ t1575)) zb1575 :=
  ⟨zeta_half1575.1, zeta_half1575.2.1, zeta_half1575.2.2.1, zeta_half1575.2.2.2⟩

/-- `Ξ(1575) ≥ 0`: `phX(1575) ≈ -0.173`. -/
theorem xi1575_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1575)) :=
  xi_nonneg_of_boxes (m := 0) (k := 27) phase_half1575 zline1575_box (by decide +kernel) (by decide +kernel)

abbrev zb158 : ZBox := ((⟨94299, 200000, by decide⟩, ⟨119937, 250000, by decide⟩), (⟨300079, 1000000, by decide⟩, ⟨77083, 250000, by decide⟩))

theorem zline158_box : InZB (zLine (R.ofQ t158)) zb158 :=
  ⟨zeta_half158.1, zeta_half158.2.1, zeta_half158.2.2.1, zeta_half158.2.2.2⟩

/-- `Ξ(158) ≤ 0`: `phX(158) ≈ +0.565`. -/
theorem xi158_nonpos : R.Le (RXi (R.ofQ t158)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 27) phase_half158 zline158_box (by decide +kernel) (by decide +kernel)

abbrev zb1585 : ZBox := ((⟨21561, 40000, by decide⟩, ⟨136799, 250000, by decide⟩), (⟨-135571, 1000000, by decide⟩, ⟨-637, 5000, by decide⟩))

theorem zline1585_box : InZB (zLine (R.ofQ t1585)) zb1585 :=
  ⟨zeta_half1585.1, zeta_half1585.2.1, zeta_half1585.2.2.1, zeta_half1585.2.2.2⟩

/-- `Ξ(1585) ≤ 0`: `phX(1585) ≈ +0.559`. -/
theorem xi1585_nonpos : R.Le (RXi (R.ofQ t1585)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 28) phase_half1585 zline1585_box (by decide +kernel) (by decide +kernel)

abbrev zb159 : ZBox := ((⟨-88831, 500000, by decide⟩, ⟨-21173, 125000, by decide⟩), (⟨147403, 500000, by decide⟩, ⟨75771, 250000, by decide⟩))

theorem zline159_box : InZB (zLine (R.ofQ t159)) zb159 :=
  ⟨zeta_half159.1, zeta_half159.2.1, zeta_half159.2.2.1, zeta_half159.2.2.2⟩

/-- `Ξ(159) ≥ 0`: `phX(159) ≈ -0.346`. -/
theorem xi159_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t159)) :=
  xi_nonneg_of_boxes (m := 0) (k := 28) phase_half159 zline159_box (by decide +kernel) (by decide +kernel)

abbrev zb161 : ZBox := ((⟨138183, 500000, by decide⟩, ⟨142347, 500000, by decide⟩), (⟨-615541, 1000000, by decide⟩, ⟨-607213, 1000000, by decide⟩))

theorem zline161_box : InZB (zLine (R.ofQ t161)) zb161 :=
  ⟨zeta_half161.1, zeta_half161.2.1, zeta_half161.2.2.1, zeta_half161.2.2.2⟩

/-- `Ξ(161) ≥ 0`: `phX(161) ≈ -0.673`. -/
theorem xi161_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t161)) :=
  xi_nonneg_of_boxes (m := 0) (k := 28) phase_half161 zline161_box (by decide +kernel) (by decide +kernel)

abbrev zb1615 : ZBox := ((⟨12209, 31250, by decide⟩, ⟨79787, 200000, by decide⟩), (⟨245319, 250000, by decide⟩, ⟨989523, 1000000, by decide⟩))

theorem zline1615_box : InZB (zLine (R.ofQ t1615)) zb1615 :=
  ⟨zeta_half1615.1, zeta_half1615.2.1, zeta_half1615.2.2.1, zeta_half1615.2.2.2⟩

/-- `Ξ(1615) ≤ 0`: `phX(1615) ≈ +1.062`. -/
theorem xi1615_nonpos : R.Le (RXi (R.ofQ t1615)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 28) phase_half1615 zline1615_box (by decide +kernel) (by decide +kernel)

abbrev zb163 : ZBox := ((⟨35557, 1000000, by decide⟩, ⟨21967, 500000, by decide⟩), (⟨-24659, 200000, by decide⟩, ⟨-114917, 1000000, by decide⟩))

theorem zline163_box : InZB (zLine (R.ofQ t163)) zb163 :=
  ⟨zeta_half163.1, zeta_half163.2.1, zeta_half163.2.2.1, zeta_half163.2.2.2⟩

/-- `Ξ(163) ≤ 0`: `phX(163) ≈ +0.126`. -/
theorem xi163_nonpos : R.Le (RXi (R.ofQ t163)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 29) phase_half163 zline163_box (by decide +kernel) (by decide +kernel)

abbrev zb1635 : ZBox := ((⟨912253, 1000000, by decide⟩, ⟨18411, 20000, by decide⟩), (⟨68183, 40000, by decide⟩, ⟨214109, 125000, by decide⟩))

theorem zline1635_box : InZB (zLine (R.ofQ t1635)) zb1635 :=
  ⟨zeta_half1635.1, zeta_half1635.2.1, zeta_half1635.2.2.1, zeta_half1635.2.2.2⟩

/-- `Ξ(1635) ≥ 0`: `phX(1635) ≈ -1.939`. -/
theorem xi1635_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1635)) :=
  xi_nonneg_of_boxes (m := 0) (k := 29) phase_half1635 zline1635_box (by decide +kernel) (by decide +kernel)

abbrev zb1655 : ZBox := ((⟨-77829, 1000000, by decide⟩, ⟨-34741, 500000, by decide⟩), (⟨-108277, 1000000, by decide⟩, ⟨-9993, 100000, by decide⟩))

theorem zline1655_box : InZB (zLine (R.ofQ t1655)) zb1655 :=
  ⟨zeta_half1655.1, zeta_half1655.2.1, zeta_half1655.2.2.1, zeta_half1655.2.2.2⟩

/-- `Ξ(1655) ≥ 0`: `phX(1655) ≈ -0.128`. -/
theorem xi1655_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1655)) :=
  xi_nonneg_of_boxes (m := 0) (k := 29) phase_half1655 zline1655_box (by decide +kernel) (by decide +kernel)

abbrev zb166 : ZBox := ((⟨587221, 500000, by decide⟩, ⟨591447, 500000, by decide⟩), (⟨158203, 1000000, by decide⟩, ⟨33331, 200000, by decide⟩))

theorem zline166_box : InZB (zLine (R.ofQ t166)) zb166 :=
  ⟨zeta_half166.1, zeta_half166.2.1, zeta_half166.2.2.1, zeta_half166.2.2.2⟩

/-- `Ξ(166) ≤ 0`: `phX(166) ≈ +1.190`. -/
theorem xi166_nonpos : R.Le (RXi (R.ofQ t166)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 29) phase_half166 zline166_box (by decide +kernel) (by decide +kernel)

abbrev zb167 : ZBox := ((⟨13421, 500000, by decide⟩, ⟨35317, 1000000, by decide⟩), (⟨-113159, 250000, by decide⟩, ⟨-444161, 1000000, by decide⟩))

theorem zline167_box : InZB (zLine (R.ofQ t167)) zb167 :=
  ⟨zeta_half167.1, zeta_half167.2.1, zeta_half167.2.2.1, zeta_half167.2.2.2⟩

/-- `Ξ(167) ≤ 0`: `phX(167) ≈ +0.449`. -/
theorem xi167_nonpos : R.Le (RXi (R.ofQ t167)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 30) phase_half167 zline167_box (by decide +kernel) (by decide +kernel)

abbrev zb1675 : ZBox := ((⟨15293, 31250, by decide⟩, ⟨124443, 250000, by decide⟩), (⟨104867, 200000, by decide⟩, ⟨532731, 1000000, by decide⟩))

theorem zline1675_box : InZB (zLine (R.ofQ t1675)) zb1675 :=
  ⟨zeta_half1675.1, zeta_half1675.2.1, zeta_half1675.2.2.1, zeta_half1675.2.2.2⟩

/-- `Ξ(1675) ≥ 0`: `phX(1675) ≈ -0.723`. -/
theorem xi1675_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1675)) :=
  xi_nonneg_of_boxes (m := 0) (k := 30) phase_half1675 zline1675_box (by decide +kernel) (by decide +kernel)

abbrev zb16875 : ZBox := ((⟨3877, 20000, by decide⟩, ⟨101161, 500000, by decide⟩), (⟨-114241, 200000, by decide⟩, ⟨-562733, 1000000, by decide⟩))

theorem zline16875_box : InZB (zLine (R.ofQ t16875)) zb16875 :=
  ⟨zeta_half16875.1, zeta_half16875.2.1, zeta_half16875.2.2.1, zeta_half16875.2.2.2⟩

/-- `Ξ(16875) ≥ 0`: `phX(16875) ≈ -0.601`. -/
theorem xi16875_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t16875)) :=
  xi_nonneg_of_boxes (m := 0) (k := 30) phase_half16875 zline16875_box (by decide +kernel) (by decide +kernel)

abbrev zb16925 : ZBox := ((⟨5843, 62500, by decide⟩, ⟨50941, 500000, by decide⟩), (⟨90169, 500000, by decide⟩, ⟨47183, 250000, by decide⟩))

theorem zline16925_box : InZB (zLine (R.ofQ t16925)) zb16925 :=
  ⟨zeta_half16925.1, zeta_half16925.2.1, zeta_half16925.2.2.1, zeta_half16925.2.2.2⟩

/-- `Ξ(16925) ≤ 0`: `phX(16925) ≈ +0.209`. -/
theorem xi16925_nonpos : R.Le (RXi (R.ofQ t16925)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 30) phase_half16925 zline16925_box (by decide +kernel) (by decide +kernel)

abbrev zb16975 : ZBox := ((⟨119333, 500000, by decide⟩, ⟨247163, 1000000, by decide⟩), (⟨60407, 1000000, by decide⟩, ⟨8613, 125000, by decide⟩))

theorem zline16975_box : InZB (zLine (R.ofQ t16975)) zb16975 :=
  ⟨zeta_half16975.1, zeta_half16975.2.1, zeta_half16975.2.2.1, zeta_half16975.2.2.2⟩

/-- `Ξ(16975) ≤ 0`: `phX(16975) ≈ +0.251`. -/
theorem xi16975_nonpos : R.Le (RXi (R.ofQ t16975)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 30) phase_half16975 zline16975_box (by decide +kernel) (by decide +kernel)

abbrev zb17025 : ZBox := ((⟨-807173, 1000000, by decide⟩, ⟨-399377, 500000, by decide⟩), (⟨504067, 1000000, by decide⟩, ⟨256243, 500000, by decide⟩))

theorem zline17025_box : InZB (zLine (R.ofQ t17025)) zb17025 :=
  ⟨zeta_half17025.1, zeta_half17025.2.1, zeta_half17025.2.2.1, zeta_half17025.2.2.2⟩

/-- `Ξ(17025) ≥ 0`: `phX(17025) ≈ -0.950`. -/
theorem xi17025_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t17025)) :=
  xi_nonneg_of_boxes (m := 0) (k := 31) phase_half17025 zline17025_box (by decide +kernel) (by decide +kernel)

abbrev zb173 : ZBox := ((⟨-691291, 1000000, by decide⟩, ⟨-68267, 100000, by decide⟩), (⟨-1630761, 1000000, by decide⟩, ⟨-1622141, 1000000, by decide⟩))

theorem zline173_box : InZB (zLine (R.ofQ t173)) zb173 :=
  ⟨zeta_half173.1, zeta_half173.2.1, zeta_half173.2.2.1, zeta_half173.2.2.2⟩

/-- `Ξ(173) ≥ 0`: `phX(173) ≈ -1.766`. -/
theorem xi173_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t173)) :=
  xi_nonneg_of_boxes (m := 0) (k := 31) phase_half173 zline173_box (by decide +kernel) (by decide +kernel)

abbrev zb1735 : ZBox := ((⟨267809, 1000000, by decide⟩, ⟨276351, 1000000, by decide⟩), (⟨46279, 500000, by decide⟩, ⟨1011, 10000, by decide⟩))

theorem zline1735_box : InZB (zLine (R.ofQ t1735)) zb1735 :=
  ⟨zeta_half1735.1, zeta_half1735.2.1, zeta_half1735.2.2.1, zeta_half1735.2.2.2⟩

/-- `Ξ(1735) ≤ 0`: `phX(1735) ≈ +0.289`. -/
theorem xi1735_nonpos : R.Le (RXi (R.ofQ t1735)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 31) phase_half1735 zline1735_box (by decide +kernel) (by decide +kernel)

abbrev zb1745 : ZBox := ((⟨136551, 1000000, by decide⟩, ⟨72559, 500000, by decide⟩), (⟨-550949, 1000000, by decide⟩, ⟨-271191, 500000, by decide⟩))

theorem zline1745_box : InZB (zLine (R.ofQ t1745)) zb1745 :=
  ⟨zeta_half1745.1, zeta_half1745.2.1, zeta_half1745.2.2.1, zeta_half1745.2.2.2⟩

/-- `Ξ(1745) ≤ 0`: `phX(1745) ≈ +0.565`. -/
theorem xi1745_nonpos : R.Le (RXi (R.ofQ t1745)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 32) phase_half1745 zline1745_box (by decide +kernel) (by decide +kernel)

abbrev zb175 : ZBox := ((⟨19117, 62500, by decide⟩, ⟨314541, 1000000, by decide⟩), (⟨117489, 250000, by decide⟩, ⟨14957, 31250, by decide⟩))

theorem zline175_box : InZB (zLine (R.ofQ t175)) zb175 :=
  ⟨zeta_half175.1, zeta_half175.2.1, zeta_half175.2.2.1, zeta_half175.2.2.2⟩

/-- `Ξ(175) ≥ 0`: `phX(175) ≈ -0.567`. -/
theorem xi175_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t175)) :=
  xi_nonneg_of_boxes (m := 0) (k := 32) phase_half175 zline175_box (by decide +kernel) (by decide +kernel)

abbrev zb176 : ZBox := ((⟨193887, 250000, by decide⟩, ⟨9803, 12500, by decide⟩), (⟨-313209, 500000, by decide⟩, ⟨-24709, 40000, by decide⟩))

theorem zline176_box : InZB (zLine (R.ofQ t176)) zb176 :=
  ⟨zeta_half176.1, zeta_half176.2.1, zeta_half176.2.2.1, zeta_half176.2.2.2⟩

/-- `Ξ(176) ≥ 0`: `phX(176) ≈ -0.998`. -/
theorem xi176_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t176)) :=
  xi_nonneg_of_boxes (m := 0) (k := 32) phase_half176 zline176_box (by decide +kernel) (by decide +kernel)

abbrev zb1765 : ZBox := ((⟨-14333, 1000000, by decide⟩, ⟨-2859, 500000, by decide⟩), (⟨152029, 1000000, by decide⟩, ⟨40161, 250000, by decide⟩))

theorem zline1765_box : InZB (zLine (R.ofQ t1765)) zb1765 :=
  ⟨zeta_half1765.1, zeta_half1765.2.1, zeta_half1765.2.2.1, zeta_half1765.2.2.2⟩

/-- `Ξ(1765) ≤ 0`: `phX(1765) ≈ +0.157`. -/
theorem xi1765_nonpos : R.Le (RXi (R.ofQ t1765)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 32) phase_half1765 zline1765_box (by decide +kernel) (by decide +kernel)

abbrev zb178 : ZBox := ((⟨652361, 1000000, by decide⟩, ⟨6611, 10000, by decide⟩), (⟨-782767, 1000000, by decide⟩, ⟨-774027, 1000000, by decide⟩))

theorem zline178_box : InZB (zLine (R.ofQ t178)) zb178 :=
  ⟨zeta_half178.1, zeta_half178.2.1, zeta_half178.2.2.1, zeta_half178.2.2.2⟩

/-- `Ξ(178) ≤ 0`: `phX(178) ≈ +1.018`. -/
theorem xi178_nonpos : R.Le (RXi (R.ofQ t178)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 33) phase_half178 zline178_box (by decide +kernel) (by decide +kernel)

abbrev zb1785 : ZBox := ((⟨2597, 62500, by decide⟩, ⟨10043, 200000, by decide⟩), (⟨332241, 1000000, by decide⟩, ⟨340903, 1000000, by decide⟩))

theorem zline1785_box : InZB (zLine (R.ofQ t1785)) zb1785 :=
  ⟨zeta_half1785.1, zeta_half1785.2.1, zeta_half1785.2.2.1, zeta_half1785.2.2.2⟩

/-- `Ξ(1785) ≥ 0`: `phX(1785) ≈ -0.340`. -/
theorem xi1785_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1785)) :=
  xi_nonneg_of_boxes (m := 0) (k := 33) phase_half1785 zline1785_box (by decide +kernel) (by decide +kernel)

abbrev zb1795 : ZBox := ((⟨1099557, 1000000, by decide⟩, ⟨277061, 250000, by decide⟩), (⟨-54771, 200000, by decide⟩, ⟨-16573, 62500, by decide⟩))

theorem zline1795_box : InZB (zLine (R.ofQ t1795)) zb1795 :=
  ⟨zeta_half1795.1, zeta_half1795.2.1, zeta_half1795.2.2.1, zeta_half1795.2.2.2⟩

/-- `Ξ(1795) ≥ 0`: `phX(1795) ≈ -1.136`. -/
theorem xi1795_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1795)) :=
  xi_nonneg_of_boxes (m := 0) (k := 33) phase_half1795 zline1795_box (by decide +kernel) (by decide +kernel)

abbrev zb180 : ZBox := ((⟨-5879, 40000, by decide⟩, ⟨-34547, 250000, by decide⟩), (⟨4079, 15625, by decide⟩, ⟨269843, 1000000, by decide⟩))

theorem zline180_box : InZB (zLine (R.ofQ t180)) zb180 :=
  ⟨zeta_half180.1, zeta_half180.2.1, zeta_half180.2.2.1, zeta_half180.2.2.2⟩

/-- `Ξ(180) ≤ 0`: `phX(180) ≈ +0.301`. -/
theorem xi180_nonpos : R.Le (RXi (R.ofQ t180)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 33) phase_half180 zline180_box (by decide +kernel) (by decide +kernel)

abbrev zb182 : ZBox := ((⟨33933, 125000, by decide⟩, ⟨280297, 1000000, by decide⟩), (⟨-61651, 62500, by decide⟩, ⟨-488791, 500000, by decide⟩))

theorem zline182_box : InZB (zLine (R.ofQ t182)) zb182 :=
  ⟨zeta_half182.1, zeta_half182.2.1, zeta_half182.2.2.1, zeta_half182.2.2.2⟩

/-- `Ξ(182) ≤ 0`: `phX(182) ≈ +1.020`. -/
theorem xi182_nonpos : R.Le (RXi (R.ofQ t182)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 34) phase_half182 zline182_box (by decide +kernel) (by decide +kernel)

abbrev zb1825 : ZBox := ((⟨38143, 50000, by decide⟩, ⟨771617, 1000000, by decide⟩), (⟨7487, 6250, by decide⟩, ⟨1206677, 1000000, by decide⟩))

theorem zline1825_box : InZB (zLine (R.ofQ t1825)) zb1825 :=
  ⟨zeta_half1825.1, zeta_half1825.2.1, zeta_half1825.2.2.1, zeta_half1825.2.2.2⟩

/-- `Ξ(1825) ≥ 0`: `phX(1825) ≈ -1.426`. -/
theorem xi1825_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1825)) :=
  xi_nonneg_of_boxes (m := 0) (k := 34) phase_half1825 zline1825_box (by decide +kernel) (by decide +kernel)

abbrev zb1845 : ZBox := ((⟨-149293, 250000, by decide⟩, ⟨-36773, 62500, by decide⟩), (⟨-579281, 1000000, by decide⟩, ⟨-570477, 1000000, by decide⟩))

theorem zline1845_box : InZB (zLine (R.ofQ t1845)) zb1845 :=
  ⟨zeta_half1845.1, zeta_half1845.2.1, zeta_half1845.2.2.1, zeta_half1845.2.2.2⟩

/-- `Ξ(1845) ≥ 0`: `phX(1845) ≈ -0.826`. -/
theorem xi1845_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1845)) :=
  xi_nonneg_of_boxes (m := 0) (k := 34) phase_half1845 zline1845_box (by decide +kernel) (by decide +kernel)

abbrev zb185 : ZBox := ((⟨37181, 250000, by decide⟩, ⟨39407, 250000, by decide⟩), (⟨-15987, 1000000, by decide⟩, ⟨-7083, 1000000, by decide⟩))

theorem zline185_box : InZB (zLine (R.ofQ t185)) zb185 :=
  ⟨zeta_half185.1, zeta_half185.2.1, zeta_half185.2.2.1, zeta_half185.2.2.2⟩

/-- `Ξ(185) ≤ 0`: `phX(185) ≈ +0.154`. -/
theorem xi185_nonpos : R.Le (RXi (R.ofQ t185)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 35) phase_half185 zline185_box (by decide +kernel) (by decide +kernel)

abbrev zb1855 : ZBox := ((⟨62271, 1000000, by decide⟩, ⟨71099, 1000000, by decide⟩), (⟨-18443, 200000, by decide⟩, ⟨-83387, 1000000, by decide⟩))

theorem zline1855_box : InZB (zLine (R.ofQ t1855)) zb1855 :=
  ⟨zeta_half1855.1, zeta_half1855.2.1, zeta_half1855.2.2.1, zeta_half1855.2.2.2⟩

/-- `Ξ(1855) ≤ 0`: `phX(1855) ≈ +0.110`. -/
theorem xi1855_nonpos : R.Le (RXi (R.ofQ t1855)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 35) phase_half1855 zline1855_box (by decide +kernel) (by decide +kernel)

abbrev zb186 : ZBox := ((⟨27561, 250000, by decide⟩, ⟨11917, 100000, by decide⟩), (⟨570239, 1000000, by decide⟩, ⟨289583, 500000, by decide⟩))

theorem zline186_box : InZB (zLine (R.ofQ t186)) zb186 :=
  ⟨zeta_half186.1, zeta_half186.2.1, zeta_half186.2.2.1, zeta_half186.2.2.2⟩

/-- `Ξ(186) ≥ 0`: `phX(186) ≈ -0.586`. -/
theorem xi186_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t186)) :=
  xi_nonneg_of_boxes (m := 0) (k := 35) phase_half186 zline186_box (by decide +kernel) (by decide +kernel)

abbrev zb187 : ZBox := ((⟨531563, 1000000, by decide⟩, ⟨540513, 1000000, by decide⟩), (⟨-45747, 250000, by decide⟩, ⟨-87019, 500000, by decide⟩))

theorem zline187_box : InZB (zLine (R.ofQ t187)) zb187 :=
  ⟨zeta_half187.1, zeta_half187.2.1, zeta_half187.2.2.1, zeta_half187.2.2.2⟩

/-- `Ξ(187) ≥ 0`: `phX(187) ≈ -0.565`. -/
theorem xi187_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t187)) :=
  xi_nonneg_of_boxes (m := 0) (k := 35) phase_half187 zline187_box (by decide +kernel) (by decide +kernel)

abbrev zb1875 : ZBox := ((⟨-333733, 1000000, by decide⟩, ⟨-162429, 500000, by decide⟩), (⟨386473, 500000, by decide⟩, ⟨39091, 50000, by decide⟩))

theorem zline1875_box : InZB (zLine (R.ofQ t1875)) zb1875 :=
  ⟨zeta_half1875.1, zeta_half1875.2.1, zeta_half1875.2.2.1, zeta_half1875.2.2.2⟩

/-- `Ξ(1875) ≤ 0`: `phX(1875) ≈ +0.844`. -/
theorem xi1875_nonpos : R.Le (RXi (R.ofQ t1875)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 35) phase_half1875 zline1875_box (by decide +kernel) (by decide +kernel)

abbrev zb18925 : ZBox := ((⟨215559, 500000, by decide⟩, ⟨43999, 100000, by decide⟩), (⟨-43051, 62500, by decide⟩, ⟨-679943, 1000000, by decide⟩))

theorem zline18925_box : InZB (zLine (R.ofQ t18925)) zb18925 :=
  ⟨zeta_half18925.1, zeta_half18925.2.1, zeta_half18925.2.2.1, zeta_half18925.2.2.2⟩

/-- `Ξ(18925) ≤ 0`: `phX(18925) ≈ +0.811`. -/
theorem xi18925_nonpos : R.Le (RXi (R.ofQ t18925)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 36) phase_half18925 zline18925_box (by decide +kernel) (by decide +kernel)

abbrev zb18975 : ZBox := ((⟨117799, 250000, by decide⟩, ⟨240083, 500000, by decide⟩), (⟨810013, 500000, by decide⟩, ⟨407249, 250000, by decide⟩))

theorem zline18975_box : InZB (zLine (R.ofQ t18975)) zb18975 :=
  ⟨zeta_half18975.1, zeta_half18975.2.1, zeta_half18975.2.2.1, zeta_half18975.2.2.2⟩

/-- `Ξ(18975) ≥ 0`: `phX(18975) ≈ -1.693`. -/
theorem xi18975_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t18975)) :=
  xi_nonneg_of_boxes (m := 0) (k := 36) phase_half18975 zline18975_box (by decide +kernel) (by decide +kernel)

abbrev zb19175 : ZBox := ((⟨-486199, 1000000, by decide⟩, ⟨-7456, 15625, by decide⟩), (⟨-194781, 250000, by decide⟩, ⟨-192527, 250000, by decide⟩))

theorem zline19175_box : InZB (zLine (R.ofQ t19175)) zb19175 :=
  ⟨zeta_half19175.1, zeta_half19175.2.1, zeta_half19175.2.2.1, zeta_half19175.2.2.2⟩

/-- `Ξ(19175) ≥ 0`: `phX(19175) ≈ -0.912`. -/
theorem xi19175_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t19175)) :=
  xi_nonneg_of_boxes (m := 0) (k := 36) phase_half19175 zline19175_box (by decide +kernel) (by decide +kernel)

abbrev zb19225 : ZBox := ((⟨242711, 500000, by decide⟩, ⟨123591, 250000, by decide⟩), (⟨18593, 250000, by decide⟩, ⟨41657, 500000, by decide⟩))

theorem zline19225_box : InZB (zLine (R.ofQ t19225)) zb19225 :=
  ⟨zeta_half19225.1, zeta_half19225.2.1, zeta_half19225.2.2.1, zeta_half19225.2.2.2⟩

/-- `Ξ(19225) ≤ 0`: `phX(19225) ≈ +0.496`. -/
theorem xi19225_nonpos : R.Le (RXi (R.ofQ t19225)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 36) phase_half19225 zline19225_box (by decide +kernel) (by decide +kernel)

abbrev zb19275 : ZBox := ((⟨459429, 1000000, by decide⟩, ⟨117117, 250000, by decide⟩), (⟨-24509, 62500, by decide⟩, ⟨-191553, 500000, by decide⟩))

theorem zline19275_box : InZB (zLine (R.ofQ t19275)) zb19275 :=
  ⟨zeta_half19275.1, zeta_half19275.2.1, zeta_half19275.2.2.1, zeta_half19275.2.2.2⟩

/-- `Ξ(19275) ≤ 0`: `phX(19275) ≈ +0.605`. -/
theorem xi19275_nonpos : R.Le (RXi (R.ofQ t19275)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 37) phase_half19275 zline19275_box (by decide +kernel) (by decide +kernel)

abbrev zb1935 : ZBox := ((⟨27383, 62500, by decide⟩, ⟨447141, 1000000, by decide⟩), (⟨1014589, 1000000, by decide⟩, ⟨511801, 500000, by decide⟩))

theorem zline1935_box : InZB (zLine (R.ofQ t1935)) zb1935 :=
  ⟨zeta_half1935.1, zeta_half1935.2.1, zeta_half1935.2.2.1, zeta_half1935.2.2.2⟩

/-- `Ξ(1935) ≥ 0`: `phX(1935) ≈ -1.111`. -/
theorem xi1935_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t1935)) :=
  xi_nonneg_of_boxes (m := 0) (k := 37) phase_half1935 zline1935_box (by decide +kernel) (by decide +kernel)

abbrev zb195 : ZBox := ((⟨11823, 100000, by decide⟩, ⟨63681, 500000, by decide⟩), (⟨-773323, 1000000, by decide⟩, ⟨-76419, 100000, by decide⟩))

theorem zline195_box : InZB (zLine (R.ofQ t195)) zb195 :=
  ⟨zeta_half195.1, zeta_half195.2.1, zeta_half195.2.2.1, zeta_half195.2.2.2⟩

/-- `Ξ(195) ≥ 0`: `phX(195) ≈ -0.779`. -/
theorem xi195_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t195)) :=
  xi_nonneg_of_boxes (m := 0) (k := 37) phase_half195 zline195_box (by decide +kernel) (by decide +kernel)

abbrev zb19575 : ZBox := ((⟨120893, 125000, by decide⟩, ⟨976251, 1000000, by decide⟩), (⟨453267, 1000000, by decide⟩, ⟨231187, 500000, by decide⟩))

theorem zline19575_box : InZB (zLine (R.ofQ t19575)) zb19575 :=
  ⟨zeta_half19575.1, zeta_half19575.2.1, zeta_half19575.2.2.1, zeta_half19575.2.2.2⟩

/-- `Ξ(19575) ≤ 0`: `phX(19575) ≈ +1.074`. -/
theorem xi19575_nonpos : R.Le (RXi (R.ofQ t19575)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 37) phase_half19575 zline19575_box (by decide +kernel) (by decide +kernel)

abbrev zb1965 : ZBox := ((⟨520913, 1000000, by decide⟩, ⟨264997, 500000, by decide⟩), (⟨-301363, 500000, by decide⟩, ⟨-148411, 250000, by decide⟩))

theorem zline1965_box : InZB (zLine (R.ofQ t1965)) zb1965 :=
  ⟨zeta_half1965.1, zeta_half1965.2.1, zeta_half1965.2.2.1, zeta_half1965.2.2.2⟩

/-- `Ξ(1965) ≤ 0`: `phX(1965) ≈ +0.796`. -/
theorem xi1965_nonpos : R.Le (RXi (R.ofQ t1965)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 38) phase_half1965 zline1965_box (by decide +kernel) (by decide +kernel)

abbrev zb19725 : ZBox := ((⟨5616, 15625, by decide⟩, ⟨368481, 1000000, by decide⟩), (⟨562053, 1000000, by decide⟩, ⟨57111, 100000, by decide⟩))

theorem zline19725_box : InZB (zLine (R.ofQ t19725)) zb19725 :=
  ⟨zeta_half19725.1, zeta_half19725.2.1, zeta_half19725.2.2.1, zeta_half19725.2.2.2⟩

/-- `Ξ(19725) ≥ 0`: `phX(19725) ≈ -0.673`. -/
theorem xi19725_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t19725)) :=
  xi_nonneg_of_boxes (m := 0) (k := 38) phase_half19725 zline19725_box (by decide +kernel) (by decide +kernel)

abbrev zb19775 : ZBox := ((⟨619311, 1000000, by decide⟩, ⟨628463, 1000000, by decide⟩), (⟨81977, 1000000, by decide⟩, ⟨9113, 100000, by decide⟩))

theorem zline19775_box : InZB (zLine (R.ofQ t19775)) zb19775 :=
  ⟨zeta_half19775.1, zeta_half19775.2.1, zeta_half19775.2.2.1, zeta_half19775.2.2.2⟩

/-- `Ξ(19775) ≥ 0`: `phX(19775) ≈ -0.630`. -/
theorem xi19775_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t19775)) :=
  xi_nonneg_of_boxes (m := 0) (k := 38) phase_half19775 zline19775_box (by decide +kernel) (by decide +kernel)

abbrev zb19825 : ZBox := ((⟨-665101, 1000000, by decide⟩, ⟨-656021, 1000000, by decide⟩), (⟨580389, 1000000, by decide⟩, ⟨147367, 250000, by decide⟩))

theorem zline19825_box : InZB (zLine (R.ofQ t19825)) zb19825 :=
  ⟨zeta_half19825.1, zeta_half19825.2.1, zeta_half19825.2.2.1, zeta_half19825.2.2.2⟩

/-- `Ξ(19825) ≤ 0`: `phX(19825) ≈ +0.882`. -/
theorem xi19825_nonpos : R.Le (RXi (R.ofQ t19825)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 38) phase_half19825 zline19825_box (by decide +kernel) (by decide +kernel)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [101, 203/2]`.** -/
theorem zeta_zero_101_1015 : ∃ γ : R, R.Le (R.ofQ t101) γ ∧ R.Le γ (R.ofQ t1015) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi101_nonpos, xi1015_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [207/2, 104]`.** -/
theorem zeta_zero_1035_104 : ∃ γ : R, R.Le (R.ofQ t1035) γ ∧ R.Le γ (R.ofQ t104) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi1035_nonneg, xi104_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [421/4, 423/4]`.** -/
theorem zeta_zero_10525_10575 : ∃ γ : R, R.Le (R.ofQ t10525) γ ∧ R.Le γ (R.ofQ t10575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi10525_nonpos, xi10575_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [107, 215/2]`.** -/
theorem zeta_zero_107_1075 : ∃ γ : R, R.Le (R.ofQ t107) γ ∧ R.Le γ (R.ofQ t1075) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi107_nonneg, xi1075_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [443/4, 445/4]`.** -/
theorem zeta_zero_11075_11125 : ∃ γ : R, R.Le (R.ofQ t11075) γ ∧ R.Le γ (R.ofQ t11125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi11075_nonpos, xi11125_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [447/4, 449/4]`.** -/
theorem zeta_zero_11175_11225 : ∃ γ : R, R.Le (R.ofQ t11175) γ ∧ R.Le γ (R.ofQ t11225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi11175_nonneg, xi11225_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [114, 229/2]`.** -/
theorem zeta_zero_114_1145 : ∃ γ : R, R.Le (R.ofQ t114) γ ∧ R.Le γ (R.ofQ t1145) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi114_nonpos, xi1145_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [116, 233/2]`.** -/
theorem zeta_zero_116_1165 : ∃ γ : R, R.Le (R.ofQ t116) γ ∧ R.Le γ (R.ofQ t1165) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi116_nonneg, xi1165_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [237/2, 119]`.** -/
theorem zeta_zero_1185_119 : ∃ γ : R, R.Le (R.ofQ t1185) γ ∧ R.Le γ (R.ofQ t119) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1185_nonpos, xi119_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [121, 243/2]`.** -/
theorem zeta_zero_121_1215 : ∃ γ : R, R.Le (R.ofQ t121) γ ∧ R.Le γ (R.ofQ t1215) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi121_nonneg, xi1215_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [491/4, 493/4]`.** -/
theorem zeta_zero_12275_12325 : ∃ γ : R, R.Le (R.ofQ t12275) γ ∧ R.Le γ (R.ofQ t12325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi12275_nonpos, xi12325_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [124, 249/2]`.** -/
theorem zeta_zero_124_1245 : ∃ γ : R, R.Le (R.ofQ t124) γ ∧ R.Le γ (R.ofQ t1245) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi124_nonneg, xi1245_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [509/4, 511/4]`.** -/
theorem zeta_zero_12725_12775 : ∃ γ : R, R.Le (R.ofQ t12725) γ ∧ R.Le γ (R.ofQ t12775) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi12725_nonpos, xi12775_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [259/2, 130]`.** -/
theorem zeta_zero_1295_130 : ∃ γ : R, R.Le (R.ofQ t1295) γ ∧ R.Le γ (R.ofQ t130) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi1295_nonneg, xi130_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [131, 263/2]`.** -/
theorem zeta_zero_131_1315 : ∃ γ : R, R.Le (R.ofQ t131) γ ∧ R.Le γ (R.ofQ t1315) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi131_nonpos, xi1315_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [533/4, 535/4]`.** -/
theorem zeta_zero_13325_13375 : ∃ γ : R, R.Le (R.ofQ t13325) γ ∧ R.Le γ (R.ofQ t13375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi13325_nonneg, xi13375_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [269/2, 135]`.** -/
theorem zeta_zero_1345_135 : ∃ γ : R, R.Le (R.ofQ t1345) γ ∧ R.Le γ (R.ofQ t135) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1345_nonpos, xi135_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [138, 277/2]`.** -/
theorem zeta_zero_138_1385 : ∃ γ : R, R.Le (R.ofQ t138) γ ∧ R.Le γ (R.ofQ t1385) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi138_nonneg, xi1385_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [279/2, 140]`.** -/
theorem zeta_zero_1395_140 : ∃ γ : R, R.Le (R.ofQ t1395) γ ∧ R.Le γ (R.ofQ t140) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1395_nonpos, xi140_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [141, 283/2]`.** -/
theorem zeta_zero_141_1415 : ∃ γ : R, R.Le (R.ofQ t141) γ ∧ R.Le γ (R.ofQ t1415) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi141_nonneg, xi1415_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [143, 287/2]`.** -/
theorem zeta_zero_143_1435 : ∃ γ : R, R.Le (R.ofQ t143) γ ∧ R.Le γ (R.ofQ t1435) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi143_nonpos, xi1435_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [583/4, 585/4]`.** -/
theorem zeta_zero_14575_14625 : ∃ γ : R, R.Le (R.ofQ t14575) γ ∧ R.Le γ (R.ofQ t14625) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi14575_nonneg, xi14625_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [147, 295/2]`.** -/
theorem zeta_zero_147_1475 : ∃ γ : R, R.Le (R.ofQ t147) γ ∧ R.Le γ (R.ofQ t1475) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi147_nonpos, xi1475_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [599/4, 601/4]`.** -/
theorem zeta_zero_14975_15025 : ∃ γ : R, R.Le (R.ofQ t14975) γ ∧ R.Le γ (R.ofQ t15025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi14975_nonneg, xi15025_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [603/4, 605/4]`.** -/
theorem zeta_zero_15075_15125 : ∃ γ : R, R.Le (R.ofQ t15075) γ ∧ R.Le γ (R.ofQ t15125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi15075_nonpos, xi15125_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [611/4, 613/4]`.** -/
theorem zeta_zero_15275_15325 : ∃ γ : R, R.Le (R.ofQ t15275) γ ∧ R.Le γ (R.ofQ t15325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi15275_nonneg, xi15325_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [156, 313/2]`.** -/
theorem zeta_zero_156_1565 : ∃ γ : R, R.Le (R.ofQ t156) γ ∧ R.Le γ (R.ofQ t1565) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi156_nonpos, xi1565_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [315/2, 158]`.** -/
theorem zeta_zero_1575_158 : ∃ γ : R, R.Le (R.ofQ t1575) γ ∧ R.Le γ (R.ofQ t158) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi1575_nonneg, xi158_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [317/2, 159]`.** -/
theorem zeta_zero_1585_159 : ∃ γ : R, R.Le (R.ofQ t1585) γ ∧ R.Le γ (R.ofQ t159) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1585_nonpos, xi159_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [161, 323/2]`.** -/
theorem zeta_zero_161_1615 : ∃ γ : R, R.Le (R.ofQ t161) γ ∧ R.Le γ (R.ofQ t1615) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi161_nonneg, xi1615_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [163, 327/2]`.** -/
theorem zeta_zero_163_1635 : ∃ γ : R, R.Le (R.ofQ t163) γ ∧ R.Le γ (R.ofQ t1635) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi163_nonpos, xi1635_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [331/2, 166]`.** -/
theorem zeta_zero_1655_166 : ∃ γ : R, R.Le (R.ofQ t1655) γ ∧ R.Le γ (R.ofQ t166) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi1655_nonneg, xi166_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [167, 335/2]`.** -/
theorem zeta_zero_167_1675 : ∃ γ : R, R.Le (R.ofQ t167) γ ∧ R.Le γ (R.ofQ t1675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi167_nonpos, xi1675_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [675/4, 677/4]`.** -/
theorem zeta_zero_16875_16925 : ∃ γ : R, R.Le (R.ofQ t16875) γ ∧ R.Le γ (R.ofQ t16925) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi16875_nonneg, xi16925_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [679/4, 681/4]`.** -/
theorem zeta_zero_16975_17025 : ∃ γ : R, R.Le (R.ofQ t16975) γ ∧ R.Le γ (R.ofQ t17025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi16975_nonpos, xi17025_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [173, 347/2]`.** -/
theorem zeta_zero_173_1735 : ∃ γ : R, R.Le (R.ofQ t173) γ ∧ R.Le γ (R.ofQ t1735) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi173_nonneg, xi1735_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [349/2, 175]`.** -/
theorem zeta_zero_1745_175 : ∃ γ : R, R.Le (R.ofQ t1745) γ ∧ R.Le γ (R.ofQ t175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1745_nonpos, xi175_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [176, 353/2]`.** -/
theorem zeta_zero_176_1765 : ∃ γ : R, R.Le (R.ofQ t176) γ ∧ R.Le γ (R.ofQ t1765) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi176_nonneg, xi1765_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [178, 357/2]`.** -/
theorem zeta_zero_178_1785 : ∃ γ : R, R.Le (R.ofQ t178) γ ∧ R.Le γ (R.ofQ t1785) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi178_nonpos, xi1785_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [359/2, 180]`.** -/
theorem zeta_zero_1795_180 : ∃ γ : R, R.Le (R.ofQ t1795) γ ∧ R.Le γ (R.ofQ t180) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi1795_nonneg, xi180_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [182, 365/2]`.** -/
theorem zeta_zero_182_1825 : ∃ γ : R, R.Le (R.ofQ t182) γ ∧ R.Le γ (R.ofQ t1825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi182_nonpos, xi1825_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [369/2, 185]`.** -/
theorem zeta_zero_1845_185 : ∃ γ : R, R.Le (R.ofQ t1845) γ ∧ R.Le γ (R.ofQ t185) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi1845_nonneg, xi185_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [371/2, 186]`.** -/
theorem zeta_zero_1855_186 : ∃ γ : R, R.Le (R.ofQ t1855) γ ∧ R.Le γ (R.ofQ t186) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1855_nonpos, xi186_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [187, 375/2]`.** -/
theorem zeta_zero_187_1875 : ∃ γ : R, R.Le (R.ofQ t187) γ ∧ R.Le γ (R.ofQ t1875) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi187_nonneg, xi1875_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [757/4, 759/4]`.** -/
theorem zeta_zero_18925_18975 : ∃ γ : R, R.Le (R.ofQ t18925) γ ∧ R.Le γ (R.ofQ t18975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi18925_nonpos, xi18975_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [767/4, 769/4]`.** -/
theorem zeta_zero_19175_19225 : ∃ γ : R, R.Le (R.ofQ t19175) γ ∧ R.Le γ (R.ofQ t19225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi19175_nonneg, xi19225_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [771/4, 387/2]`.** -/
theorem zeta_zero_19275_1935 : ∃ γ : R, R.Le (R.ofQ t19275) γ ∧ R.Le γ (R.ofQ t1935) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi19275_nonpos, xi1935_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [195, 783/4]`.** -/
theorem zeta_zero_195_19575 : ∃ γ : R, R.Le (R.ofQ t195) γ ∧ R.Le γ (R.ofQ t19575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi195_nonneg, xi19575_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [393/2, 789/4]`.** -/
theorem zeta_zero_1965_19725 : ∃ γ : R, R.Le (R.ofQ t1965) γ ∧ R.Le γ (R.ofQ t19725) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inl ⟨xi1965_nonpos, xi19725_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [791/4, 793/4]`.** -/
theorem zeta_zero_19775_19825 : ∃ γ : R, R.Le (R.ofQ t19775) γ ∧ R.Le γ (R.ofQ t19825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 200) (by decide) (by decide) (Or.inr ⟨xi19775_nonneg, xi19825_nonpos⟩)

/-- **Zeros on the critical line**, one in each of the disjoint intervals. -/
theorem zeros_new_200 :
    (∃ γ : R, R.Le (R.ofQ t101) γ ∧ R.Le γ (R.ofQ t1015) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1035) γ ∧ R.Le γ (R.ofQ t104) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t10525) γ ∧ R.Le γ (R.ofQ t10575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t107) γ ∧ R.Le γ (R.ofQ t1075) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t11075) γ ∧ R.Le γ (R.ofQ t11125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t11175) γ ∧ R.Le γ (R.ofQ t11225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t114) γ ∧ R.Le γ (R.ofQ t1145) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t116) γ ∧ R.Le γ (R.ofQ t1165) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1185) γ ∧ R.Le γ (R.ofQ t119) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t121) γ ∧ R.Le γ (R.ofQ t1215) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t12275) γ ∧ R.Le γ (R.ofQ t12325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t124) γ ∧ R.Le γ (R.ofQ t1245) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t12725) γ ∧ R.Le γ (R.ofQ t12775) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1295) γ ∧ R.Le γ (R.ofQ t130) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t131) γ ∧ R.Le γ (R.ofQ t1315) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t13325) γ ∧ R.Le γ (R.ofQ t13375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1345) γ ∧ R.Le γ (R.ofQ t135) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t138) γ ∧ R.Le γ (R.ofQ t1385) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1395) γ ∧ R.Le γ (R.ofQ t140) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t141) γ ∧ R.Le γ (R.ofQ t1415) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t143) γ ∧ R.Le γ (R.ofQ t1435) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t14575) γ ∧ R.Le γ (R.ofQ t14625) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t147) γ ∧ R.Le γ (R.ofQ t1475) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t14975) γ ∧ R.Le γ (R.ofQ t15025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t15075) γ ∧ R.Le γ (R.ofQ t15125) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t15275) γ ∧ R.Le γ (R.ofQ t15325) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t156) γ ∧ R.Le γ (R.ofQ t1565) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1575) γ ∧ R.Le γ (R.ofQ t158) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1585) γ ∧ R.Le γ (R.ofQ t159) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t161) γ ∧ R.Le γ (R.ofQ t1615) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t163) γ ∧ R.Le γ (R.ofQ t1635) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1655) γ ∧ R.Le γ (R.ofQ t166) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t167) γ ∧ R.Le γ (R.ofQ t1675) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t16875) γ ∧ R.Le γ (R.ofQ t16925) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t16975) γ ∧ R.Le γ (R.ofQ t17025) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t173) γ ∧ R.Le γ (R.ofQ t1735) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1745) γ ∧ R.Le γ (R.ofQ t175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t176) γ ∧ R.Le γ (R.ofQ t1765) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t178) γ ∧ R.Le γ (R.ofQ t1785) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1795) γ ∧ R.Le γ (R.ofQ t180) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t182) γ ∧ R.Le γ (R.ofQ t1825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1845) γ ∧ R.Le γ (R.ofQ t185) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1855) γ ∧ R.Le γ (R.ofQ t186) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t187) γ ∧ R.Le γ (R.ofQ t1875) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t18925) γ ∧ R.Le γ (R.ofQ t18975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t19175) γ ∧ R.Le γ (R.ofQ t19225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t19275) γ ∧ R.Le γ (R.ofQ t1935) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t195) γ ∧ R.Le γ (R.ofQ t19575) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t1965) γ ∧ R.Le γ (R.ofQ t19725) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t19775) γ ∧ R.Le γ (R.ofQ t19825) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) :=
  ⟨zeta_zero_101_1015, zeta_zero_1035_104, zeta_zero_10525_10575, zeta_zero_107_1075, zeta_zero_11075_11125, zeta_zero_11175_11225, zeta_zero_114_1145, zeta_zero_116_1165, zeta_zero_1185_119, zeta_zero_121_1215, zeta_zero_12275_12325, zeta_zero_124_1245, zeta_zero_12725_12775, zeta_zero_1295_130, zeta_zero_131_1315, zeta_zero_13325_13375, zeta_zero_1345_135, zeta_zero_138_1385, zeta_zero_1395_140, zeta_zero_141_1415, zeta_zero_143_1435, zeta_zero_14575_14625, zeta_zero_147_1475, zeta_zero_14975_15025, zeta_zero_15075_15125, zeta_zero_15275_15325, zeta_zero_156_1565, zeta_zero_1575_158, zeta_zero_1585_159, zeta_zero_161_1615, zeta_zero_163_1635, zeta_zero_1655_166, zeta_zero_167_1675, zeta_zero_16875_16925, zeta_zero_16975_17025, zeta_zero_173_1735, zeta_zero_1745_175, zeta_zero_176_1765, zeta_zero_178_1785, zeta_zero_1795_180, zeta_zero_182_1825, zeta_zero_1845_185, zeta_zero_1855_186, zeta_zero_187_1875, zeta_zero_18925_18975, zeta_zero_19175_19225, zeta_zero_19275_1935, zeta_zero_195_19575, zeta_zero_1965_19725, zeta_zero_19775_19825⟩

end Cx

end TDLean.Constructive
