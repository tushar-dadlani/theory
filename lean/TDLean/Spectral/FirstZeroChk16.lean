/-
  TDLean.Spectral.FirstZeroChk16

  ORACLE: spectral-theory/FirstZeroChk16.v

  WHAT THE ROCQ FILE PROVES. One computation (`chk16`): the precision-46 interval midpoint
  sum `Imsum 46 25 32 14 32 12 30 5 4 46 16 (13/6144) 768` (768 panels of `gint 16` on
  `[0, 13/8]`) returns an interval whose lower end is `≥ 195375/10⁸`. By `Imsum_sound` this
  says `msum (gint 16) 0 (13/6144) 768 ≥ 0.00195375`. A boolean fact, not a sign of `Ξ`: the
  Rocq file proves no sign (that is `FirstZeroT16.v`).

  STATEMENT HERE, PROOF IN `FirstZeroChk16Full`. `chk16` is stated here (`chk16_statement`)
  and proved in `FirstZeroChk16Full` (`chk16 : chk16_statement`): 768 kernel evaluations of
  `Igint` at the midpoints `(k + ½)·13/6144`, one `decide +kernel` declaration per step of a
  checked partial-sum table (`FirstZeroChk16Tbl`, `FirstZeroChk16S0` … `S23`), since Lean's
  kernel runs the accumulated fold `Imsum` itself at quadratic cost. No `native_decide`.

  BEYOND ROCQ. `xir_16_neg : xir 16 < 0`, kernel-checked by the method of
  `XirSignChange.xir_15_neg`: `gint 16` is enclosed at the 129 nodes `j · 13/1024`,
  `j ≤ 128` (`IntervalGint.Igint`, one `decide +kernel` per node, lower bounds `tbl16` in
  units of `10⁻¹²`), summed with the Simpson weights (`XirSignChange.ssum_ge_of_nodes`); the
  error is `ReTCSimpson.ReTC_simpson` at `L = 13/8`, `n = 64`, with `M4fin 16 ≤ 847`
  (`M4fin_16`, from `XirConstants.A_ub`) and truncation `≤ 6·10⁻⁸`; the certified lower sum
  exceeds `1/(2(¼ + 16²)) = 1/512.5` by about `2·10⁻⁶` beyond the error. Hence
  `ξ(½ + 16i) ≠ 0`. Nothing else about zeros (no count in `(14, 16)`, nothing about RH).

  FINDINGS. True as stated (`chk16` kernel-checked in `FirstZeroChk16Full`). Axioms of the
  proved results: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XirSignChange

namespace TDLean.Spectral.FirstZeroChk16

open Real Set
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.XirSignChange
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.IntegrandLip (gint)
open TDLean.Spectral.IntegrandLip4 (M4fin)

/-- The statement of spectral-theory/FirstZeroChk16.v : chk16.
The interval midpoint sum of `gint 16` (768 panels, `h = 13/6144`) has lower end
`≥ 0.00195375`. Proved as `chk16` in `FirstZeroChk16Full` (768 kernel step checks). -/
def chk16_statement : Prop :=
  (match Imsum 46 25 32 14 32 12 30 5 4 46 16 (13 / 6144) 768 with
    | some i => decide (195375 / 100000000 ≤ i.ilo)
    | none => false) = true

/-- Lower bounds (units `10⁻¹²`) for `gint 16` at the nodes `j · 13/1024`, `j ≤ 128`. -/
def tbl16 : List ℤ :=
  [43217365859, 41433987408, 39291552190, 36841523530, 34136125996, 31227469316, 28166885120,
    25004204572, 21787213768, 18561067226, 15367842492, 12246144383, 9230805635, 6352636765,
    3638258249, 1110035886, -1213966713, -3319905056, -5198068805, -6842704218, -8251812985,
    -9426877907, -10372581429, -11096481035, -11608672984, -11921428817, -12048835828,
    -12006431742, -11810853721, -11479480286, -11030100867, -10480614766, -9848735069,
    -9151729759, -8406192780, -7627835740, -6831335046, -6030179621, -5236574817, -4461369014,
    -3714003635, -3002505947, -2333491299, -1712197356, -1142540012, -627182770, -167623676,
    235707043, 583341424, 876660151, 1117775307, 1309412300, 1454795008, 1557532714, 1621512418,
    1650797776, 1649535668, 1621874161, 1571885172, 1503501018, 1420461074, 1326266245,
    1224144011, 1117025101, 1007525804, 897940306, 790240183, 686080205, 586808989, 493485619,
    406899663, 327592566, 255883366, 191894247, 135576899, 86738608, 45068160, 10160076,
    -18462584, -41326598, -58989966, -72025008, -81003633, -86485146, -89005843, -89071197,
    -87149727, -83668833, -79012115, -73518324, -67481577, -61152368, -54739653, -48413514,
    -42308336, -36526228, -31140706, -26200383, -21732655, -17747127, -14239021, -11192137,
    -8581688, -6376698, -4542149, -3040785, -1834622, -886155, -159309, 379777, 762463, 1017144,
    1169089, 1240441, 1250280, 1214779, 1147406, 1059159, 958833, 853289, 747720, 645907, 550461,
    463040, 384547, 315303, 255193, 203791, 160462]

/-! Each node is one kernel evaluation of `Igint` (`decide +kernel`). -/

theorem lo16_0 : okLo 16 (13 / 1024) 0 (tbl16.getD 0 0) = true := by decide +kernel
theorem lo16_1 : okLo 16 (13 / 1024) 1 (tbl16.getD 1 0) = true := by decide +kernel
theorem lo16_2 : okLo 16 (13 / 1024) 2 (tbl16.getD 2 0) = true := by decide +kernel
theorem lo16_3 : okLo 16 (13 / 1024) 3 (tbl16.getD 3 0) = true := by decide +kernel
theorem lo16_4 : okLo 16 (13 / 1024) 4 (tbl16.getD 4 0) = true := by decide +kernel
theorem lo16_5 : okLo 16 (13 / 1024) 5 (tbl16.getD 5 0) = true := by decide +kernel
theorem lo16_6 : okLo 16 (13 / 1024) 6 (tbl16.getD 6 0) = true := by decide +kernel
theorem lo16_7 : okLo 16 (13 / 1024) 7 (tbl16.getD 7 0) = true := by decide +kernel
theorem lo16_8 : okLo 16 (13 / 1024) 8 (tbl16.getD 8 0) = true := by decide +kernel
theorem lo16_9 : okLo 16 (13 / 1024) 9 (tbl16.getD 9 0) = true := by decide +kernel
theorem lo16_10 : okLo 16 (13 / 1024) 10 (tbl16.getD 10 0) = true := by decide +kernel
theorem lo16_11 : okLo 16 (13 / 1024) 11 (tbl16.getD 11 0) = true := by decide +kernel
theorem lo16_12 : okLo 16 (13 / 1024) 12 (tbl16.getD 12 0) = true := by decide +kernel
theorem lo16_13 : okLo 16 (13 / 1024) 13 (tbl16.getD 13 0) = true := by decide +kernel
theorem lo16_14 : okLo 16 (13 / 1024) 14 (tbl16.getD 14 0) = true := by decide +kernel
theorem lo16_15 : okLo 16 (13 / 1024) 15 (tbl16.getD 15 0) = true := by decide +kernel
theorem lo16_16 : okLo 16 (13 / 1024) 16 (tbl16.getD 16 0) = true := by decide +kernel
theorem lo16_17 : okLo 16 (13 / 1024) 17 (tbl16.getD 17 0) = true := by decide +kernel
theorem lo16_18 : okLo 16 (13 / 1024) 18 (tbl16.getD 18 0) = true := by decide +kernel
theorem lo16_19 : okLo 16 (13 / 1024) 19 (tbl16.getD 19 0) = true := by decide +kernel
theorem lo16_20 : okLo 16 (13 / 1024) 20 (tbl16.getD 20 0) = true := by decide +kernel
theorem lo16_21 : okLo 16 (13 / 1024) 21 (tbl16.getD 21 0) = true := by decide +kernel
theorem lo16_22 : okLo 16 (13 / 1024) 22 (tbl16.getD 22 0) = true := by decide +kernel
theorem lo16_23 : okLo 16 (13 / 1024) 23 (tbl16.getD 23 0) = true := by decide +kernel
theorem lo16_24 : okLo 16 (13 / 1024) 24 (tbl16.getD 24 0) = true := by decide +kernel
theorem lo16_25 : okLo 16 (13 / 1024) 25 (tbl16.getD 25 0) = true := by decide +kernel
theorem lo16_26 : okLo 16 (13 / 1024) 26 (tbl16.getD 26 0) = true := by decide +kernel
theorem lo16_27 : okLo 16 (13 / 1024) 27 (tbl16.getD 27 0) = true := by decide +kernel
theorem lo16_28 : okLo 16 (13 / 1024) 28 (tbl16.getD 28 0) = true := by decide +kernel
theorem lo16_29 : okLo 16 (13 / 1024) 29 (tbl16.getD 29 0) = true := by decide +kernel
theorem lo16_30 : okLo 16 (13 / 1024) 30 (tbl16.getD 30 0) = true := by decide +kernel
theorem lo16_31 : okLo 16 (13 / 1024) 31 (tbl16.getD 31 0) = true := by decide +kernel
theorem lo16_32 : okLo 16 (13 / 1024) 32 (tbl16.getD 32 0) = true := by decide +kernel
theorem lo16_33 : okLo 16 (13 / 1024) 33 (tbl16.getD 33 0) = true := by decide +kernel
theorem lo16_34 : okLo 16 (13 / 1024) 34 (tbl16.getD 34 0) = true := by decide +kernel
theorem lo16_35 : okLo 16 (13 / 1024) 35 (tbl16.getD 35 0) = true := by decide +kernel
theorem lo16_36 : okLo 16 (13 / 1024) 36 (tbl16.getD 36 0) = true := by decide +kernel
theorem lo16_37 : okLo 16 (13 / 1024) 37 (tbl16.getD 37 0) = true := by decide +kernel
theorem lo16_38 : okLo 16 (13 / 1024) 38 (tbl16.getD 38 0) = true := by decide +kernel
theorem lo16_39 : okLo 16 (13 / 1024) 39 (tbl16.getD 39 0) = true := by decide +kernel
theorem lo16_40 : okLo 16 (13 / 1024) 40 (tbl16.getD 40 0) = true := by decide +kernel
theorem lo16_41 : okLo 16 (13 / 1024) 41 (tbl16.getD 41 0) = true := by decide +kernel
theorem lo16_42 : okLo 16 (13 / 1024) 42 (tbl16.getD 42 0) = true := by decide +kernel
theorem lo16_43 : okLo 16 (13 / 1024) 43 (tbl16.getD 43 0) = true := by decide +kernel
theorem lo16_44 : okLo 16 (13 / 1024) 44 (tbl16.getD 44 0) = true := by decide +kernel
theorem lo16_45 : okLo 16 (13 / 1024) 45 (tbl16.getD 45 0) = true := by decide +kernel
theorem lo16_46 : okLo 16 (13 / 1024) 46 (tbl16.getD 46 0) = true := by decide +kernel
theorem lo16_47 : okLo 16 (13 / 1024) 47 (tbl16.getD 47 0) = true := by decide +kernel
theorem lo16_48 : okLo 16 (13 / 1024) 48 (tbl16.getD 48 0) = true := by decide +kernel
theorem lo16_49 : okLo 16 (13 / 1024) 49 (tbl16.getD 49 0) = true := by decide +kernel
theorem lo16_50 : okLo 16 (13 / 1024) 50 (tbl16.getD 50 0) = true := by decide +kernel
theorem lo16_51 : okLo 16 (13 / 1024) 51 (tbl16.getD 51 0) = true := by decide +kernel
theorem lo16_52 : okLo 16 (13 / 1024) 52 (tbl16.getD 52 0) = true := by decide +kernel
theorem lo16_53 : okLo 16 (13 / 1024) 53 (tbl16.getD 53 0) = true := by decide +kernel
theorem lo16_54 : okLo 16 (13 / 1024) 54 (tbl16.getD 54 0) = true := by decide +kernel
theorem lo16_55 : okLo 16 (13 / 1024) 55 (tbl16.getD 55 0) = true := by decide +kernel
theorem lo16_56 : okLo 16 (13 / 1024) 56 (tbl16.getD 56 0) = true := by decide +kernel
theorem lo16_57 : okLo 16 (13 / 1024) 57 (tbl16.getD 57 0) = true := by decide +kernel
theorem lo16_58 : okLo 16 (13 / 1024) 58 (tbl16.getD 58 0) = true := by decide +kernel
theorem lo16_59 : okLo 16 (13 / 1024) 59 (tbl16.getD 59 0) = true := by decide +kernel
theorem lo16_60 : okLo 16 (13 / 1024) 60 (tbl16.getD 60 0) = true := by decide +kernel
theorem lo16_61 : okLo 16 (13 / 1024) 61 (tbl16.getD 61 0) = true := by decide +kernel
theorem lo16_62 : okLo 16 (13 / 1024) 62 (tbl16.getD 62 0) = true := by decide +kernel
theorem lo16_63 : okLo 16 (13 / 1024) 63 (tbl16.getD 63 0) = true := by decide +kernel
theorem lo16_64 : okLo 16 (13 / 1024) 64 (tbl16.getD 64 0) = true := by decide +kernel
theorem lo16_65 : okLo 16 (13 / 1024) 65 (tbl16.getD 65 0) = true := by decide +kernel
theorem lo16_66 : okLo 16 (13 / 1024) 66 (tbl16.getD 66 0) = true := by decide +kernel
theorem lo16_67 : okLo 16 (13 / 1024) 67 (tbl16.getD 67 0) = true := by decide +kernel
theorem lo16_68 : okLo 16 (13 / 1024) 68 (tbl16.getD 68 0) = true := by decide +kernel
theorem lo16_69 : okLo 16 (13 / 1024) 69 (tbl16.getD 69 0) = true := by decide +kernel
theorem lo16_70 : okLo 16 (13 / 1024) 70 (tbl16.getD 70 0) = true := by decide +kernel
theorem lo16_71 : okLo 16 (13 / 1024) 71 (tbl16.getD 71 0) = true := by decide +kernel
theorem lo16_72 : okLo 16 (13 / 1024) 72 (tbl16.getD 72 0) = true := by decide +kernel
theorem lo16_73 : okLo 16 (13 / 1024) 73 (tbl16.getD 73 0) = true := by decide +kernel
theorem lo16_74 : okLo 16 (13 / 1024) 74 (tbl16.getD 74 0) = true := by decide +kernel
theorem lo16_75 : okLo 16 (13 / 1024) 75 (tbl16.getD 75 0) = true := by decide +kernel
theorem lo16_76 : okLo 16 (13 / 1024) 76 (tbl16.getD 76 0) = true := by decide +kernel
theorem lo16_77 : okLo 16 (13 / 1024) 77 (tbl16.getD 77 0) = true := by decide +kernel
theorem lo16_78 : okLo 16 (13 / 1024) 78 (tbl16.getD 78 0) = true := by decide +kernel
theorem lo16_79 : okLo 16 (13 / 1024) 79 (tbl16.getD 79 0) = true := by decide +kernel
theorem lo16_80 : okLo 16 (13 / 1024) 80 (tbl16.getD 80 0) = true := by decide +kernel
theorem lo16_81 : okLo 16 (13 / 1024) 81 (tbl16.getD 81 0) = true := by decide +kernel
theorem lo16_82 : okLo 16 (13 / 1024) 82 (tbl16.getD 82 0) = true := by decide +kernel
theorem lo16_83 : okLo 16 (13 / 1024) 83 (tbl16.getD 83 0) = true := by decide +kernel
theorem lo16_84 : okLo 16 (13 / 1024) 84 (tbl16.getD 84 0) = true := by decide +kernel
theorem lo16_85 : okLo 16 (13 / 1024) 85 (tbl16.getD 85 0) = true := by decide +kernel
theorem lo16_86 : okLo 16 (13 / 1024) 86 (tbl16.getD 86 0) = true := by decide +kernel
theorem lo16_87 : okLo 16 (13 / 1024) 87 (tbl16.getD 87 0) = true := by decide +kernel
theorem lo16_88 : okLo 16 (13 / 1024) 88 (tbl16.getD 88 0) = true := by decide +kernel
theorem lo16_89 : okLo 16 (13 / 1024) 89 (tbl16.getD 89 0) = true := by decide +kernel
theorem lo16_90 : okLo 16 (13 / 1024) 90 (tbl16.getD 90 0) = true := by decide +kernel
theorem lo16_91 : okLo 16 (13 / 1024) 91 (tbl16.getD 91 0) = true := by decide +kernel
theorem lo16_92 : okLo 16 (13 / 1024) 92 (tbl16.getD 92 0) = true := by decide +kernel
theorem lo16_93 : okLo 16 (13 / 1024) 93 (tbl16.getD 93 0) = true := by decide +kernel
theorem lo16_94 : okLo 16 (13 / 1024) 94 (tbl16.getD 94 0) = true := by decide +kernel
theorem lo16_95 : okLo 16 (13 / 1024) 95 (tbl16.getD 95 0) = true := by decide +kernel
theorem lo16_96 : okLo 16 (13 / 1024) 96 (tbl16.getD 96 0) = true := by decide +kernel
theorem lo16_97 : okLo 16 (13 / 1024) 97 (tbl16.getD 97 0) = true := by decide +kernel
theorem lo16_98 : okLo 16 (13 / 1024) 98 (tbl16.getD 98 0) = true := by decide +kernel
theorem lo16_99 : okLo 16 (13 / 1024) 99 (tbl16.getD 99 0) = true := by decide +kernel
theorem lo16_100 : okLo 16 (13 / 1024) 100 (tbl16.getD 100 0) = true := by decide +kernel
theorem lo16_101 : okLo 16 (13 / 1024) 101 (tbl16.getD 101 0) = true := by decide +kernel
theorem lo16_102 : okLo 16 (13 / 1024) 102 (tbl16.getD 102 0) = true := by decide +kernel
theorem lo16_103 : okLo 16 (13 / 1024) 103 (tbl16.getD 103 0) = true := by decide +kernel
theorem lo16_104 : okLo 16 (13 / 1024) 104 (tbl16.getD 104 0) = true := by decide +kernel
theorem lo16_105 : okLo 16 (13 / 1024) 105 (tbl16.getD 105 0) = true := by decide +kernel
theorem lo16_106 : okLo 16 (13 / 1024) 106 (tbl16.getD 106 0) = true := by decide +kernel
theorem lo16_107 : okLo 16 (13 / 1024) 107 (tbl16.getD 107 0) = true := by decide +kernel
theorem lo16_108 : okLo 16 (13 / 1024) 108 (tbl16.getD 108 0) = true := by decide +kernel
theorem lo16_109 : okLo 16 (13 / 1024) 109 (tbl16.getD 109 0) = true := by decide +kernel
theorem lo16_110 : okLo 16 (13 / 1024) 110 (tbl16.getD 110 0) = true := by decide +kernel
theorem lo16_111 : okLo 16 (13 / 1024) 111 (tbl16.getD 111 0) = true := by decide +kernel
theorem lo16_112 : okLo 16 (13 / 1024) 112 (tbl16.getD 112 0) = true := by decide +kernel
theorem lo16_113 : okLo 16 (13 / 1024) 113 (tbl16.getD 113 0) = true := by decide +kernel
theorem lo16_114 : okLo 16 (13 / 1024) 114 (tbl16.getD 114 0) = true := by decide +kernel
theorem lo16_115 : okLo 16 (13 / 1024) 115 (tbl16.getD 115 0) = true := by decide +kernel
theorem lo16_116 : okLo 16 (13 / 1024) 116 (tbl16.getD 116 0) = true := by decide +kernel
theorem lo16_117 : okLo 16 (13 / 1024) 117 (tbl16.getD 117 0) = true := by decide +kernel
theorem lo16_118 : okLo 16 (13 / 1024) 118 (tbl16.getD 118 0) = true := by decide +kernel
theorem lo16_119 : okLo 16 (13 / 1024) 119 (tbl16.getD 119 0) = true := by decide +kernel
theorem lo16_120 : okLo 16 (13 / 1024) 120 (tbl16.getD 120 0) = true := by decide +kernel
theorem lo16_121 : okLo 16 (13 / 1024) 121 (tbl16.getD 121 0) = true := by decide +kernel
theorem lo16_122 : okLo 16 (13 / 1024) 122 (tbl16.getD 122 0) = true := by decide +kernel
theorem lo16_123 : okLo 16 (13 / 1024) 123 (tbl16.getD 123 0) = true := by decide +kernel
theorem lo16_124 : okLo 16 (13 / 1024) 124 (tbl16.getD 124 0) = true := by decide +kernel
theorem lo16_125 : okLo 16 (13 / 1024) 125 (tbl16.getD 125 0) = true := by decide +kernel
theorem lo16_126 : okLo 16 (13 / 1024) 126 (tbl16.getD 126 0) = true := by decide +kernel
theorem lo16_127 : okLo 16 (13 / 1024) 127 (tbl16.getD 127 0) = true := by decide +kernel
theorem lo16_128 : okLo 16 (13 / 1024) 128 (tbl16.getD 128 0) = true := by decide +kernel

/-- All 129 nodes at `t = 16`. -/
theorem chk16_nodes : chkLo 16 (13 / 1024) tbl16 0 129 = true := by
  refine chkLo_cons _ _ _ 0 128 lo16_0 ?_
  refine chkLo_cons _ _ _ 1 127 lo16_1 ?_
  refine chkLo_cons _ _ _ 2 126 lo16_2 ?_
  refine chkLo_cons _ _ _ 3 125 lo16_3 ?_
  refine chkLo_cons _ _ _ 4 124 lo16_4 ?_
  refine chkLo_cons _ _ _ 5 123 lo16_5 ?_
  refine chkLo_cons _ _ _ 6 122 lo16_6 ?_
  refine chkLo_cons _ _ _ 7 121 lo16_7 ?_
  refine chkLo_cons _ _ _ 8 120 lo16_8 ?_
  refine chkLo_cons _ _ _ 9 119 lo16_9 ?_
  refine chkLo_cons _ _ _ 10 118 lo16_10 ?_
  refine chkLo_cons _ _ _ 11 117 lo16_11 ?_
  refine chkLo_cons _ _ _ 12 116 lo16_12 ?_
  refine chkLo_cons _ _ _ 13 115 lo16_13 ?_
  refine chkLo_cons _ _ _ 14 114 lo16_14 ?_
  refine chkLo_cons _ _ _ 15 113 lo16_15 ?_
  refine chkLo_cons _ _ _ 16 112 lo16_16 ?_
  refine chkLo_cons _ _ _ 17 111 lo16_17 ?_
  refine chkLo_cons _ _ _ 18 110 lo16_18 ?_
  refine chkLo_cons _ _ _ 19 109 lo16_19 ?_
  refine chkLo_cons _ _ _ 20 108 lo16_20 ?_
  refine chkLo_cons _ _ _ 21 107 lo16_21 ?_
  refine chkLo_cons _ _ _ 22 106 lo16_22 ?_
  refine chkLo_cons _ _ _ 23 105 lo16_23 ?_
  refine chkLo_cons _ _ _ 24 104 lo16_24 ?_
  refine chkLo_cons _ _ _ 25 103 lo16_25 ?_
  refine chkLo_cons _ _ _ 26 102 lo16_26 ?_
  refine chkLo_cons _ _ _ 27 101 lo16_27 ?_
  refine chkLo_cons _ _ _ 28 100 lo16_28 ?_
  refine chkLo_cons _ _ _ 29 99 lo16_29 ?_
  refine chkLo_cons _ _ _ 30 98 lo16_30 ?_
  refine chkLo_cons _ _ _ 31 97 lo16_31 ?_
  refine chkLo_cons _ _ _ 32 96 lo16_32 ?_
  refine chkLo_cons _ _ _ 33 95 lo16_33 ?_
  refine chkLo_cons _ _ _ 34 94 lo16_34 ?_
  refine chkLo_cons _ _ _ 35 93 lo16_35 ?_
  refine chkLo_cons _ _ _ 36 92 lo16_36 ?_
  refine chkLo_cons _ _ _ 37 91 lo16_37 ?_
  refine chkLo_cons _ _ _ 38 90 lo16_38 ?_
  refine chkLo_cons _ _ _ 39 89 lo16_39 ?_
  refine chkLo_cons _ _ _ 40 88 lo16_40 ?_
  refine chkLo_cons _ _ _ 41 87 lo16_41 ?_
  refine chkLo_cons _ _ _ 42 86 lo16_42 ?_
  refine chkLo_cons _ _ _ 43 85 lo16_43 ?_
  refine chkLo_cons _ _ _ 44 84 lo16_44 ?_
  refine chkLo_cons _ _ _ 45 83 lo16_45 ?_
  refine chkLo_cons _ _ _ 46 82 lo16_46 ?_
  refine chkLo_cons _ _ _ 47 81 lo16_47 ?_
  refine chkLo_cons _ _ _ 48 80 lo16_48 ?_
  refine chkLo_cons _ _ _ 49 79 lo16_49 ?_
  refine chkLo_cons _ _ _ 50 78 lo16_50 ?_
  refine chkLo_cons _ _ _ 51 77 lo16_51 ?_
  refine chkLo_cons _ _ _ 52 76 lo16_52 ?_
  refine chkLo_cons _ _ _ 53 75 lo16_53 ?_
  refine chkLo_cons _ _ _ 54 74 lo16_54 ?_
  refine chkLo_cons _ _ _ 55 73 lo16_55 ?_
  refine chkLo_cons _ _ _ 56 72 lo16_56 ?_
  refine chkLo_cons _ _ _ 57 71 lo16_57 ?_
  refine chkLo_cons _ _ _ 58 70 lo16_58 ?_
  refine chkLo_cons _ _ _ 59 69 lo16_59 ?_
  refine chkLo_cons _ _ _ 60 68 lo16_60 ?_
  refine chkLo_cons _ _ _ 61 67 lo16_61 ?_
  refine chkLo_cons _ _ _ 62 66 lo16_62 ?_
  refine chkLo_cons _ _ _ 63 65 lo16_63 ?_
  refine chkLo_cons _ _ _ 64 64 lo16_64 ?_
  refine chkLo_cons _ _ _ 65 63 lo16_65 ?_
  refine chkLo_cons _ _ _ 66 62 lo16_66 ?_
  refine chkLo_cons _ _ _ 67 61 lo16_67 ?_
  refine chkLo_cons _ _ _ 68 60 lo16_68 ?_
  refine chkLo_cons _ _ _ 69 59 lo16_69 ?_
  refine chkLo_cons _ _ _ 70 58 lo16_70 ?_
  refine chkLo_cons _ _ _ 71 57 lo16_71 ?_
  refine chkLo_cons _ _ _ 72 56 lo16_72 ?_
  refine chkLo_cons _ _ _ 73 55 lo16_73 ?_
  refine chkLo_cons _ _ _ 74 54 lo16_74 ?_
  refine chkLo_cons _ _ _ 75 53 lo16_75 ?_
  refine chkLo_cons _ _ _ 76 52 lo16_76 ?_
  refine chkLo_cons _ _ _ 77 51 lo16_77 ?_
  refine chkLo_cons _ _ _ 78 50 lo16_78 ?_
  refine chkLo_cons _ _ _ 79 49 lo16_79 ?_
  refine chkLo_cons _ _ _ 80 48 lo16_80 ?_
  refine chkLo_cons _ _ _ 81 47 lo16_81 ?_
  refine chkLo_cons _ _ _ 82 46 lo16_82 ?_
  refine chkLo_cons _ _ _ 83 45 lo16_83 ?_
  refine chkLo_cons _ _ _ 84 44 lo16_84 ?_
  refine chkLo_cons _ _ _ 85 43 lo16_85 ?_
  refine chkLo_cons _ _ _ 86 42 lo16_86 ?_
  refine chkLo_cons _ _ _ 87 41 lo16_87 ?_
  refine chkLo_cons _ _ _ 88 40 lo16_88 ?_
  refine chkLo_cons _ _ _ 89 39 lo16_89 ?_
  refine chkLo_cons _ _ _ 90 38 lo16_90 ?_
  refine chkLo_cons _ _ _ 91 37 lo16_91 ?_
  refine chkLo_cons _ _ _ 92 36 lo16_92 ?_
  refine chkLo_cons _ _ _ 93 35 lo16_93 ?_
  refine chkLo_cons _ _ _ 94 34 lo16_94 ?_
  refine chkLo_cons _ _ _ 95 33 lo16_95 ?_
  refine chkLo_cons _ _ _ 96 32 lo16_96 ?_
  refine chkLo_cons _ _ _ 97 31 lo16_97 ?_
  refine chkLo_cons _ _ _ 98 30 lo16_98 ?_
  refine chkLo_cons _ _ _ 99 29 lo16_99 ?_
  refine chkLo_cons _ _ _ 100 28 lo16_100 ?_
  refine chkLo_cons _ _ _ 101 27 lo16_101 ?_
  refine chkLo_cons _ _ _ 102 26 lo16_102 ?_
  refine chkLo_cons _ _ _ 103 25 lo16_103 ?_
  refine chkLo_cons _ _ _ 104 24 lo16_104 ?_
  refine chkLo_cons _ _ _ 105 23 lo16_105 ?_
  refine chkLo_cons _ _ _ 106 22 lo16_106 ?_
  refine chkLo_cons _ _ _ 107 21 lo16_107 ?_
  refine chkLo_cons _ _ _ 108 20 lo16_108 ?_
  refine chkLo_cons _ _ _ 109 19 lo16_109 ?_
  refine chkLo_cons _ _ _ 110 18 lo16_110 ?_
  refine chkLo_cons _ _ _ 111 17 lo16_111 ?_
  refine chkLo_cons _ _ _ 112 16 lo16_112 ?_
  refine chkLo_cons _ _ _ 113 15 lo16_113 ?_
  refine chkLo_cons _ _ _ 114 14 lo16_114 ?_
  refine chkLo_cons _ _ _ 115 13 lo16_115 ?_
  refine chkLo_cons _ _ _ 116 12 lo16_116 ?_
  refine chkLo_cons _ _ _ 117 11 lo16_117 ?_
  refine chkLo_cons _ _ _ 118 10 lo16_118 ?_
  refine chkLo_cons _ _ _ 119 9 lo16_119 ?_
  refine chkLo_cons _ _ _ 120 8 lo16_120 ?_
  refine chkLo_cons _ _ _ 121 7 lo16_121 ?_
  refine chkLo_cons _ _ _ 122 6 lo16_122 ?_
  refine chkLo_cons _ _ _ 123 5 lo16_123 ?_
  refine chkLo_cons _ _ _ 124 4 lo16_124 ?_
  refine chkLo_cons _ _ _ 125 3 lo16_125 ?_
  refine chkLo_cons _ _ _ 126 2 lo16_126 ?_
  refine chkLo_cons _ _ _ 127 1 lo16_127 ?_
  exact chkLo_cons _ _ _ 128 0 lo16_128 rfl

/-- Certified node lower bounds for `gint 16`. -/
theorem nodes16 (j : ℕ) (hj : j ≤ 2 * 64) :
    ((tv tbl16 j : ℚ) : ℝ) ≤ gint 16 ((j : ℝ) * (((13 / 512 : ℚ) : ℝ) / 2)) := by
  have h := chkLo_sound 16 (13 / 1024) tbl16 (by norm_num) 0 129 chk16_nodes j (Nat.zero_le _)
    (by omega)
  rw [g_eq, show ((16 : ℚ) : ℝ) = 16 by norm_num] at h
  exact h

/-- `M4fin 16 ≤ 847` (from `XirConstants.A_ub`). -/
theorem M4fin_16 : M4fin 16 ≤ 847 := by
  obtain ⟨H0, H1, H2, H3, H4⟩ := XirConstants.A_ub
  rw [IntegrandLip4.M4fin, XirConstants.Tt_val 16 (by norm_num)]; norm_num; linarith

/-- The rational comparison at `t = 16` (threshold + error < certified Simpson lower sum). -/
theorem q16 : (1 / 2 / (1 / 4 + 16 ^ 2) + (847 * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000)
    : ℚ) < 13 / 512 / 6 * S3 (tv tbl16) 64 := by
  decide +kernel

/-- **`Ξ(16) < 0`**, kernel-checked (beyond Rocq; the Rocq file proves no sign). -/
theorem xir_16_neg : xir 16 < 0 := by
  have HE := ReTC_simpson_64 16 847 M4fin_16
  have HS := ssum_ge_of_nodes (gint 16) (13 / 512) (by norm_num) (tv tbl16) 64 nodes16
  have hq : ((1 / 2 / (1 / 4 + 16 ^ 2) + (847 * (13 / 8) ^ 5 / (720 * 64 ^ 4)
      + 6 / 100000000) : ℚ) : ℝ) < ((13 / 512 / 6 * S3 (tv tbl16) 64 : ℚ) : ℝ) := by
    exact_mod_cast q16
  have hA : ((1 / 2 / (1 / 4 + 16 ^ 2) + (847 * (13 / 8) ^ 5 / (720 * 64 ^ 4)
      + 6 / 100000000) : ℚ) : ℝ) = (2 * (4⁻¹ + (16 : ℝ) ^ 2))⁻¹
        + (847 * (13 / 8) ^ 5 / (720 * 64 ^ 4) + 6 / 100000000) := by
    push_cast; norm_num
  exact xir_neg_of_gen 16 _ _ HE (by linarith) (by norm_num)

/-- `ξ(½ + 16i) ≠ 0` (`ξ = TDLean.FE.xi`). -/
theorem xi_ne_zero_16 : TDLean.FE.xi (1 / 2 + (16 : ℝ) * Complex.I) ≠ 0 := fun h =>
  xir_16_neg.ne ((ZeroCounting.xir_zero_iff_xi 16).2 h)

/-- A zero of `Ξ` in `(14, 16)` (IVT with `XirSignChange.xir_14_pos`). -/
theorem xir_zero_14_16 : ∃ t ∈ Ioo (14 : ℝ) 16, xir t = 0 := by
  obtain ⟨t, ht, hz⟩ := ZeroCounting.sign_change_zero_down 14 16 (by norm_num)
    xir_14_pos xir_16_neg
  exact ⟨t, ht, (BerryKeatingDilation.spec_Bxi_xir t).1 hz⟩

end TDLean.Spectral.FirstZeroChk16
