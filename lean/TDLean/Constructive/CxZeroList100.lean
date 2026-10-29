/-
  TDLean.Constructive.CxZeroList100 -- **zeros of `ζ` on the critical line, from the certificates** (W583):
  the sign of `Ξ` at the integer heights 52, 535, 555, 57, 585, 60, 605, 615, 645, 66, 665, 68, 69, 705, 715, 73, 75, 765, 77, 78, 785, 80, 825, 84, 845, 855, 87, 88, 885, 895, 92, 935, 94, 95, 955, 965, 98, 995 (`Cx.xi_nonpos_of_boxes`,
  `Cx.xi_nonneg_of_boxes` on the `ζ` boxes and phase brackets of `CxZetaHalfNN`, `CxPhaseHalfNN`), and a sign change
  on each of the intervals (`Cx.zero_between`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZetaHalf52
import TDLean.Constructive.CxPhaseHalf52
import TDLean.Constructive.CxZetaHalf535
import TDLean.Constructive.CxPhaseHalf535
import TDLean.Constructive.CxZetaHalf555
import TDLean.Constructive.CxPhaseHalf555
import TDLean.Constructive.CxZetaHalf57
import TDLean.Constructive.CxPhaseHalf57
import TDLean.Constructive.CxZetaHalf585
import TDLean.Constructive.CxPhaseHalf585
import TDLean.Constructive.CxZetaHalf60
import TDLean.Constructive.CxPhaseHalf60
import TDLean.Constructive.CxZetaHalf605
import TDLean.Constructive.CxPhaseHalf605
import TDLean.Constructive.CxZetaHalf615
import TDLean.Constructive.CxPhaseHalf615
import TDLean.Constructive.CxZetaHalf645
import TDLean.Constructive.CxPhaseHalf645
import TDLean.Constructive.CxZetaHalf66
import TDLean.Constructive.CxPhaseHalf66
import TDLean.Constructive.CxZetaHalf665
import TDLean.Constructive.CxPhaseHalf665
import TDLean.Constructive.CxZetaHalf68
import TDLean.Constructive.CxPhaseHalf68
import TDLean.Constructive.CxZetaHalf69
import TDLean.Constructive.CxPhaseHalf69
import TDLean.Constructive.CxZetaHalf705
import TDLean.Constructive.CxPhaseHalf705
import TDLean.Constructive.CxZetaHalf715
import TDLean.Constructive.CxPhaseHalf715
import TDLean.Constructive.CxZetaHalf73
import TDLean.Constructive.CxPhaseHalf73
import TDLean.Constructive.CxZetaHalf75
import TDLean.Constructive.CxPhaseHalf75
import TDLean.Constructive.CxZetaHalf765
import TDLean.Constructive.CxPhaseHalf765
import TDLean.Constructive.CxZetaHalf77
import TDLean.Constructive.CxPhaseHalf77
import TDLean.Constructive.CxZetaHalf78
import TDLean.Constructive.CxPhaseHalf78
import TDLean.Constructive.CxZetaHalf785
import TDLean.Constructive.CxPhaseHalf785
import TDLean.Constructive.CxZetaHalf80
import TDLean.Constructive.CxPhaseHalf80
import TDLean.Constructive.CxZetaHalf825
import TDLean.Constructive.CxPhaseHalf825
import TDLean.Constructive.CxZetaHalf84
import TDLean.Constructive.CxPhaseHalf84
import TDLean.Constructive.CxZetaHalf845
import TDLean.Constructive.CxPhaseHalf845
import TDLean.Constructive.CxZetaHalf855
import TDLean.Constructive.CxPhaseHalf855
import TDLean.Constructive.CxZetaHalf87
import TDLean.Constructive.CxPhaseHalf87
import TDLean.Constructive.CxZetaHalf88
import TDLean.Constructive.CxPhaseHalf88
import TDLean.Constructive.CxZetaHalf885
import TDLean.Constructive.CxPhaseHalf885
import TDLean.Constructive.CxZetaHalf895
import TDLean.Constructive.CxPhaseHalf895
import TDLean.Constructive.CxZetaHalf92
import TDLean.Constructive.CxPhaseHalf92
import TDLean.Constructive.CxZetaHalf935
import TDLean.Constructive.CxPhaseHalf935
import TDLean.Constructive.CxZetaHalf94
import TDLean.Constructive.CxPhaseHalf94
import TDLean.Constructive.CxZetaHalf95
import TDLean.Constructive.CxPhaseHalf95
import TDLean.Constructive.CxZetaHalf955
import TDLean.Constructive.CxPhaseHalf955
import TDLean.Constructive.CxZetaHalf965
import TDLean.Constructive.CxPhaseHalf965
import TDLean.Constructive.CxZetaHalf98
import TDLean.Constructive.CxPhaseHalf98
import TDLean.Constructive.CxZetaHalf995
import TDLean.Constructive.CxPhaseHalf995

namespace TDLean.Constructive

open Q

namespace Cx

abbrev zb52 : ZBox := ((⟨868469, 500000, by decide⟩, ⟨1741813, 1000000, by decide⟩), (⟨-63037, 125000, by decide⟩, ⟨-499421, 1000000, by decide⟩))

theorem zline52_box : InZB (zLine (R.ofQ t52)) zb52 :=
  ⟨zeta_half52.1, zeta_half52.2.1, zeta_half52.2.2.1, zeta_half52.2.2.2⟩

/-- `Ξ(52) ≥ 0`: `phX(52) ≈ -1.810`. -/
theorem xi52_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t52)) :=
  xi_nonneg_of_boxes (m := 0) (k := 4) phase_half52 zline52_box (by decide +kernel) (by decide +kernel)

abbrev zb535 : ZBox := ((⟨386553, 1000000, by decide⟩, ⟨48917, 125000, by decide⟩), (⟨2459, 2000, by decide⟩, ⟨1234283, 1000000, by decide⟩))

theorem zline535_box : InZB (zLine (R.ofQ t535)) zb535 :=
  ⟨zeta_half535.1, zeta_half535.2.1, zeta_half535.2.2.1, zeta_half535.2.2.2⟩

/-- `Ξ(535) ≤ 0`: `phX(535) ≈ +1.292`. -/
theorem xi535_nonpos : R.Le (RXi (R.ofQ t535)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 4) phase_half535 zline535_box (by decide +kernel) (by decide +kernel)

abbrev zb555 : ZBox := ((⟨1343161, 1000000, by decide⟩, ⟨1348033, 1000000, by decide⟩), (⟨-168181, 100000, by decide⟩, ⟨-1676939, 1000000, by decide⟩))

theorem zline555_box : InZB (zLine (R.ofQ t555)) zb555 :=
  ⟨zeta_half555.1, zeta_half555.2.1, zeta_half555.2.2.1, zeta_half555.2.2.2⟩

/-- `Ξ(555) ≤ 0`: `phX(555) ≈ +2.152`. -/
theorem xi555_nonpos : R.Le (RXi (R.ofQ t555)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 5) phase_half555 zline555_box (by decide +kernel) (by decide +kernel)

abbrev zb57 : ZBox := ((⟨47221, 50000, by decide⟩, ⟨94951, 100000, by decide⟩), (⟨648647, 1000000, by decide⟩, ⟨653737, 1000000, by decide⟩))

theorem zline57_box : InZB (zLine (R.ofQ t57)) zb57 :=
  ⟨zeta_half57.1, zeta_half57.2.1, zeta_half57.2.2.1, zeta_half57.2.2.2⟩

/-- `Ξ(57) ≥ 0`: `phX(57) ≈ -1.149`. -/
theorem xi57_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t57)) :=
  xi_nonneg_of_boxes (m := 0) (k := 5) phase_half57 zline57_box (by decide +kernel) (by decide +kernel)

abbrev zb585 : ZBox := ((⟨62369, 100000, by decide⟩, ⟨628691, 1000000, by decide⟩), (⟨-112319, 100000, by decide⟩, ⟨-1118189, 1000000, by decide⟩))

theorem zline585_box : InZB (zLine (R.ofQ t585)) zb585 :=
  ⟨zeta_half585.1, zeta_half585.2.1, zeta_half585.2.2.1, zeta_half585.2.2.2⟩

/-- `Ξ(585) ≥ 0`: `phX(585) ≈ -1.284`. -/
theorem xi585_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t585)) :=
  xi_nonneg_of_boxes (m := 0) (k := 5) phase_half585 zline585_box (by decide +kernel) (by decide +kernel)

abbrev zb60 : ZBox := ((⟨53859, 100000, by decide⟩, ⟨135951, 250000, by decide⟩), (⟨224563, 1000000, by decide⟩, ⟨229777, 1000000, by decide⟩))

theorem zline60_box : InZB (zLine (R.ofQ t60)) zb60 :=
  ⟨zeta_half60.1, zeta_half60.2.1, zeta_half60.2.2.1, zeta_half60.2.2.2⟩

/-- `Ξ(60) ≤ 0`: `phX(60) ≈ +0.587`. -/
theorem xi60_nonpos : R.Le (RXi (R.ofQ t60)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 5) phase_half60 zline60_box (by decide +kernel) (by decide +kernel)

abbrev zb605 : ZBox := ((⟨105201, 250000, by decide⟩, ⟨42589, 100000, by decide⟩), (⟨-18551, 250000, by decide⟩, ⟨-34559, 500000, by decide⟩))

theorem zline605_box : InZB (zLine (R.ofQ t605)) zb605 :=
  ⟨zeta_half605.1, zeta_half605.2.1, zeta_half605.2.2.1, zeta_half605.2.2.2⟩

/-- `Ξ(605) ≤ 0`: `phX(605) ≈ +0.429`. -/
theorem xi605_nonpos : R.Le (RXi (R.ofQ t605)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 6) phase_half605 zline605_box (by decide +kernel) (by decide +kernel)

abbrev zb615 : ZBox := ((⟨-386693, 1000000, by decide⟩, ⟨-190783, 500000, by decide⟩), (⟨702013, 500000, by decide⟩, ⟨1409153, 1000000, by decide⟩))

theorem zline615_box : InZB (zLine (R.ofQ t615)) zb615 :=
  ⟨zeta_half615.1, zeta_half615.2.1, zeta_half615.2.2.1, zeta_half615.2.2.2⟩

/-- `Ξ(615) ≥ 0`: `phX(615) ≈ -1.458`. -/
theorem xi615_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t615)) :=
  xi_nonneg_of_boxes (m := 0) (k := 6) phase_half615 zline615_box (by decide +kernel) (by decide +kernel)

abbrev zb645 : ZBox := ((⟨-41471, 500000, by decide⟩, ⟨-19423, 250000, by decide⟩), (⟨-811127, 500000, by decide⟩, ⟨-404251, 250000, by decide⟩))

theorem zline645_box : InZB (zLine (R.ofQ t645)) zb645 :=
  ⟨zeta_half645.1, zeta_half645.2.1, zeta_half645.2.2.1, zeta_half645.2.2.2⟩

/-- `Ξ(645) ≥ 0`: `phX(645) ≈ -1.622`. -/
theorem xi645_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t645)) :=
  xi_nonneg_of_boxes (m := 0) (k := 6) phase_half645 zline645_box (by decide +kernel) (by decide +kernel)

abbrev zb66 : ZBox := ((⟨548977, 500000, by decide⟩, ⟨1103407, 1000000, by decide⟩), (⟨-13253, 50000, by decide⟩, ⟨-129803, 500000, by decide⟩))

theorem zline66_box : InZB (zLine (R.ofQ t66)) zb66 :=
  ⟨zeta_half66.1, zeta_half66.2.1, zeta_half66.2.2.1, zeta_half66.2.2.2⟩

/-- `Ξ(66) ≤ 0`: `phX(66) ≈ +1.132`. -/
theorem xi66_nonpos : R.Le (RXi (R.ofQ t66)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 7) phase_half66 zline66_box (by decide +kernel) (by decide +kernel)

abbrev zb665 : ZBox := ((⟨9271, 15625, by decide⟩, ⟨299337, 500000, by decide⟩), (⟨-645121, 1000000, by decide⟩, ⟨-639791, 1000000, by decide⟩))

theorem zline665_box : InZB (zLine (R.ofQ t665)) zb665 :=
  ⟨zeta_half665.1, zeta_half665.2.1, zeta_half665.2.2.1, zeta_half665.2.2.2⟩

/-- `Ξ(665) ≤ 0`: `phX(665) ≈ +0.876`. -/
theorem xi665_nonpos : R.Le (RXi (R.ofQ t665)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 7) phase_half665 zline665_box (by decide +kernel) (by decide +kernel)

abbrev zb68 : ZBox := ((⟨1191689, 1000000, by decide⟩, ⟨59861, 50000, by decide⟩), (⟨357303, 500000, by decide⟩, ⟨90017, 125000, by decide⟩))

theorem zline68_box : InZB (zLine (R.ofQ t68)) zb68 :=
  ⟨zeta_half68.1, zeta_half68.2.1, zeta_half68.2.2.1, zeta_half68.2.2.2⟩

/-- `Ξ(68) ≥ 0`: `phX(68) ≈ -1.393`. -/
theorem xi68_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t68)) :=
  xi_nonneg_of_boxes (m := 0) (k := 7) phase_half68 zline68_box (by decide +kernel) (by decide +kernel)

abbrev zb69 : ZBox := ((⟨414659, 500000, by decide⟩, ⟨834887, 1000000, by decide⟩), (⟨-320061, 500000, by decide⟩, ⟨-634553, 1000000, by decide⟩))

theorem zline69_box : InZB (zLine (R.ofQ t69)) zb69 :=
  ⟨zeta_half69.1, zeta_half69.2.1, zeta_half69.2.2.1, zeta_half69.2.2.2⟩

/-- `Ξ(69) ≥ 0`: `phX(69) ≈ -1.048`. -/
theorem xi69_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t69)) :=
  xi_nonneg_of_boxes (m := 0) (k := 7) phase_half69 zline69_box (by decide +kernel) (by decide +kernel)

abbrev zb705 : ZBox := ((⟨693117, 500000, by decide⟩, ⟨34793, 25000, by decide⟩), (⟨1126679, 1000000, by decide⟩, ⟨566083, 500000, by decide⟩))

theorem zline705_box : InZB (zLine (R.ofQ t705)) zb705 :=
  ⟨zeta_half705.1, zeta_half705.2.1, zeta_half705.2.2.1, zeta_half705.2.2.2⟩

/-- `Ξ(705) ≤ 0`: `phX(705) ≈ +1.790`. -/
theorem xi705_nonpos : R.Le (RXi (R.ofQ t705)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 7) phase_half705 zline705_box (by decide +kernel) (by decide +kernel)

abbrev zb715 : ZBox := ((⟨304407, 250000, by decide⟩, ⟨1223153, 1000000, by decide⟩), (⟨-717303, 1000000, by decide⟩, ⟨-355889, 500000, by decide⟩))

theorem zline715_box : InZB (zLine (R.ofQ t715)) zb715 :=
  ⟨zeta_half715.1, zeta_half715.2.1, zeta_half715.2.2.1, zeta_half715.2.2.2⟩

/-- `Ξ(715) ≤ 0`: `phX(715) ≈ +1.414`. -/
theorem xi715_nonpos : R.Le (RXi (R.ofQ t715)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 8) phase_half715 zline715_box (by decide +kernel) (by decide +kernel)

abbrev zb73 : ZBox := ((⟨192303, 100000, by decide⟩, ⟨482187, 250000, by decide⟩), (⟨475811, 250000, by decide⟩, ⟨1908963, 1000000, by decide⟩))

theorem zline73_box : InZB (zLine (R.ofQ t73)) zb73 :=
  ⟨zeta_half73.1, zeta_half73.2.1, zeta_half73.2.2.1, zeta_half73.2.2.2⟩

/-- `Ξ(73) ≥ 0`: `phX(73) ≈ -2.710`. -/
theorem xi73_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t73)) :=
  xi_nonneg_of_boxes (m := 0) (k := 8) phase_half73 zline73_box (by decide +kernel) (by decide +kernel)

abbrev zb75 : ZBox := ((⟨-189753, 1000000, by decide⟩, ⟨-183961, 1000000, by decide⟩), (⟨-1618771, 1000000, by decide⟩, ⟨-1612979, 1000000, by decide⟩))

theorem zline75_box : InZB (zLine (R.ofQ t75)) zb75 :=
  ⟨zeta_half75.1, zeta_half75.2.1, zeta_half75.2.2.1, zeta_half75.2.2.2⟩

/-- `Ξ(75) ≥ 0`: `phX(75) ≈ -1.627`. -/
theorem xi75_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t75)) :=
  xi_nonneg_of_boxes (m := 0) (k := 8) phase_half75 zline75_box (by decide +kernel) (by decide +kernel)

abbrev zb765 : ZBox := ((⟨562933, 1000000, by decide⟩, ⟨284323, 500000, by decide⟩), (⟨-249749, 1000000, by decide⟩, ⟨-244037, 1000000, by decide⟩))

theorem zline765_box : InZB (zLine (R.ofQ t765)) zb765 :=
  ⟨zeta_half765.1, zeta_half765.2.1, zeta_half765.2.2.1, zeta_half765.2.2.2⟩

/-- `Ξ(765) ≤ 0`: `phX(765) ≈ +0.617`. -/
theorem xi765_nonpos : R.Le (RXi (R.ofQ t765)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 9) phase_half765 zline765_box (by decide +kernel) (by decide +kernel)

abbrev zb77 : ZBox := ((⟨98819, 1000000, by decide⟩, ⟨104683, 1000000, by decide⟩), (⟨-2737, 15625, by decide⟩, ⟨-21163, 125000, by decide⟩))

theorem zline77_box : InZB (zLine (R.ofQ t77)) zb77 :=
  ⟨zeta_half77.1, zeta_half77.2.1, zeta_half77.2.2.1, zeta_half77.2.2.2⟩

/-- `Ξ(77) ≤ 0`: `phX(77) ≈ +0.200`. -/
theorem xi77_nonpos : R.Le (RXi (R.ofQ t77)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 9) phase_half77 zline77_box (by decide +kernel) (by decide +kernel)

abbrev zb78 : ZBox := ((⟨787799, 1000000, by decide⟩, ⟨793699, 1000000, by decide⟩), (⟨89401, 100000, by decide⟩, ⟨89991, 100000, by decide⟩))

theorem zline78_box : InZB (zLine (R.ofQ t78)) zb78 :=
  ⟨zeta_half78.1, zeta_half78.2.1, zeta_half78.2.2.1, zeta_half78.2.2.2⟩

/-- `Ξ(78) ≥ 0`: `phX(78) ≈ -1.196`. -/
theorem xi78_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t78)) :=
  xi_nonneg_of_boxes (m := 0) (k := 9) phase_half78 zline78_box (by decide +kernel) (by decide +kernel)

abbrev zb785 : ZBox := ((⟨1306269, 1000000, by decide⟩, ⟨262411, 200000, by decide⟩), (⟨286777, 1000000, by decide⟩, ⟨292563, 1000000, by decide⟩))

theorem zline785_box : InZB (zLine (R.ofQ t785)) zb785 :=
  ⟨zeta_half785.1, zeta_half785.2.1, zeta_half785.2.2.1, zeta_half785.2.2.2⟩

/-- `Ξ(785) ≥ 0`: `phX(785) ≈ -1.341`. -/
theorem xi785_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t785)) :=
  xi_nonneg_of_boxes (m := 0) (k := 9) phase_half785 zline785_box (by decide +kernel) (by decide +kernel)

abbrev zb80 : ZBox := ((⟨109069, 500000, by decide⟩, ⟨224109, 1000000, by decide⟩), (⟨78177, 40000, by decide⟩, ⟨490099, 250000, by decide⟩))

theorem zline80_box : InZB (zLine (R.ofQ t80)) zb80 :=
  ⟨zeta_half80.1, zeta_half80.2.1, zeta_half80.2.2.1, zeta_half80.2.2.2⟩

/-- `Ξ(80) ≤ 0`: `phX(80) ≈ +1.970`. -/
theorem xi80_nonpos : R.Le (RXi (R.ofQ t80)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 9) phase_half80 zline80_box (by decide +kernel) (by decide +kernel)

abbrev zb825 : ZBox := ((⟨-10331, 50000, by decide⟩, ⟨-200691, 1000000, by decide⟩), (⟨-237293, 200000, by decide⟩, ⟨-236107, 200000, by decide⟩))

theorem zline825_box : InZB (zLine (R.ofQ t825)) zb825 :=
  ⟨zeta_half825.1, zeta_half825.2.1, zeta_half825.2.2.1, zeta_half825.2.2.2⟩

/-- `Ξ(825) ≤ 0`: `phX(825) ≈ +1.201`. -/
theorem xi825_nonpos : R.Le (RXi (R.ofQ t825)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 10) phase_half825 zline825_box (by decide +kernel) (by decide +kernel)

abbrev zb84 : ZBox := ((⟨497641, 500000, by decide⟩, ⟨62587, 62500, by decide⟩), (⟨-598197, 1000000, by decide⟩, ⟨-296043, 500000, by decide⟩))

theorem zline84_box : InZB (zLine (R.ofQ t84)) zb84 :=
  ⟨zeta_half84.1, zeta_half84.2.1, zeta_half84.2.2.1, zeta_half84.2.2.2⟩

/-- `Ξ(84) ≥ 0`: `phX(84) ≈ -1.162`. -/
theorem xi84_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t84)) :=
  xi_nonneg_of_boxes (m := 0) (k := 10) phase_half84 zline84_box (by decide +kernel) (by decide +kernel)

abbrev zb845 : ZBox := ((⟨17787, 100000, by decide⟩, ⟨18387, 100000, by decide⟩), (⟨-450323, 1000000, by decide⟩, ⟨-444323, 1000000, by decide⟩))

theorem zline845_box : InZB (zLine (R.ofQ t845)) zb845 :=
  ⟨zeta_half845.1, zeta_half845.2.1, zeta_half845.2.2.1, zeta_half845.2.2.2⟩

/-- `Ξ(845) ≥ 0`: `phX(845) ≈ -0.483`. -/
theorem xi845_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t845)) :=
  xi_nonneg_of_boxes (m := 0) (k := 10) phase_half845 zline845_box (by decide +kernel) (by decide +kernel)

abbrev zb855 : ZBox := ((⟨37963, 31250, by decide⟩, ⟨1220851, 1000000, by decide⟩), (⟨115991, 125000, by decide⟩, ⟨933963, 1000000, by decide⟩))

theorem zline855_box : InZB (zLine (R.ofQ t855)) zb855 :=
  ⟨zeta_half855.1, zeta_half855.2.1, zeta_half855.2.2.1, zeta_half855.2.2.2⟩

/-- `Ξ(855) ≤ 0`: `phX(855) ≈ +1.533`. -/
theorem xi855_nonpos : R.Le (RXi (R.ofQ t855)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 10) phase_half855 zline855_box (by decide +kernel) (by decide +kernel)

abbrev zb87 : ZBox := ((⟨13049, 62500, by decide⟩, ⟨53749, 250000, by decide⟩), (⟨-32119, 40000, by decide⟩, ⟨-398381, 500000, by decide⟩))

theorem zline87_box : InZB (zLine (R.ofQ t87)) zb87 :=
  ⟨zeta_half87.1, zeta_half87.2.1, zeta_half87.2.2.1, zeta_half87.2.2.2⟩

/-- `Ξ(87) ≤ 0`: `phX(87) ≈ +0.827`. -/
theorem xi87_nonpos : R.Le (RXi (R.ofQ t87)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 11) phase_half87 zline87_box (by decide +kernel) (by decide +kernel)

abbrev zb88 : ZBox := ((⟨611637, 1000000, by decide⟩, ⟨617883, 1000000, by decide⟩), (⟨171529, 500000, by decide⟩, ⟨43663, 125000, by decide⟩))

theorem zline88_box : InZB (zLine (R.ofQ t88)) zb88 :=
  ⟨zeta_half88.1, zeta_half88.2.1, zeta_half88.2.2.1, zeta_half88.2.2.2⟩

/-- `Ξ(88) ≥ 0`: `phX(88) ≈ -0.706`. -/
theorem xi88_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t88)) :=
  xi_nonneg_of_boxes (m := 0) (k := 11) phase_half88 zline88_box (by decide +kernel) (by decide +kernel)

abbrev zb885 : ZBox := ((⟨519099, 1000000, by decide⟩, ⟨525237, 1000000, by decide⟩), (⟨-80761, 1000000, by decide⟩, ⟨-74623, 1000000, by decide⟩))

theorem zline885_box : InZB (zLine (R.ofQ t885)) zb885 :=
  ⟨zeta_half885.1, zeta_half885.2.1, zeta_half885.2.2.1, zeta_half885.2.2.2⟩

/-- `Ξ(885) ≥ 0`: `phX(885) ≈ -0.528`. -/
theorem xi885_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t885)) :=
  xi_nonneg_of_boxes (m := 0) (k := 11) phase_half885 zline885_box (by decide +kernel) (by decide +kernel)

abbrev zb895 : ZBox := ((⟨-48941, 250000, by decide⟩, ⟨-23699, 125000, by decide⟩), (⟨1962379, 1000000, by decide⟩, ⟨1968551, 1000000, by decide⟩))

theorem zline895_box : InZB (zLine (R.ofQ t895)) zb895 :=
  ⟨zeta_half895.1, zeta_half895.2.1, zeta_half895.2.2.1, zeta_half895.2.2.2⟩

/-- `Ξ(895) ≤ 0`: `phX(895) ≈ +1.975`. -/
theorem xi895_nonpos : R.Le (RXi (R.ofQ t895)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 11) phase_half895 zline895_box (by decide +kernel) (by decide +kernel)

abbrev zb92 : ZBox := ((⟨-165549, 1000000, by decide⟩, ⟨-15917, 100000, by decide⟩), (⟨-1647343, 1000000, by decide⟩, ⟨-328193, 200000, by decide⟩))

theorem zline92_box : InZB (zLine (R.ofQ t92)) zb92 :=
  ⟨zeta_half92.1, zeta_half92.2.1, zeta_half92.2.2.1, zeta_half92.2.2.2⟩

/-- `Ξ(92) ≤ 0`: `phX(92) ≈ +1.652`. -/
theorem xi92_nonpos : R.Le (RXi (R.ofQ t92)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 12) phase_half92 zline92_box (by decide +kernel) (by decide +kernel)

abbrev zb935 : ZBox := ((⟨319317, 250000, by decide⟩, ⟨641787, 500000, by decide⟩), (⟨-391153, 500000, by decide⟩, ⟨-97, 125, by decide⟩))

theorem zline935_box : InZB (zLine (R.ofQ t935)) zb935 :=
  ⟨zeta_half935.1, zeta_half935.2.1, zeta_half935.2.2.1, zeta_half935.2.2.2⟩

/-- `Ξ(935) ≥ 0`: `phX(935) ≈ -1.499`. -/
theorem xi935_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t935)) :=
  xi_nonneg_of_boxes (m := 0) (k := 12) phase_half935 zline935_box (by decide +kernel) (by decide +kernel)

abbrev zb94 : ZBox := ((⟨356293, 1000000, by decide⟩, ⟨362737, 1000000, by decide⟩), (⟨-992821, 1000000, by decide⟩, ⟨-986377, 1000000, by decide⟩))

theorem zline94_box : InZB (zLine (R.ofQ t94)) zb94 :=
  ⟨zeta_half94.1, zeta_half94.2.1, zeta_half94.2.2.1, zeta_half94.2.2.2⟩

/-- `Ξ(94) ≥ 0`: `phX(94) ≈ -1.053`. -/
theorem xi94_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t94)) :=
  xi_nonneg_of_boxes (m := 0) (k := 12) phase_half94 zline94_box (by decide +kernel) (by decide +kernel)

abbrev zb95 : ZBox := ((⟨340301, 1000000, by decide⟩, ⟨173389, 500000, by decide⟩), (⟨107007, 500000, by decide⟩, ⟨22049, 100000, by decide⟩))

theorem zline95_box : InZB (zLine (R.ofQ t95)) zb95 :=
  ⟨zeta_half95.1, zeta_half95.2.1, zeta_half95.2.2.1, zeta_half95.2.2.2⟩

/-- `Ξ(95) ≤ 0`: `phX(95) ≈ +0.406`. -/
theorem xi95_nonpos : R.Le (RXi (R.ofQ t95)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 12) phase_half95 zline95_box (by decide +kernel) (by decide +kernel)

abbrev zb955 : ZBox := ((⟨219681, 500000, by decide⟩, ⟨222867, 500000, by decide⟩), (⟨-54647, 1000000, by decide⟩, ⟨-1931, 40000, by decide⟩))

theorem zline955_box : InZB (zLine (R.ofQ t955)) zb955 :=
  ⟨zeta_half955.1, zeta_half955.2.1, zeta_half955.2.2.1, zeta_half955.2.2.2⟩

/-- `Ξ(955) ≤ 0`: `phX(955) ≈ +0.446`. -/
theorem xi955_nonpos : R.Le (RXi (R.ofQ t955)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 13) phase_half955 zline955_box (by decide +kernel) (by decide +kernel)

abbrev zb965 : ZBox := ((⟨-32517, 250000, by decide⟩, ⟨-123663, 1000000, by decide⟩), (⟨687333, 500000, by decide⟩, ⟨1381071, 1000000, by decide⟩))

theorem zline965_box : InZB (zLine (R.ofQ t965)) zb965 :=
  ⟨zeta_half965.1, zeta_half965.2.1, zeta_half965.2.2.1, zeta_half965.2.2.2⟩

/-- `Ξ(965) ≥ 0`: `phX(965) ≈ -1.384`. -/
theorem xi965_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t965)) :=
  xi_nonneg_of_boxes (m := 0) (k := 13) phase_half965 zline965_box (by decide +kernel) (by decide +kernel)

abbrev zb98 : ZBox := ((⟨1137239, 500000, by decide⟩, ⟨45621, 20000, by decide⟩), (⟨-944737, 1000000, by decide⟩, ⟨-234541, 250000, by decide⟩))

theorem zline98_box : InZB (zLine (R.ofQ t98)) zb98 :=
  ⟨zeta_half98.1, zeta_half98.2.1, zeta_half98.2.2.1, zeta_half98.2.2.2⟩

/-- `Ξ(98) ≥ 0`: `phX(98) ≈ -2.465`. -/
theorem xi98_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t98)) :=
  xi_nonneg_of_boxes (m := 0) (k := 13) phase_half98 zline98_box (by decide +kernel) (by decide +kernel)

abbrev zb995 : ZBox := ((⟨158903, 100000, by decide⟩, ⟨1595531, 1000000, by decide⟩), (⟨1293947, 1000000, by decide⟩, ⟨1300449, 1000000, by decide⟩))

theorem zline995_box : InZB (zLine (R.ofQ t995)) zb995 :=
  ⟨zeta_half995.1, zeta_half995.2.1, zeta_half995.2.2.1, zeta_half995.2.2.2⟩

/-- `Ξ(995) ≤ 0`: `phX(995) ≈ +2.054`. -/
theorem xi995_nonpos : R.Le (RXi (R.ofQ t995)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 13) phase_half995 zline995_box (by decide +kernel) (by decide +kernel)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [52, 107/2]`.** -/
theorem zeta_zero_52_535 : ∃ γ : R, R.Le (R.ofQ t52) γ ∧ R.Le γ (R.ofQ t535) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi52_nonneg, xi535_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [111/2, 57]`.** -/
theorem zeta_zero_555_57 : ∃ γ : R, R.Le (R.ofQ t555) γ ∧ R.Le γ (R.ofQ t57) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi555_nonpos, xi57_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [117/2, 60]`.** -/
theorem zeta_zero_585_60 : ∃ γ : R, R.Le (R.ofQ t585) γ ∧ R.Le γ (R.ofQ t60) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi585_nonneg, xi60_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [121/2, 123/2]`.** -/
theorem zeta_zero_605_615 : ∃ γ : R, R.Le (R.ofQ t605) γ ∧ R.Le γ (R.ofQ t615) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi605_nonpos, xi615_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [129/2, 66]`.** -/
theorem zeta_zero_645_66 : ∃ γ : R, R.Le (R.ofQ t645) γ ∧ R.Le γ (R.ofQ t66) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi645_nonneg, xi66_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [133/2, 68]`.** -/
theorem zeta_zero_665_68 : ∃ γ : R, R.Le (R.ofQ t665) γ ∧ R.Le γ (R.ofQ t68) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi665_nonpos, xi68_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [69, 141/2]`.** -/
theorem zeta_zero_69_705 : ∃ γ : R, R.Le (R.ofQ t69) γ ∧ R.Le γ (R.ofQ t705) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi69_nonneg, xi705_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [143/2, 73]`.** -/
theorem zeta_zero_715_73 : ∃ γ : R, R.Le (R.ofQ t715) γ ∧ R.Le γ (R.ofQ t73) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi715_nonpos, xi73_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [75, 153/2]`.** -/
theorem zeta_zero_75_765 : ∃ γ : R, R.Le (R.ofQ t75) γ ∧ R.Le γ (R.ofQ t765) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi75_nonneg, xi765_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [77, 78]`.** -/
theorem zeta_zero_77_78 : ∃ γ : R, R.Le (R.ofQ t77) γ ∧ R.Le γ (R.ofQ t78) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi77_nonpos, xi78_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [157/2, 80]`.** -/
theorem zeta_zero_785_80 : ∃ γ : R, R.Le (R.ofQ t785) γ ∧ R.Le γ (R.ofQ t80) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi785_nonneg, xi80_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [165/2, 84]`.** -/
theorem zeta_zero_825_84 : ∃ γ : R, R.Le (R.ofQ t825) γ ∧ R.Le γ (R.ofQ t84) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi825_nonpos, xi84_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [169/2, 171/2]`.** -/
theorem zeta_zero_845_855 : ∃ γ : R, R.Le (R.ofQ t845) γ ∧ R.Le γ (R.ofQ t855) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi845_nonneg, xi855_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [87, 88]`.** -/
theorem zeta_zero_87_88 : ∃ γ : R, R.Le (R.ofQ t87) γ ∧ R.Le γ (R.ofQ t88) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi87_nonpos, xi88_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [177/2, 179/2]`.** -/
theorem zeta_zero_885_895 : ∃ γ : R, R.Le (R.ofQ t885) γ ∧ R.Le γ (R.ofQ t895) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi885_nonneg, xi895_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [92, 187/2]`.** -/
theorem zeta_zero_92_935 : ∃ γ : R, R.Le (R.ofQ t92) γ ∧ R.Le γ (R.ofQ t935) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi92_nonpos, xi935_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [94, 95]`.** -/
theorem zeta_zero_94_95 : ∃ γ : R, R.Le (R.ofQ t94) γ ∧ R.Le γ (R.ofQ t95) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi94_nonneg, xi95_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [191/2, 193/2]`.** -/
theorem zeta_zero_955_965 : ∃ γ : R, R.Le (R.ofQ t955) γ ∧ R.Le γ (R.ofQ t965) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inl ⟨xi955_nonpos, xi965_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [98, 199/2]`.** -/
theorem zeta_zero_98_995 : ∃ γ : R, R.Le (R.ofQ t98) γ ∧ R.Le γ (R.ofQ t995) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 100) (by decide) (by decide) (Or.inr ⟨xi98_nonneg, xi995_nonpos⟩)

/-- **Zeros on the critical line**, one in each of the disjoint intervals. -/
theorem zeros_new_100 :
    (∃ γ : R, R.Le (R.ofQ t52) γ ∧ R.Le γ (R.ofQ t535) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t555) γ ∧ R.Le γ (R.ofQ t57) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t585) γ ∧ R.Le γ (R.ofQ t60) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t605) γ ∧ R.Le γ (R.ofQ t615) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t645) γ ∧ R.Le γ (R.ofQ t66) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t665) γ ∧ R.Le γ (R.ofQ t68) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t69) γ ∧ R.Le γ (R.ofQ t705) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t715) γ ∧ R.Le γ (R.ofQ t73) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t75) γ ∧ R.Le γ (R.ofQ t765) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t77) γ ∧ R.Le γ (R.ofQ t78) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t785) γ ∧ R.Le γ (R.ofQ t80) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t825) γ ∧ R.Le γ (R.ofQ t84) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t845) γ ∧ R.Le γ (R.ofQ t855) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t87) γ ∧ R.Le γ (R.ofQ t88) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t885) γ ∧ R.Le γ (R.ofQ t895) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t92) γ ∧ R.Le γ (R.ofQ t935) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t94) γ ∧ R.Le γ (R.ofQ t95) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t955) γ ∧ R.Le γ (R.ofQ t965) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t98) γ ∧ R.Le γ (R.ofQ t995) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) :=
  ⟨zeta_zero_52_535, zeta_zero_555_57, zeta_zero_585_60, zeta_zero_605_615, zeta_zero_645_66, zeta_zero_665_68, zeta_zero_69_705, zeta_zero_715_73, zeta_zero_75_765, zeta_zero_77_78, zeta_zero_785_80, zeta_zero_825_84, zeta_zero_845_855, zeta_zero_87_88, zeta_zero_885_895, zeta_zero_92_935, zeta_zero_94_95, zeta_zero_955_965, zeta_zero_98_995⟩

end Cx

end TDLean.Constructive
