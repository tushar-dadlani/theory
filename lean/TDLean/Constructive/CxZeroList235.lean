/-
  TDLean.Constructive.CxZeroList235 -- **zeros of `ζ` on the critical line, from the certificates** (W700):
  the sign of `Ξ` at the heights 201, 2015, 20225, 20275, 204, 2045, 20525, 2055, 20775, 208, 2095, 20975, 2115, 21175, 21325, 2135, 21425, 21475, 216, 21625, 219, 21925, 2205, 221, 22125, 22175, 22375, 22425, 22475, 22525, 22725, 2275, 22925, 2295, 231, 2315, 23175, 23225, 2335, 23375 (`Cx.xi_nonpos_of_boxes`,
  `Cx.xi_nonneg_of_boxes` on the `ζ` boxes and phase brackets of `CxZetaHalfNN`, `CxPhaseHalfNN`), and a sign change
  on each of the intervals (`Cx.zero_between`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZetaHalf201
import TDLean.Constructive.CxPhaseHalf201
import TDLean.Constructive.CxZetaHalf2015
import TDLean.Constructive.CxPhaseHalf2015
import TDLean.Constructive.CxZetaHalf20225
import TDLean.Constructive.CxPhaseHalf20225
import TDLean.Constructive.CxZetaHalf20275
import TDLean.Constructive.CxPhaseHalf20275
import TDLean.Constructive.CxZetaHalf204
import TDLean.Constructive.CxPhaseHalf204
import TDLean.Constructive.CxZetaHalf2045
import TDLean.Constructive.CxPhaseHalf2045
import TDLean.Constructive.CxZetaHalf20525
import TDLean.Constructive.CxPhaseHalf20525
import TDLean.Constructive.CxZetaHalf2055
import TDLean.Constructive.CxPhaseHalf2055
import TDLean.Constructive.CxZetaHalf20775
import TDLean.Constructive.CxPhaseHalf20775
import TDLean.Constructive.CxZetaHalf208
import TDLean.Constructive.CxPhaseHalf208
import TDLean.Constructive.CxZetaHalf2095
import TDLean.Constructive.CxPhaseHalf2095
import TDLean.Constructive.CxZetaHalf20975
import TDLean.Constructive.CxPhaseHalf20975
import TDLean.Constructive.CxZetaHalf2115
import TDLean.Constructive.CxPhaseHalf2115
import TDLean.Constructive.CxZetaHalf21175
import TDLean.Constructive.CxPhaseHalf21175
import TDLean.Constructive.CxZetaHalf21325
import TDLean.Constructive.CxPhaseHalf21325
import TDLean.Constructive.CxZetaHalf2135
import TDLean.Constructive.CxPhaseHalf2135
import TDLean.Constructive.CxZetaHalf21425
import TDLean.Constructive.CxPhaseHalf21425
import TDLean.Constructive.CxZetaHalf21475
import TDLean.Constructive.CxPhaseHalf21475
import TDLean.Constructive.CxZetaHalf216
import TDLean.Constructive.CxPhaseHalf216
import TDLean.Constructive.CxZetaHalf21625
import TDLean.Constructive.CxPhaseHalf21625
import TDLean.Constructive.CxZetaHalf219
import TDLean.Constructive.CxPhaseHalf219
import TDLean.Constructive.CxZetaHalf21925
import TDLean.Constructive.CxPhaseHalf21925
import TDLean.Constructive.CxZetaHalf2205
import TDLean.Constructive.CxPhaseHalf2205
import TDLean.Constructive.CxZetaHalf221
import TDLean.Constructive.CxPhaseHalf221
import TDLean.Constructive.CxZetaHalf22125
import TDLean.Constructive.CxPhaseHalf22125
import TDLean.Constructive.CxZetaHalf22175
import TDLean.Constructive.CxPhaseHalf22175
import TDLean.Constructive.CxZetaHalf22375
import TDLean.Constructive.CxPhaseHalf22375
import TDLean.Constructive.CxZetaHalf22425
import TDLean.Constructive.CxPhaseHalf22425
import TDLean.Constructive.CxZetaHalf22475
import TDLean.Constructive.CxPhaseHalf22475
import TDLean.Constructive.CxZetaHalf22525
import TDLean.Constructive.CxPhaseHalf22525
import TDLean.Constructive.CxZetaHalf22725
import TDLean.Constructive.CxPhaseHalf22725
import TDLean.Constructive.CxZetaHalf2275
import TDLean.Constructive.CxPhaseHalf2275
import TDLean.Constructive.CxZetaHalf22925
import TDLean.Constructive.CxPhaseHalf22925
import TDLean.Constructive.CxZetaHalf2295
import TDLean.Constructive.CxPhaseHalf2295
import TDLean.Constructive.CxZetaHalf231
import TDLean.Constructive.CxPhaseHalf231
import TDLean.Constructive.CxZetaHalf2315
import TDLean.Constructive.CxPhaseHalf2315
import TDLean.Constructive.CxZetaHalf23175
import TDLean.Constructive.CxPhaseHalf23175
import TDLean.Constructive.CxZetaHalf23225
import TDLean.Constructive.CxPhaseHalf23225
import TDLean.Constructive.CxZetaHalf2335
import TDLean.Constructive.CxPhaseHalf2335
import TDLean.Constructive.CxZetaHalf23375
import TDLean.Constructive.CxPhaseHalf23375

namespace TDLean.Constructive

open Q

namespace Cx

abbrev zb201 : ZBox := ((⟨-93207, 125000, by decide⟩, ⟨-736389, 1000000, by decide⟩), (⟨-193021, 250000, by decide⟩, ⟨-11919, 15625, by decide⟩))

theorem zline201_box : InZB (zLine (R.ofQ t201)) zb201 :=
  ⟨zeta_half201.1, zeta_half201.2.1, zeta_half201.2.2.1, zeta_half201.2.2.2⟩

/-- `Ξ(201) ≤ 0`: `phX(201) ≈ +1.067`. -/
theorem xi201_nonpos : R.Le (RXi (R.ofQ t201)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 39) phase_half201 zline201_box (by decide +kernel) (by decide +kernel)

abbrev zb2015 : ZBox := ((⟨629247, 1000000, by decide⟩, ⟨638441, 1000000, by decide⟩), (⟨-45061, 1000000, by decide⟩, ⟨-35867, 1000000, by decide⟩))

theorem zline2015_box : InZB (zLine (R.ofQ t2015)) zb2015 :=
  ⟨zeta_half2015.1, zeta_half2015.2.1, zeta_half2015.2.2.1, zeta_half2015.2.2.2⟩

/-- `Ξ(2015) ≥ 0`: `phX(2015) ≈ -0.635`. -/
theorem xi2015_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t2015)) :=
  xi_nonneg_of_boxes (m := 0) (k := 39) phase_half2015 zline2015_box (by decide +kernel) (by decide +kernel)

abbrev zb20225 : ZBox := ((⟨99613, 1000000, by decide⟩, ⟨108783, 1000000, by decide⟩), (⟨-503481, 1000000, by decide⟩, ⟨-494311, 1000000, by decide⟩))

theorem zline20225_box : InZB (zLine (R.ofQ t20225)) zb20225 :=
  ⟨zeta_half20225.1, zeta_half20225.2.1, zeta_half20225.2.2.1, zeta_half20225.2.2.2⟩

/-- `Ξ(20225) ≥ 0`: `phX(20225) ≈ -0.510`. -/
theorem xi20225_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t20225)) :=
  xi_nonneg_of_boxes (m := 0) (k := 39) phase_half20225 zline20225_box (by decide +kernel) (by decide +kernel)

abbrev zb20275 : ZBox := ((⟨67869, 200000, by decide⟩, ⟨348609, 1000000, by decide⟩), (⟨436451, 1000000, by decide⟩, ⟨89143, 200000, by decide⟩))

theorem zline20275_box : InZB (zLine (R.ofQ t20275)) zb20275 :=
  ⟨zeta_half20275.1, zeta_half20275.2.1, zeta_half20275.2.2.1, zeta_half20275.2.2.2⟩

/-- `Ξ(20275) ≤ 0`: `phX(20275) ≈ +0.559`. -/
theorem xi20275_nonpos : R.Le (RXi (R.ofQ t20275)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 39) phase_half20275 zline20275_box (by decide +kernel) (by decide +kernel)

abbrev zb204 : ZBox := ((⟨57521, 500000, by decide⟩, ⟨15547, 125000, by decide⟩), (⟨-383543, 1000000, by decide⟩, ⟨-374209, 1000000, by decide⟩))

theorem zline204_box : InZB (zLine (R.ofQ t204)) zb204 :=
  ⟨zeta_half204.1, zeta_half204.2.1, zeta_half204.2.2.1, zeta_half204.2.2.2⟩

/-- `Ξ(204) ≤ 0`: `phX(204) ≈ +0.397`. -/
theorem xi204_nonpos : R.Le (RXi (R.ofQ t204)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 40) phase_half204 zline204_box (by decide +kernel) (by decide +kernel)

abbrev zb2045 : ZBox := ((⟨148693, 500000, by decide⟩, ⟨306647, 1000000, by decide⟩), (⟨118121, 250000, by decide⟩, ⟨96349, 200000, by decide⟩))

theorem zline2045_box : InZB (zLine (R.ofQ t2045)) zb2045 :=
  ⟨zeta_half2045.1, zeta_half2045.2.1, zeta_half2045.2.2.1, zeta_half2045.2.2.2⟩

/-- `Ξ(2045) ≥ 0`: `phX(2045) ≈ -0.565`. -/
theorem xi2045_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t2045)) :=
  xi_nonneg_of_boxes (m := 0) (k := 40) phase_half2045 zline2045_box (by decide +kernel) (by decide +kernel)

abbrev zb20525 : ZBox := ((⟨42459, 125000, by decide⟩, ⟨348909, 1000000, by decide⟩), (⟨-111219, 1000000, by decide⟩, ⟨-101981, 1000000, by decide⟩))

theorem zline20525_box : InZB (zLine (R.ofQ t20525)) zb20525 :=
  ⟨zeta_half20525.1, zeta_half20525.2.1, zeta_half20525.2.2.1, zeta_half20525.2.2.2⟩

/-- `Ξ(20525) ≥ 0`: `phX(20525) ≈ -0.360`. -/
theorem xi20525_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t20525)) :=
  xi_nonneg_of_boxes (m := 0) (k := 40) phase_half20525 zline20525_box (by decide +kernel) (by decide +kernel)

abbrev zb2055 : ZBox := ((⟨-238589, 1000000, by decide⟩, ⟨-45861, 200000, by decide⟩), (⟨103651, 500000, by decide⟩, ⟨43317, 200000, by decide⟩))

theorem zline2055_box : InZB (zLine (R.ofQ t2055)) zb2055 :=
  ⟨zeta_half2055.1, zeta_half2055.2.1, zeta_half2055.2.2.1, zeta_half2055.2.2.2⟩

/-- `Ξ(2055) ≤ 0`: `phX(2055) ≈ +0.316`. -/
theorem xi2055_nonpos : R.Le (RXi (R.ofQ t2055)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 40) phase_half2055 zline2055_box (by decide +kernel) (by decide +kernel)

abbrev zb20775 : ZBox := ((⟨28979, 1000000, by decide⟩, ⟨19177, 500000, by decide⟩), (⟨-145197, 200000, by decide⟩, ⟨-71661, 100000, by decide⟩))

theorem zline20775_box : InZB (zLine (R.ofQ t20775)) zb20775 :=
  ⟨zeta_half20775.1, zeta_half20775.2.1, zeta_half20775.2.2.1, zeta_half20775.2.2.2⟩

/-- `Ξ(20775) ≤ 0`: `phX(20775) ≈ +0.722`. -/
theorem xi20775_nonpos : R.Le (RXi (R.ofQ t20775)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 41) phase_half20775 zline20775_box (by decide +kernel) (by decide +kernel)

abbrev zb208 : ZBox := ((⟨38177, 250000, by decide⟩, ⟨16213, 100000, by decide⟩), (⟨188711, 500000, by decide⟩, ⟨386843, 1000000, by decide⟩))

theorem zline208_box : InZB (zLine (R.ofQ t208)) zb208 :=
  ⟨zeta_half208.1, zeta_half208.2.1, zeta_half208.2.2.1, zeta_half208.2.2.2⟩

/-- `Ξ(208) ≥ 0`: `phX(208) ≈ -0.413`. -/
theorem xi208_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t208)) :=
  xi_nonneg_of_boxes (m := 0) (k := 41) phase_half208 zline208_box (by decide +kernel) (by decide +kernel)

abbrev zb2095 : ZBox := ((⟨8431, 250000, by decide⟩, ⟨43097, 1000000, by decide⟩), (⟨-157157, 500000, by decide⟩, ⟨-152471, 500000, by decide⟩))

theorem zline2095_box : InZB (zLine (R.ofQ t2095)) zb2095 :=
  ⟨zeta_half2095.1, zeta_half2095.2.1, zeta_half2095.2.2.1, zeta_half2095.2.2.2⟩

/-- `Ξ(2095) ≥ 0`: `phX(2095) ≈ -0.312`. -/
theorem xi2095_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t2095)) :=
  xi_nonneg_of_boxes (m := 0) (k := 41) phase_half2095 zline2095_box (by decide +kernel) (by decide +kernel)

abbrev zb20975 : ZBox := ((⟨216951, 1000000, by decide⟩, ⟨22637, 100000, by decide⟩), (⟨135091, 200000, by decide⟩, ⟨342437, 500000, by decide⟩))

theorem zline20975_box : InZB (zLine (R.ofQ t20975)) zb20975 :=
  ⟨zeta_half20975.1, zeta_half20975.2.1, zeta_half20975.2.2.1, zeta_half20975.2.2.2⟩

/-- `Ξ(20975) ≤ 0`: `phX(20975) ≈ +0.715`. -/
theorem xi20975_nonpos : R.Le (RXi (R.ofQ t20975)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 41) phase_half20975 zline20975_box (by decide +kernel) (by decide +kernel)

abbrev zb2115 : ZBox := ((⟨-165617, 1000000, by decide⟩, ⟨-781, 5000, by decide⟩), (⟨-643913, 1000000, by decide⟩, ⟨-634497, 1000000, by decide⟩))

theorem zline2115_box : InZB (zLine (R.ofQ t2115)) zb2115 :=
  ⟨zeta_half2115.1, zeta_half2115.2.1, zeta_half2115.2.2.1, zeta_half2115.2.2.2⟩

/-- `Ξ(2115) ≤ 0`: `phX(2115) ≈ +0.659`. -/
theorem xi2115_nonpos : R.Le (RXi (R.ofQ t2115)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 42) phase_half2115 zline2115_box (by decide +kernel) (by decide +kernel)

abbrev zb21175 : ZBox := ((⟨58387, 500000, by decide⟩, ⟨31559, 250000, by decide⟩), (⟨14363, 100000, by decide⟩, ⟨153093, 1000000, by decide⟩))

theorem zline21175_box : InZB (zLine (R.ofQ t21175)) zb21175 :=
  ⟨zeta_half21175.1, zeta_half21175.2.1, zeta_half21175.2.2.1, zeta_half21175.2.2.2⟩

/-- `Ξ(21175) ≥ 0`: `phX(21175) ≈ -0.192`. -/
theorem xi21175_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t21175)) :=
  xi_nonneg_of_boxes (m := 0) (k := 42) phase_half21175 zline21175_box (by decide +kernel) (by decide +kernel)

abbrev zb21325 : ZBox := ((⟨-43383, 1000000, by decide⟩, ⟨-33969, 1000000, by decide⟩), (⟨-210897, 1000000, by decide⟩, ⟨-201483, 1000000, by decide⟩))

theorem zline21325_box : InZB (zLine (R.ofQ t21325)) zb21325 :=
  ⟨zeta_half21325.1, zeta_half21325.2.1, zeta_half21325.2.2.1, zeta_half21325.2.2.2⟩

/-- `Ξ(21325) ≥ 0`: `phX(21325) ≈ -0.210`. -/
theorem xi21325_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t21325)) :=
  xi_nonneg_of_boxes (m := 0) (k := 42) phase_half21325 zline21325_box (by decide +kernel) (by decide +kernel)

abbrev zb2135 : ZBox := ((⟨33677, 200000, by decide⟩, ⟨35569, 200000, by decide⟩), (⟨9387, 40000, by decide⟩, ⟨48827, 200000, by decide⟩))

theorem zline2135_box : InZB (zLine (R.ofQ t2135)) zb2135 :=
  ⟨zeta_half2135.1, zeta_half2135.2.1, zeta_half2135.2.2.1, zeta_half2135.2.2.2⟩

/-- `Ξ(2135) ≤ 0`: `phX(2135) ≈ +0.295`. -/
theorem xi2135_nonpos : R.Le (RXi (R.ofQ t2135)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 42) phase_half2135 zline2135_box (by decide +kernel) (by decide +kernel)

abbrev zb21425 : ZBox := ((⟨493167, 1000000, by decide⟩, ⟨502603, 1000000, by decide⟩), (⟨-101247, 500000, by decide⟩, ⟨-96529, 500000, by decide⟩))

theorem zline21425_box : InZB (zLine (R.ofQ t21425)) zb21425 :=
  ⟨zeta_half21425.1, zeta_half21425.2.1, zeta_half21425.2.2.1, zeta_half21425.2.2.2⟩

/-- `Ξ(21425) ≤ 0`: `phX(21425) ≈ +0.536`. -/
theorem xi21425_nonpos : R.Le (RXi (R.ofQ t21425)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 43) phase_half21425 zline21425_box (by decide +kernel) (by decide +kernel)

abbrev zb21475 : ZBox := ((⟨-18761, 125000, by decide⟩, ⟨-1757, 12500, by decide⟩), (⟨448793, 1000000, by decide⟩, ⟨458321, 1000000, by decide⟩))

theorem zline21475_box : InZB (zLine (R.ofQ t21475)) zb21475 :=
  ⟨zeta_half21475.1, zeta_half21475.2.1, zeta_half21475.2.2.1, zeta_half21475.2.2.2⟩

/-- `Ξ(21475) ≥ 0`: `phX(21475) ≈ -0.476`. -/
theorem xi21475_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t21475)) :=
  xi_nonneg_of_boxes (m := 0) (k := 43) phase_half21475 zline21475_box (by decide +kernel) (by decide +kernel)

abbrev zb216 : ZBox := ((⟨632953, 1000000, by decide⟩, ⟨642549, 1000000, by decide⟩), (⟨-44391, 200000, by decide⟩, ⟨-212359, 1000000, by decide⟩))

theorem zline216_box : InZB (zLine (R.ofQ t216)) zb216 :=
  ⟨zeta_half216.1, zeta_half216.2.1, zeta_half216.2.2.1, zeta_half216.2.2.2⟩

/-- `Ξ(216) ≥ 0`: `phX(216) ≈ -0.674`. -/
theorem xi216_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t216)) :=
  xi_nonneg_of_boxes (m := 0) (k := 43) phase_half216 zline216_box (by decide +kernel) (by decide +kernel)

abbrev zb21625 : ZBox := ((⟨-135063, 500000, by decide⟩, ⟨-130323, 500000, by decide⟩), (⟨126407, 500000, by decide⟩, ⟨131147, 500000, by decide⟩))

theorem zline21625_box : InZB (zLine (R.ofQ t21625)) zb21625 :=
  ⟨zeta_half21625.1, zeta_half21625.2.1, zeta_half21625.2.2.1, zeta_half21625.2.2.2⟩

/-- `Ξ(21625) ≤ 0`: `phX(21625) ≈ +0.370`. -/
theorem xi21625_nonpos : R.Le (RXi (R.ofQ t21625)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 43) phase_half21625 zline21625_box (by decide +kernel) (by decide +kernel)

abbrev zb219 : ZBox := ((⟨-59413, 250000, by decide⟩, ⟨-227993, 1000000, by decide⟩), (⟨-88819, 500000, by decide⟩, ⟨-83989, 500000, by decide⟩))

theorem zline219_box : InZB (zLine (R.ofQ t219)) zb219 :=
  ⟨zeta_half219.1, zeta_half219.2.1, zeta_half219.2.2.1, zeta_half219.2.2.2⟩

/-- `Ξ(219) ≤ 0`: `phX(219) ≈ +0.290`. -/
theorem xi219_nonpos : R.Le (RXi (R.ofQ t219)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 44) phase_half219 zline219_box (by decide +kernel) (by decide +kernel)

abbrev zb21925 : ZBox := ((⟨646463, 1000000, by decide⟩, ⟨82001, 125000, by decide⟩), (⟨61779, 500000, by decide⟩, ⟨133103, 1000000, by decide⟩))

theorem zline21925_box : InZB (zLine (R.ofQ t21925)) zb21925 :=
  ⟨zeta_half21925.1, zeta_half21925.2.1, zeta_half21925.2.2.1, zeta_half21925.2.2.2⟩

/-- `Ξ(21925) ≥ 0`: `phX(21925) ≈ -0.664`. -/
theorem xi21925_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t21925)) :=
  xi_nonneg_of_boxes (m := 0) (k := 44) phase_half21925 zline21925_box (by decide +kernel) (by decide +kernel)

abbrev zb2205 : ZBox := ((⟨-169199, 1000000, by decide⟩, ⟨-159587, 1000000, by decide⟩), (⟨-339443, 1000000, by decide⟩, ⟨-329831, 1000000, by decide⟩))

theorem zline2205_box : InZB (zLine (R.ofQ t2205)) zb2205 :=
  ⟨zeta_half2205.1, zeta_half2205.2.1, zeta_half2205.2.2.1, zeta_half2205.2.2.2⟩

/-- `Ξ(2205) ≥ 0`: `phX(2205) ≈ -0.373`. -/
theorem xi2205_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t2205)) :=
  xi_nonneg_of_boxes (m := 0) (k := 44) phase_half2205 zline2205_box (by decide +kernel) (by decide +kernel)

abbrev zb221 : ZBox := ((⟨131171, 500000, by decide⟩, ⟨54409, 200000, by decide⟩), (⟨11227, 200000, by decide⟩, ⟨32919, 500000, by decide⟩))

theorem zline221_box : InZB (zLine (R.ofQ t221)) zb221 :=
  ⟨zeta_half221.1, zeta_half221.2.1, zeta_half221.2.2.1, zeta_half221.2.2.2⟩

/-- `Ξ(221) ≤ 0`: `phX(221) ≈ +0.274`. -/
theorem xi221_nonpos : R.Le (RXi (R.ofQ t221)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 44) phase_half221 zline221_box (by decide +kernel) (by decide +kernel)

abbrev zb22125 : ZBox := ((⟨105317, 500000, by decide⟩, ⟨110111, 500000, by decide⟩), (⟨-2657, 50000, by decide⟩, ⟨-1361, 31250, by decide⟩))

theorem zline22125_box : InZB (zLine (R.ofQ t22125)) zb22125 :=
  ⟨zeta_half22125.1, zeta_half22125.2.1, zeta_half22125.2.2.1, zeta_half22125.2.2.2⟩

/-- `Ξ(22125) ≤ 0`: `phX(22125) ≈ +0.221`. -/
theorem xi22125_nonpos : R.Le (RXi (R.ofQ t22125)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 45) phase_half22125 zline22125_box (by decide +kernel) (by decide +kernel)

abbrev zb22175 : ZBox := ((⟨-39279, 125000, by decide⟩, ⟨-152277, 500000, by decide⟩), (⟨620523, 1000000, by decide⟩, ⟨315101, 500000, by decide⟩))

theorem zline22175_box : InZB (zLine (R.ofQ t22175)) zb22175 :=
  ⟨zeta_half22175.1, zeta_half22175.2.1, zeta_half22175.2.2.1, zeta_half22175.2.2.2⟩

/-- `Ξ(22175) ≥ 0`: `phX(22175) ≈ -0.698`. -/
theorem xi22175_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t22175)) :=
  xi_nonneg_of_boxes (m := 0) (k := 45) phase_half22175 zline22175_box (by decide +kernel) (by decide +kernel)

abbrev zb22375 : ZBox := ((⟨20363, 1000000, by decide⟩, ⟨30083, 1000000, by decide⟩), (⟨-192991, 250000, by decide⟩, ⟨-762243, 1000000, by decide⟩))

theorem zline22375_box : InZB (zLine (R.ofQ t22375)) zb22375 :=
  ⟨zeta_half22375.1, zeta_half22375.2.1, zeta_half22375.2.2.1, zeta_half22375.2.2.2⟩

/-- `Ξ(22375) ≥ 0`: `phX(22375) ≈ -0.768`. -/
theorem xi22375_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t22375)) :=
  xi_nonneg_of_boxes (m := 0) (k := 45) phase_half22375 zline22375_box (by decide +kernel) (by decide +kernel)

abbrev zb22425 : ZBox := ((⟨388711, 1000000, by decide⟩, ⟨99591, 250000, by decide⟩), (⟨333587, 1000000, by decide⟩, ⟨343239, 1000000, by decide⟩))

theorem zline22425_box : InZB (zLine (R.ofQ t22425)) zb22425 :=
  ⟨zeta_half22425.1, zeta_half22425.2.1, zeta_half22425.2.2.1, zeta_half22425.2.2.2⟩

/-- `Ξ(22425) ≤ 0`: `phX(22425) ≈ +0.519`. -/
theorem xi22425_nonpos : R.Le (RXi (R.ofQ t22425)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 45) phase_half22425 zline22425_box (by decide +kernel) (by decide +kernel)

abbrev zb22475 : ZBox := ((⟨102653, 200000, by decide⟩, ⟨523007, 1000000, by decide⟩), (⟨-25297, 250000, by decide⟩, ⟨-45723, 500000, by decide⟩))

theorem zline22475_box : InZB (zLine (R.ofQ t22475)) zb22475 :=
  ⟨zeta_half22475.1, zeta_half22475.2.1, zeta_half22475.2.2.1, zeta_half22475.2.2.2⟩

/-- `Ξ(22475) ≤ 0`: `phX(22475) ≈ +0.527`. -/
theorem xi22475_nonpos : R.Le (RXi (R.ofQ t22475)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 46) phase_half22475 zline22475_box (by decide +kernel) (by decide +kernel)

abbrev zb22525 : ZBox := ((⟨-87389, 200000, by decide⟩, ⟨-53409, 125000, by decide⟩), (⟨200131, 250000, by decide⟩, ⟨405099, 500000, by decide⟩))

theorem zline22525_box : InZB (zLine (R.ofQ t22525)) zb22525 :=
  ⟨zeta_half22525.1, zeta_half22525.2.1, zeta_half22525.2.2.1, zeta_half22525.2.2.2⟩

/-- `Ξ(22525) ≥ 0`: `phX(22525) ≈ -0.914`. -/
theorem xi22525_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t22525)) :=
  xi_nonneg_of_boxes (m := 0) (k := 46) phase_half22525 zline22525_box (by decide +kernel) (by decide +kernel)

abbrev zb22725 : ZBox := ((⟨20029, 500000, by decide⟩, ⟨24887, 500000, by decide⟩), (⟨-89713, 100000, by decide⟩, ⟨-443707, 500000, by decide⟩))

theorem zline22725_box : InZB (zLine (R.ofQ t22725)) zb22725 :=
  ⟨zeta_half22725.1, zeta_half22725.2.1, zeta_half22725.2.2.1, zeta_half22725.2.2.2⟩

/-- `Ξ(22725) ≥ 0`: `phX(22725) ≈ -0.893`. -/
theorem xi22725_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t22725)) :=
  xi_nonneg_of_boxes (m := 0) (k := 46) phase_half22725 zline22725_box (by decide +kernel) (by decide +kernel)

abbrev zb2275 : ZBox := ((⟨74829, 500000, by decide⟩, ⟨79709, 500000, by decide⟩), (⟨72473, 200000, by decide⟩, ⟨186063, 500000, by decide⟩))

theorem zline2275_box : InZB (zLine (R.ofQ t2275)) zb2275 :=
  ⟨zeta_half2275.1, zeta_half2275.2.1, zeta_half2275.2.2.1, zeta_half2275.2.2.2⟩

/-- `Ξ(2275) ≤ 0`: `phX(2275) ≈ +0.398`. -/
theorem xi2275_nonpos : R.Le (RXi (R.ofQ t2275)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 46) phase_half2275 zline2275_box (by decide +kernel) (by decide +kernel)

abbrev zb22925 : ZBox := ((⟨-66857, 500000, by decide⟩, ⟨-24791, 200000, by decide⟩), (⟨-30903, 100000, by decide⟩, ⟨-299271, 1000000, by decide⟩))

theorem zline22925_box : InZB (zLine (R.ofQ t22925)) zb22925 :=
  ⟨zeta_half22925.1, zeta_half22925.2.1, zeta_half22925.2.2.1, zeta_half22925.2.2.2⟩

/-- `Ξ(22925) ≤ 0`: `phX(22925) ≈ +0.330`. -/
theorem xi22925_nonpos : R.Le (RXi (R.ofQ t22925)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 47) phase_half22925 zline22925_box (by decide +kernel) (by decide +kernel)

abbrev zb2295 : ZBox := ((⟨426309, 1000000, by decide⟩, ⟨27257, 62500, by decide⟩), (⟨93409, 250000, by decide⟩, ⟨383439, 1000000, by decide⟩))

theorem zline2295_box : InZB (zLine (R.ofQ t2295)) zb2295 :=
  ⟨zeta_half2295.1, zeta_half2295.2.1, zeta_half2295.2.2.1, zeta_half2295.2.2.2⟩

/-- `Ξ(2295) ≥ 0`: `phX(2295) ≈ -0.574`. -/
theorem xi2295_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t2295)) :=
  xi_nonneg_of_boxes (m := 0) (k := 47) phase_half2295 zline2295_box (by decide +kernel) (by decide +kernel)

abbrev zb231 : ZBox := ((⟨-92683, 500000, by decide⟩, ⟨-87727, 500000, by decide⟩), (⟨-10509, 25000, by decide⟩, ⟨-410447, 1000000, by decide⟩))

theorem zline231_box : InZB (zLine (R.ofQ t231)) zb231 :=
  ⟨zeta_half231.1, zeta_half231.2.1, zeta_half231.2.2.1, zeta_half231.2.2.2⟩

/-- `Ξ(231) ≥ 0`: `phX(231) ≈ -0.453`. -/
theorem xi231_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t231)) :=
  xi_nonneg_of_boxes (m := 0) (k := 47) phase_half231 zline231_box (by decide +kernel) (by decide +kernel)

abbrev zb2315 : ZBox := ((⟨241359, 1000000, by decide⟩, ⟨251203, 1000000, by decide⟩), (⟨6051, 100000, by decide⟩, ⟨35177, 500000, by decide⟩))

theorem zline2315_box : InZB (zLine (R.ofQ t2315)) zb2315 :=
  ⟨zeta_half2315.1, zeta_half2315.2.1, zeta_half2315.2.2.1, zeta_half2315.2.2.2⟩

/-- `Ξ(2315) ≤ 0`: `phX(2315) ≈ +0.255`. -/
theorem xi2315_nonpos : R.Le (RXi (R.ofQ t2315)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 47) phase_half2315 zline2315_box (by decide +kernel) (by decide +kernel)

abbrev zb23175 : ZBox := ((⟨5947, 25000, by decide⟩, ⟨24777, 100000, by decide⟩), (⟨-1299, 25000, by decide⟩, ⟨-42071, 1000000, by decide⟩))

theorem zline23175_box : InZB (zLine (R.ofQ t23175)) zb23175 :=
  ⟨zeta_half23175.1, zeta_half23175.2.1, zeta_half23175.2.2.1, zeta_half23175.2.2.2⟩

/-- `Ξ(23175) ≤ 0`: `phX(23175) ≈ +0.247`. -/
theorem xi23175_nonpos : R.Le (RXi (R.ofQ t23175)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 48) phase_half23175 zline23175_box (by decide +kernel) (by decide +kernel)

abbrev zb23225 : ZBox := ((⟨-110613, 500000, by decide⟩, ⟨-52851, 250000, by decide⟩), (⟨206657, 500000, by decide⟩, ⟨13223, 31250, by decide⟩))

theorem zline23225_box : InZB (zLine (R.ofQ t23225)) zb23225 :=
  ⟨zeta_half23225.1, zeta_half23225.2.1, zeta_half23225.2.2.1, zeta_half23225.2.2.2⟩

/-- `Ξ(23225) ≥ 0`: `phX(23225) ≈ -0.471`. -/
theorem xi23225_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t23225)) :=
  xi_nonneg_of_boxes (m := 0) (k := 48) phase_half23225 zline23225_box (by decide +kernel) (by decide +kernel)

abbrev zb2335 : ZBox := ((⟨71463, 100000, by decide⟩, ⟨181129, 250000, by decide⟩), (⟨-79069, 500000, by decide⟩, ⟨-148251, 1000000, by decide⟩))

theorem zline2335_box : InZB (zLine (R.ofQ t2335)) zb2335 :=
  ⟨zeta_half2335.1, zeta_half2335.2.1, zeta_half2335.2.2.1, zeta_half2335.2.2.2⟩

/-- `Ξ(2335) ≥ 0`: `phX(2335) ≈ -0.736`. -/
theorem xi2335_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t2335)) :=
  xi_nonneg_of_boxes (m := 0) (k := 48) phase_half2335 zline2335_box (by decide +kernel) (by decide +kernel)

abbrev zb23375 : ZBox := ((⟨-8147, 40000, by decide⟩, ⟨-12109, 62500, by decide⟩), (⟨749, 5000, by decide⟩, ⟨159731, 1000000, by decide⟩))

theorem zline23375_box : InZB (zLine (R.ofQ t23375)) zb23375 :=
  ⟨zeta_half23375.1, zeta_half23375.2.1, zeta_half23375.2.2.1, zeta_half23375.2.2.2⟩

/-- `Ξ(23375) ≤ 0`: `phX(23375) ≈ +0.252`. -/
theorem xi23375_nonpos : R.Le (RXi (R.ofQ t23375)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 48) phase_half23375 zline23375_box (by decide +kernel) (by decide +kernel)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [201, 403/2]`.** -/
theorem zeta_zero_201_2015 : ∃ γ : R, R.Le (R.ofQ t201) γ ∧ R.Le γ (R.ofQ t2015) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi201_nonpos, xi2015_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [809/4, 811/4]`.** -/
theorem zeta_zero_20225_20275 : ∃ γ : R, R.Le (R.ofQ t20225) γ ∧ R.Le γ (R.ofQ t20275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi20225_nonneg, xi20275_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [204, 409/2]`.** -/
theorem zeta_zero_204_2045 : ∃ γ : R, R.Le (R.ofQ t204) γ ∧ R.Le γ (R.ofQ t2045) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi204_nonpos, xi2045_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [821/4, 411/2]`.** -/
theorem zeta_zero_20525_2055 : ∃ γ : R, R.Le (R.ofQ t20525) γ ∧ R.Le γ (R.ofQ t2055) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi20525_nonneg, xi2055_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [831/4, 208]`.** -/
theorem zeta_zero_20775_208 : ∃ γ : R, R.Le (R.ofQ t20775) γ ∧ R.Le γ (R.ofQ t208) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi20775_nonpos, xi208_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [419/2, 839/4]`.** -/
theorem zeta_zero_2095_20975 : ∃ γ : R, R.Le (R.ofQ t2095) γ ∧ R.Le γ (R.ofQ t20975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi2095_nonneg, xi20975_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [423/2, 847/4]`.** -/
theorem zeta_zero_2115_21175 : ∃ γ : R, R.Le (R.ofQ t2115) γ ∧ R.Le γ (R.ofQ t21175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi2115_nonpos, xi21175_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [853/4, 427/2]`.** -/
theorem zeta_zero_21325_2135 : ∃ γ : R, R.Le (R.ofQ t21325) γ ∧ R.Le γ (R.ofQ t2135) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi21325_nonneg, xi2135_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [857/4, 859/4]`.** -/
theorem zeta_zero_21425_21475 : ∃ γ : R, R.Le (R.ofQ t21425) γ ∧ R.Le γ (R.ofQ t21475) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi21425_nonpos, xi21475_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [216, 865/4]`.** -/
theorem zeta_zero_216_21625 : ∃ γ : R, R.Le (R.ofQ t216) γ ∧ R.Le γ (R.ofQ t21625) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi216_nonneg, xi21625_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [219, 877/4]`.** -/
theorem zeta_zero_219_21925 : ∃ γ : R, R.Le (R.ofQ t219) γ ∧ R.Le γ (R.ofQ t21925) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi219_nonpos, xi21925_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [441/2, 221]`.** -/
theorem zeta_zero_2205_221 : ∃ γ : R, R.Le (R.ofQ t2205) γ ∧ R.Le γ (R.ofQ t221) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi2205_nonneg, xi221_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [885/4, 887/4]`.** -/
theorem zeta_zero_22125_22175 : ∃ γ : R, R.Le (R.ofQ t22125) γ ∧ R.Le γ (R.ofQ t22175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi22125_nonpos, xi22175_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [895/4, 897/4]`.** -/
theorem zeta_zero_22375_22425 : ∃ γ : R, R.Le (R.ofQ t22375) γ ∧ R.Le γ (R.ofQ t22425) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi22375_nonneg, xi22425_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [899/4, 901/4]`.** -/
theorem zeta_zero_22475_22525 : ∃ γ : R, R.Le (R.ofQ t22475) γ ∧ R.Le γ (R.ofQ t22525) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi22475_nonpos, xi22525_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [909/4, 455/2]`.** -/
theorem zeta_zero_22725_2275 : ∃ γ : R, R.Le (R.ofQ t22725) γ ∧ R.Le γ (R.ofQ t2275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi22725_nonneg, xi2275_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [917/4, 459/2]`.** -/
theorem zeta_zero_22925_2295 : ∃ γ : R, R.Le (R.ofQ t22925) γ ∧ R.Le γ (R.ofQ t2295) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi22925_nonpos, xi2295_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [231, 463/2]`.** -/
theorem zeta_zero_231_2315 : ∃ γ : R, R.Le (R.ofQ t231) γ ∧ R.Le γ (R.ofQ t2315) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi231_nonneg, xi2315_nonpos⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [927/4, 929/4]`.** -/
theorem zeta_zero_23175_23225 : ∃ γ : R, R.Le (R.ofQ t23175) γ ∧ R.Le γ (R.ofQ t23225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inl ⟨xi23175_nonpos, xi23225_nonneg⟩)

/-- **A zero of `ζ(½ + iγ)` with `γ ∈ [467/2, 935/4]`.** -/
theorem zeta_zero_2335_23375 : ∃ γ : R, R.Le (R.ofQ t2335) γ ∧ R.Le γ (R.ofQ t23375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 235) (by decide) (by decide) (Or.inr ⟨xi2335_nonneg, xi23375_nonpos⟩)

/-- **Zeros on the critical line**, one in each of the disjoint intervals. -/
theorem zeros_new_235 :
    (∃ γ : R, R.Le (R.ofQ t201) γ ∧ R.Le γ (R.ofQ t2015) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t20225) γ ∧ R.Le γ (R.ofQ t20275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t204) γ ∧ R.Le γ (R.ofQ t2045) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t20525) γ ∧ R.Le γ (R.ofQ t2055) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t20775) γ ∧ R.Le γ (R.ofQ t208) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t2095) γ ∧ R.Le γ (R.ofQ t20975) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t2115) γ ∧ R.Le γ (R.ofQ t21175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t21325) γ ∧ R.Le γ (R.ofQ t2135) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t21425) γ ∧ R.Le γ (R.ofQ t21475) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t216) γ ∧ R.Le γ (R.ofQ t21625) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t219) γ ∧ R.Le γ (R.ofQ t21925) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t2205) γ ∧ R.Le γ (R.ofQ t221) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t22125) γ ∧ R.Le γ (R.ofQ t22175) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t22375) γ ∧ R.Le γ (R.ofQ t22425) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t22475) γ ∧ R.Le γ (R.ofQ t22525) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t22725) γ ∧ R.Le γ (R.ofQ t2275) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t22925) γ ∧ R.Le γ (R.ofQ t2295) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t231) γ ∧ R.Le γ (R.ofQ t2315) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t23175) γ ∧ R.Le γ (R.ofQ t23225) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) ∧
    (∃ γ : R, R.Le (R.ofQ t2335) γ ∧ R.Le γ (R.ofQ t23375) ∧ Eqv (zLine γ) (ofR (R.ofQ 0))) :=
  ⟨zeta_zero_201_2015, zeta_zero_20225_20275, zeta_zero_204_2045, zeta_zero_20525_2055, zeta_zero_20775_208, zeta_zero_2095_20975, zeta_zero_2115_21175, zeta_zero_21325_2135, zeta_zero_21425_21475, zeta_zero_216_21625, zeta_zero_219_21925, zeta_zero_2205_221, zeta_zero_22125_22175, zeta_zero_22375_22425, zeta_zero_22475_22525, zeta_zero_22725_2275, zeta_zero_22925_2295, zeta_zero_231_2315, zeta_zero_23175_23225, zeta_zero_2335_23375⟩

end Cx

end TDLean.Constructive
