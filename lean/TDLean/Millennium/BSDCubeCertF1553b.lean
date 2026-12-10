/-
  TDLean.Millennium.BSDCubeCertF1553b -- kernel checks `hgCF1553_0` … `htbF1553_6` of `BSDCubeCertF1553` (generated; see `BSDCubeCertF1553`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1553a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1553_0 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 2000 0 ((CF1553.ld + 1 : ℕ), (CF1553.ld + 1 : ℕ), 0) = (210691523806, 210753103663, 417364370266259) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1553_1 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 2000 2000 (210691523806, 210753103663, 417364370266259) = (44390917795, 44416871100, 379924360799161) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1553_2 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 2000 4000 (44390917795, 44416871100, 379924360799161) = (9352789617, 9360993920, 387623645673514) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1553_3 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 2000 6000 (9352789617, 9360993920, 387623645673514) = (1970552986, 1972859017, 391053061895968) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1553_4 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 2000 8000 (1970552986, 1972859017, 391053061895968) = (415178307, 415786669, 390232822923086) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1553_5 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 2000 10000 (415178307, 415786669, 390232822923086) = (87474037, 87628836, 390238808109078) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12640`. -/
theorem hgCF1553_6 : AD.goT CF1553.rL CF1553.rH (CF1553.qEl * ilo17) (CF1553.qEh * iq17) CF1553.tr 641 12000 (87474037, 87628836, 390238808109078) = (53101406, 53200859, 390217381406250) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1553_6 : ∀ i, i < 641 → AD.TbOKF (4 * (-16279711 : ℤ) + 1) CF1553.tr CF1553.st pdF1553 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
