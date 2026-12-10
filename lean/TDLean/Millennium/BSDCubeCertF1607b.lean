/-
  TDLean.Millennium.BSDCubeCertF1607b -- kernel checks `hgCF1607_0` … `htbF1607_5` of `BSDCubeCertF1607` (generated; see `BSDCubeCertF1607`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1607a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1607_0 : AD.goT CF1607.rL CF1607.rH (CF1607.qEl * ilo17) (CF1607.qEh * iq17) CF1607.tr 2000 0 ((CF1607.ld + 1 : ℕ), (CF1607.ld + 1 : ℕ), 0) = (222011046856, 222073710982, 1636646703746825) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1607_1 : AD.goT CF1607.rL CF1607.rH (CF1607.qEl * ilo17) (CF1607.qEh * iq17) CF1607.tr 2000 2000 (222011046856, 222073710982, 1636646703746825) = (49288904514, 49316733508, 1592086831545266) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1607_2 : AD.goT CF1607.rL CF1607.rH (CF1607.qEl * ilo17) (CF1607.qEh * iq17) CF1607.tr 2000 4000 (49288904514, 49316733508, 1592086831545266) = (10942680815, 10951950527, 1597415017557430) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1607_3 : AD.goT CF1607.rL CF1607.rH (CF1607.qEl * ilo17) (CF1607.qEh * iq17) CF1607.tr 2000 6000 (10942680815, 10951950527, 1597415017557430) = (2429395532, 2432140805, 1600973256212115) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1607_4 : AD.goT CF1607.rL CF1607.rH (CF1607.qEl * ilo17) (CF1607.qEh * iq17) CF1607.tr 2000 8000 (2429395532, 2432140805, 1600973256212115) = (539352129, 540115038, 1601392583240309) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11293`. -/
theorem hgCF1607_5 : AD.goT CF1607.rL CF1607.rH (CF1607.qEl * ilo17) (CF1607.qEh * iq17) CF1607.tr 1294 10000 (539352129, 540115038, 1601392583240309) = (203692886, 204019064, 1601369588993207) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1607_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-17431531 : ℤ) + 1) CF1607.tr CF1607.st pdF1607 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1607_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-17431531 : ℤ) + 1) CF1607.tr CF1607.st pdF1607 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1607_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-17431531 : ℤ) + 1) CF1607.tr CF1607.st pdF1607 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1607_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-17431531 : ℤ) + 1) CF1607.tr CF1607.st pdF1607 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1607_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-17431531 : ℤ) + 1) CF1607.tr CF1607.st pdF1607 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1607_5 : ∀ i, i < 1294 → AD.TbOKF (4 * (-17431531 : ℤ) + 1) CF1607.tr CF1607.st pdF1607 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
