/-
  TDLean.Millennium.BSDCubeCertF1877b -- kernel checks `hgCF1877_0` … `htbF1877_8` of `BSDCubeCertF1877` (generated; see `BSDCubeCertF1877`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1877a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1877_0 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 0 ((CF1877.ld + 1 : ℕ), (CF1877.ld + 1 : ℕ), 0) = (275673248705, 275740565674, 193471050906337) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1877_1 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 2000 (275673248705, 275740565674, 193471050906337) = (75995739657, 76032859966, 85484669681632) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1877_2 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 4000 (75995739657, 76032859966, 85484669681632) = (20949991925, 20965344345, 105492168202794) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1877_3 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 6000 (20949991925, 20965344345, 105492168202794) = (5775351787, 5780996434, 108076245024165) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1877_4 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 8000 (5775351787, 5780996434, 108076245024165) = (1592109415, 1594055786, 109532000998008) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1877_5 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 10000 (1592109415, 1594055786, 109532000998008) = (438901404, 439546400, 109260148584233) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF1877_6 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 12000 (438901404, 439546400, 109260148584233) = (120992814, 121201316, 109280304006785) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…15999`. -/
theorem hgCF1877_7 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 2000 14000 (120992814, 121201316, 109280304006785) = (33353923, 33420681, 109287827909888) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `16000…17841`. -/
theorem hgCF1877_8 : AD.goT CF1877.rL CF1877.rH (CF1877.qEl * ilo17) (CF1877.qEh * iq17) CF1877.tr 1842 16000 (33353923, 33420681, 109287827909888) = (10179515, 10203272, 109287485720838) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_7 : ∀ i, i < 2000 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (14000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1877_8 : ∀ i, i < 1842 → AD.TbOKF (4 * (-23781121 : ℤ) + 1) CF1877.tr CF1877.st pdF1877 (16000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
