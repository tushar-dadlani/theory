/-
  TDLean.Millennium.BSDCube2CertF2801b -- kernel checks `hgCKF2801_0` … `htbKF2801_7` of `BSDCube2CertF2801` (generated; see `BSDCube2CertF2801`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2801a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2801_0 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 0 ((CKF2801.ld + 1 : ℕ), (CKF2801.ld + 1 : ℕ), 0) = (224119239268, 224182498127, 116480561931629) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2801_1 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 2000 (224119239268, 224182498127, 116480561931629) = (50229432997, 50257792868, 185204368170437) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2801_2 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 4000 (50229432997, 50257792868, 185204368170437) = (11257381817, 11266918047, 171879983750330) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2801_3 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 6000 (11257381817, 11266918047, 171879983750330) = (2522995341, 2525846353, 166188471240104) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2801_4 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 8000 (2522995341, 2525846353, 166188471240104) = (565451274, 566251055, 165585249630821) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2801_5 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 10000 (565451274, 566251055, 165585249630821) = (126727991, 126944112, 165766755932855) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCKF2801_6 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 2000 12000 (126727991, 126944112, 165766755932855) = (28401663, 28459160, 165736518222859) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…14415`. -/
theorem hgCKF2801_7 : AD.goT CKF2801.rL CKF2801.rH (CKF2801.qEl * ilo17) (CKF2801.qEh * iq17) CKF2801.tr 416 14000 (28401663, 28459160, 165736518222859) = (20808453, 20852154, 165734036224062) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2801_7 : ∀ i, i < 416 → AD.TbOKF (4 * (-52957807 : ℤ) + 1) CKF2801.tr CKF2801.st pdKF2801 (14000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
