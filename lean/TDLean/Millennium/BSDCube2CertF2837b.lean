/-
  TDLean.Millennium.BSDCube2CertF2837b -- kernel checks `hgCKF2837_0` … `htbKF2837_6` of `BSDCube2CertF2837` (generated; see `BSDCube2CertF2837`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2837a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2837_0 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 2000 0 ((CKF2837.ld + 1 : ℕ), (CKF2837.ld + 1 : ℕ), 0) = (228413212623, 228476768273, 703908313681579) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2837_1 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 2000 2000 (228413212623, 228476768273, 703908313681579) = (52172595285, 52201634049, 645194076979608) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2837_2 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 2000 4000 (52172595285, 52201634049, 645194076979608) = (11916909606, 11926861136, 673040256100808) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2837_3 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 2000 6000 (11916909606, 11926861136, 673040256100808) = (2721979084, 2725011208, 673832404145891) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2837_4 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 2000 8000 (2721979084, 2725011208, 673832404145891) = (621735462, 622602267, 674414221240237) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2837_5 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 2000 10000 (621735462, 622602267, 674414221240237) = (142012078, 142250672, 674494935815838) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12734`. -/
theorem hgCKF2837_6 : AD.goT CKF2837.rL CKF2837.rH (CKF2837.qEl * ilo17) (CKF2837.qEh * iq17) CKF2837.tr 735 12000 (142012078, 142250672, 674494935815838) = (82537977, 82685661, 674491933373013) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2837_6 : ∀ i, i < 735 → AD.TbOKF (4 * (-54327841 : ℤ) + 1) CKF2837.tr CKF2837.st pdKF2837 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
