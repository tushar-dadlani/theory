/-
  TDLean.Millennium.BSDCube2CertF2999b -- kernel checks `hgCKF2999_0` … `htbKF2999_6` of `BSDCube2CertF2999` (generated; see `BSDCube2CertF2999`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2999a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2999_0 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 2000 0 ((CKF2999.ld + 1 : ℕ), (CKF2999.ld + 1 : ℕ), 0) = (247378512489, 247443875761, 539722744048443) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2999_1 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 2000 2000 (247378512489, 247443875761, 539722744048443) = (61196128051, 61228472057, 710929855528392) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2999_2 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 2000 4000 (61196128051, 61228472057, 710929855528392) = (15138606625, 15150610934, 687186141526387) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2999_3 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 2000 6000 (15138606625, 15150610934, 687186141526387) = (3744965469, 3748926415, 700998833017325) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2999_4 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 2000 8000 (3744965469, 3748926415, 700998833017325) = (926423446, 927649413, 699617498358576) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2999_5 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 2000 10000 (926423446, 927649413, 699617498358576) = (229176713, 229541707, 699257306650016) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13569`. -/
theorem hgCKF2999_6 : AD.goT CKF2999.rL CKF2999.rH (CKF2999.qEl * ilo17) (CKF2999.qEh * iq17) CKF2999.tr 1570 12000 (229176713, 229541707, 699257306650016) = (76552071, 76690843, 699165833985210) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2999_6 : ∀ i, i < 1570 → AD.TbOKF (4 * (-60709507 : ℤ) + 1) CKF2999.tr CKF2999.st pdKF2999 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
