/-
  TDLean.Millennium.BSDCube2CertF2693b -- kernel checks `hgCKF2693_0` … `htbKF2693_6` of `BSDCube2CertF2693` (generated; see `BSDCube2CertF2693`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2693a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2693_0 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 2000 0 ((CKF2693.ld + 1 : ℕ), (CKF2693.ld + 1 : ℕ), 0) = (211072250801, 211133941877, 183113820078537) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2693_1 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 2000 2000 (211072250801, 211133941877, 183113820078537) = (44551494673, 44577541823, 135897852122174) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2693_2 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 2000 4000 (44551494673, 44577541823, 135897852122174) = (9403583779, 9411832612, 159651215535220) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2693_3 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 2000 6000 (9403583779, 9411832612, 159651215535220) = (1984835094, 1987157819, 161859810077504) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2693_4 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 2000 8000 (1984835094, 1987157819, 161859810077504) = (418943097, 419556958, 161714176679482) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2693_5 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 2000 10000 (418943097, 419556958, 161714176679482) = (88426754, 88583212, 161626629254524) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13790`. -/
theorem hgCKF2693_6 : AD.goT CKF2693.rL CKF2693.rH (CKF2693.qEl * ilo17) (CKF2693.qEh * iq17) CKF2693.tr 1791 12000 (88426754, 88583212, 161626629254524) = (21958473, 22004055, 161657351111770) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2693_6 : ∀ i, i < 1791 → AD.TbOKF (4 * (-48952681 : ℤ) + 1) CKF2693.tr CKF2693.st pdKF2693 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
