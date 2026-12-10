/-
  TDLean.Millennium.BSDCube2CertF2711b -- kernel checks `hgCKF2711_0` … `htbKF2711_6` of `BSDCube2CertF2711` (generated; see `BSDCube2CertF2711`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2711a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2711_0 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 2000 0 ((CKF2711.ld + 1 : ℕ), (CKF2711.ld + 1 : ℕ), 0) = (213263501827, 213325406040, 703903030068932) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2711_1 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 2000 2000 (213263501827, 213325406040, 703903030068932) = (45481320795, 45507729255, 642861048094344) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2711_2 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 2000 4000 (45481320795, 45507729255, 642861048094344) = (9699505256, 9707955300, 652007733451190) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2711_3 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 2000 6000 (9699505256, 9707955300, 652007733451190) = (2068549957, 2070954009, 653729276457883) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2711_4 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 2000 8000 (2068549957, 2070954009, 653729276457883) = (441145700, 441787606, 654294014622117) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2711_5 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 2000 10000 (441145700, 441787606, 654294014622117) = (94079761, 94245026, 654244146036220) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12090`. -/
theorem hgCKF2711_6 : AD.goT CKF2711.rL CKF2711.rH (CKF2711.qEl * ilo17) (CKF2711.qEh * iq17) CKF2711.tr 91 12000 (94079761, 94245026, 654244146036220) = (87692345, 87847638, 654250685024994) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2711_6 : ∀ i, i < 91 → AD.TbOKF (4 * (-49609267 : ℤ) + 1) CKF2711.tr CKF2711.st pdKF2711 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
