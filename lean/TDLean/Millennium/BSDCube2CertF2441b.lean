/-
  TDLean.Millennium.BSDCube2CertF2441b -- kernel checks `hgCKF2441_0` … `htbKF2441_5` of `BSDCube2CertF2441` (generated; see `BSDCube2CertF2441`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2441a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2441_0 : AD.goT CKF2441.rL CKF2441.rH (CKF2441.qEl * ilo17) (CKF2441.qEh * iq17) CKF2441.tr 2000 0 ((CKF2441.ld + 1 : ℕ), (CKF2441.ld + 1 : ℕ), 0) = (179758305420, 179815887641, 605259938248657) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2441_1 : AD.goT CKF2441.rL CKF2441.rH (CKF2441.qEl * ilo17) (CKF2441.qEh * iq17) CKF2441.tr 2000 2000 (179758305420, 179815887641, 605259938248657) = (32313047969, 32333753837, 607586091570967) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2441_2 : AD.goT CKF2441.rL CKF2441.rH (CKF2441.qEl * ilo17) (CKF2441.qEh * iq17) CKF2441.tr 2000 4000 (32313047969, 32333753837, 607586091570967) = (5808538294, 5814123117, 609718968675740) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2441_3 : AD.goT CKF2441.rL CKF2441.rH (CKF2441.qEl * ilo17) (CKF2441.qEh * iq17) CKF2441.tr 2000 6000 (5808538294, 5814123117, 609718968675740) = (1044132529, 1045472185, 610488635397387) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2441_4 : AD.goT CKF2441.rL CKF2441.rH (CKF2441.qEl * ilo17) (CKF2441.qEh * iq17) CKF2441.tr 2000 8000 (1044132529, 1045472185, 610488635397387) = (187691021, 187992974, 610360376550523) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…10722`. -/
theorem hgCKF2441_5 : AD.goT CKF2441.rL CKF2441.rH (CKF2441.qEl * ilo17) (CKF2441.qEh * iq17) CKF2441.tr 723 10000 (187691021, 187992974, 610360376550523) = (100928166, 101102790, 610344062563575) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2441_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-40219747 : ℤ) + 1) CKF2441.tr CKF2441.st pdKF2441 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2441_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40219747 : ℤ) + 1) CKF2441.tr CKF2441.st pdKF2441 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2441_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40219747 : ℤ) + 1) CKF2441.tr CKF2441.st pdKF2441 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2441_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40219747 : ℤ) + 1) CKF2441.tr CKF2441.st pdKF2441 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2441_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40219747 : ℤ) + 1) CKF2441.tr CKF2441.st pdKF2441 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2441_5 : ∀ i, i < 723 → AD.TbOKF (4 * (-40219747 : ℤ) + 1) CKF2441.tr CKF2441.st pdKF2441 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
