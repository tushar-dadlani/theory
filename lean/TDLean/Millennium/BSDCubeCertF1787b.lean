/-
  TDLean.Millennium.BSDCubeCertF1787b -- kernel checks `hgCF1787_0` … `htbF1787_7` of `BSDCubeCertF1787` (generated; see `BSDCubeCertF1787`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1787a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1787_0 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 0 ((CF1787.ld + 1 : ℕ), (CF1787.ld + 1 : ℕ), 0) = (258351596517, 258417788861, 345421209729545) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1787_1 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 2000 (258351596517, 258417788861, 345421209729545) = (66745547015, 66779754004, 461639763795670) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1787_2 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 4000 (66745547015, 66779754004, 461639763795670) = (17243818119, 17257076869, 433015022737847) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1787_3 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 6000 (17243818119, 17257076869, 433015022737847) = (4454967407, 4459536182, 428867624387132) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1787_4 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 8000 (4454967407, 4459536182, 428867624387132) = (1150947395, 1152424035, 427786965808201) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1787_5 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 10000 (1150947395, 1152424035, 427786965808201) = (297348545, 297807408, 427752925910120) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF1787_6 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 2000 12000 (297348545, 297807408, 427752925910120) = (76819916, 76959288, 427788934458320) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…14823`. -/
theorem hgCF1787_7 : AD.goT CF1787.rL CF1787.rH (CF1787.qEl * ilo17) (CF1787.qEh * iq17) CF1787.tr 824 14000 (76819916, 76959288, 427788934458320) = (43984714, 44069790, 427788266710372) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1787_7 : ∀ i, i < 824 → AD.TbOKF (4 * (-21555241 : ℤ) + 1) CF1787.tr CF1787.st pdF1787 (14000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
