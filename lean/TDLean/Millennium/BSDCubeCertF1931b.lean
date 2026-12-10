/-
  TDLean.Millennium.BSDCubeCertF1931b -- kernel checks `hgCF1931_0` … `htbF1931_9` of `BSDCubeCertF1931` (generated; see `BSDCubeCertF1931`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1931a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1931_0 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 0 ((CF1931.ld + 1 : ℕ), (CF1931.ld + 1 : ℕ), 0) = (285788254350, 285856323806, 129558793964655) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1931_1 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 2000 (285788254350, 285856323806, 129558793964655) = (81674925915, 81713838265, 124436199676686) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1931_2 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 4000 (81674925915, 81713838265, 124436199676686) = (23341733982, 23358417926, 111048021339662) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1931_3 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 6000 (23341733982, 23358417926, 111048021339662) = (6670792851, 6677152045, 111515209694760) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1931_4 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 8000 (6670792851, 6677152045, 111515209694760) = (1906433666, 1908706700, 110265681708991) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1931_5 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 10000 (1906433666, 1908706700, 110265681708991) = (544835781, 545616445, 111109782926177) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF1931_6 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 12000 (544835781, 545616445, 111109782926177) = (155707077, 155968481, 110882041640608) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…15999`. -/
theorem hgCF1931_7 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 14000 (155707077, 155968481, 110882041640608) = (44498691, 44585152, 110921456918867) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `16000…17999`. -/
theorem hgCF1931_8 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 2000 16000 (44498691, 44585152, 110921456918867) = (12716631, 12745505, 110926242821755) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `18000…18421`. -/
theorem hgCF1931_9 : AD.goT CF1931.rL CF1931.rH (CF1931.qEl * ilo17) (CF1931.qEh * iq17) CF1931.tr 422 18000 (12716631, 12745505, 110926242821755) = (9763127, 9786169, 110922641354642) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_7 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (14000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_8 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (16000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1931_9 : ∀ i, i < 422 → AD.TbOKF (4 * (-25169137 : ℤ) + 1) CF1931.tr CF1931.st pdF1931 (18000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
