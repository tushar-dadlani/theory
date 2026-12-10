/-
  TDLean.Millennium.BSDCubeCertF1823b -- kernel checks `hgCF1823_0` … `htbF1823_8` of `BSDCubeCertF1823` (generated; see `BSDCubeCertF1823`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1823a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1823_0 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 0 ((CF1823.ld + 1 : ℕ), (CF1823.ld + 1 : ℕ), 0) = (265349901208, 265416292112, 118312942204745) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1823_1 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 2000 (265349901208, 265416292112, 118312942204745) = (70410569672, 70445808537, 110022214307502) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1823_2 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 4000 (70410569672, 70445808537, 110022214307502) = (18683437195, 18697465804, 116158544918200) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1823_3 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 6000 (18683437195, 18697465804, 116158544918200) = (4957647672, 4962612594, 106626208581742) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1823_4 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 8000 (4957647672, 4962612594, 106626208581742) = (1315510779, 1317158778, 106596105459743) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1823_5 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 10000 (1315510779, 1317158778, 106596105459743) = (349070097, 349595947, 106809194121299) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF1823_6 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 12000 (349070097, 349595947, 106809194121299) = (92625167, 92789021, 106837022401694) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…15999`. -/
theorem hgCF1823_7 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 2000 14000 (92625167, 92789021, 106837022401694) = (24577528, 24628280, 106844833089391) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `16000…17274`. -/
theorem hgCF1823_8 : AD.goT CF1823.rL CF1823.rH (CF1823.qEl * ilo17) (CF1823.qEh * iq17) CF1823.tr 1275 16000 (24577528, 24628280, 106844833089391) = (10548848, 10573185, 106842412544708) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_7 : ∀ i, i < 2000 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (14000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1823_8 : ∀ i, i < 1275 → AD.TbOKF (4 * (-22432471 : ℤ) + 1) CF1823.tr CF1823.st pdF1823 (16000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
