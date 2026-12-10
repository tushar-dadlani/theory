/-
  TDLean.Millennium.BSDCubeCertF1949b -- kernel checks `hgCF1949_0` … `htbF1949_7` of `BSDCubeCertF1949` (generated; see `BSDCubeCertF1949`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1949a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1949_0 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 0 ((CF1949.ld + 1 : ℕ), (CF1949.ld + 1 : ℕ), 0) = (289113219826, 289181502094, 1780611485830344) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1949_1 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 2000 (289113219826, 289181502094, 1780611485830344) = (83586453478, 83625941555, 1799996166951692) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1949_2 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 4000 (83586453478, 83625941555, 1799996166951692) = (24165948167, 24183075915, 1836973673898605) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1949_3 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 6000 (24165948167, 24183075915, 1836973673898605) = (6986694513, 6993298770, 1820237695878784) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1949_4 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 8000 (6986694513, 6993298770, 1820237695878784) = (2019945175, 2022333206, 1821314366967322) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1949_5 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 10000 (2019945175, 2022333206, 1821314366967322) = (583992277, 584821934, 1821139034153971) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF1949_6 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 2000 12000 (583992277, 584821934, 1821139034153971) = (168839313, 169120256, 1821228129724546) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…14112`. -/
theorem hgCF1949_7 : AD.goT CF1949.rL CF1949.rH (CF1949.qEl * ilo17) (CF1949.qEh * iq17) CF1949.tr 113 14000 (168839313, 169120256, 1821228129724546) = (157406893, 157671028, 1821220265907439) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1949_7 : ∀ i, i < 113 → AD.TbOKF (4 * (-25640557 : ℤ) + 1) CF1949.tr CF1949.st pdF1949 (14000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
