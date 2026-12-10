/-
  TDLean.Millennium.BSDCubeCertF1427b -- kernel checks `hgCF1427_0` … `htbF1427_6` of `BSDCubeCertF1427` (generated; see `BSDCubeCertF1427`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1427a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1427_0 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 2000 0 ((CF1427.ld + 1 : ℕ), (CF1427.ld + 1 : ℕ), 0) = (183622740870, 183681192653, 120524032740697) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1427_1 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 2000 2000 (183622740870, 183681192653, 120524032740697) = (33717310570, 33738780916, 85144264048527) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1427_2 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 2000 4000 (33717310570, 33738780916, 85144264048527) = (6191264521, 6197179992, 91291128575352) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1427_3 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 2000 6000 (6191264521, 6197179992, 91291128575352) = (1136856484, 1138305896, 91689868138198) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1427_4 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 2000 8000 (1136856484, 1138305896, 91689868138198) = (208752219, 209085871, 91364996055435) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1427_5 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 2000 10000 (208752219, 209085871, 91364996055435) = (38331157, 38405629, 91318044905437) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13128`. -/
theorem hgCF1427_6 : AD.goT CF1427.rL CF1427.rH (CF1427.qEl * ilo17) (CF1427.qEh * iq17) CF1427.tr 1129 12000 (38331157, 38405629, 91318044905437) = (14724054, 14756053, 91321977956939) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1427_6 : ∀ i, i < 1129 → AD.TbOKF (4 * (-13745221 : ℤ) + 1) CF1427.tr CF1427.st pdF1427 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
