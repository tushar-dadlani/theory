/-
  TDLean.Millennium.BSDCubeCertF1913b -- kernel checks `hgCF1913_0` … `htbF1913_6` of `BSDCubeCertF1913` (generated; see `BSDCubeCertF1913`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1913a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1913_0 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 2000 0 ((CF1913.ld + 1 : ℕ), (CF1913.ld + 1 : ℕ), 0) = (282439891406, 282507729122, 1620232311493916) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1913_1 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 2000 2000 (282439891406, 282507729122, 1620232311493916) = (79772291850, 79810617410, 1840257447354391) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1913_2 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 2000 4000 (79772291850, 79810617410, 1840257447354391) = (22530876933, 22547116806, 1799932500594312) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1913_3 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 2000 6000 (22530876933, 22547116806, 1799932500594312) = (6363617885, 6369735309, 1800699711198554) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1913_4 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 2000 8000 (6363617885, 6369735309, 1800699711198554) = (1797338986, 1799500027, 1799134229819097) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1913_5 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 2000 10000 (1797338986, 1799500027, 1799134229819097) = (507639669, 508373226, 1798672154735175) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13812`. -/
theorem hgCF1913_6 : AD.goT CF1913.rL CF1913.rH (CF1913.qEl * ilo17) (CF1913.qEh * iq17) CF1913.tr 1813 12000 (507639669, 508373226, 1798672154735175) = (161368421, 161637860, 1798714950740610) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1913_6 : ∀ i, i < 1813 → AD.TbOKF (4 * (-24702091 : ℤ) + 1) CF1913.tr CF1913.st pdF1913 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
