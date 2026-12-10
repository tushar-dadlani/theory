/-
  TDLean.Millennium.BSDCubeCertF2003b -- kernel checks `hgCF2003_0` … `htbF2003_8` of `BSDCubeCertF2003` (generated; see `BSDCubeCertF2003`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF2003a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF2003_0 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 0 ((CF2003.ld + 1 : ℕ), (CF2003.ld + 1 : ℕ), 0) = (298949555394, 299018364399, 534443119752089) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF2003_1 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 2000 (298949555394, 299018364399, 534443119752089) = (89370836281, 89411982645, 447349669861932) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF2003_2 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 4000 (89370836281, 89411982645, 447349669861932) = (26717371246, 26735825342, 457853870136441) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF2003_3 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 6000 (26717371246, 26735825342, 457853870136441) = (7987145692, 7994503334, 463499942634657) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF2003_4 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 8000 (7987145692, 7994503334, 463499942634657) = (2387753078, 2390503890, 462117057121780) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF2003_5 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 10000 (2387753078, 2390503890, 462117057121780) = (713817139, 714805147, 462131885223036) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF2003_6 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 12000 (713817139, 714805147, 462131885223036) = (213394748, 213740437, 462202394660096) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…15999`. -/
theorem hgCF2003_7 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 2000 14000 (213394748, 213740437, 462202394660096) = (63793675, 63912899, 462198886770705) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `16000…16865`. -/
theorem hgCF2003_8 : AD.goT CF2003.rL CF2003.rH (CF2003.qEl * ilo17) (CF2003.qEh * iq17) CF2003.tr 866 16000 (63793675, 63912899, 462198886770705) = (37818789, 37893921, 462191845605485) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_7 : ∀ i, i < 2000 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (14000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF2003_8 : ∀ i, i < 866 → AD.TbOKF (4 * (-27081061 : ℤ) + 1) CF2003.tr CF2003.st pdF2003 (16000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
