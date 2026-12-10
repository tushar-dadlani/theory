/-
  TDLean.Millennium.BSDCubeCertF1733b -- kernel checks `hgCF1733_0` … `htbF1733_8` of `BSDCubeCertF1733` (generated; see `BSDCubeCertF1733`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1733a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1733_0 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 0 ((CF1733.ld + 1 : ℕ), (CF1733.ld + 1 : ℕ), 0) = (247682692301, 247748135901, 199565413622540) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1733_1 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 2000 (247682692301, 247748135901, 199565413622540) = (61346715665, 61379139237, 110907998160151) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1733_2 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 4000 (61346715665, 61379139237, 110907998160151) = (15194519201, 15206567842, 100476289426324) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1733_3 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 6000 (15194519201, 15206567842, 100476289426324) = (3763418898, 3767399367, 103596370607309) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1733_4 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 8000 (3763418898, 3767399367, 103596370607309) = (932133195, 933366701, 103216898731921) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1733_5 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 10000 (932133195, 933366701, 103216898731921) = (230872721, 231240394, 103201973768186) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCF1733_6 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 12000 (230872721, 231240394, 103201973768186) = (57182643, 57289918, 103162049462308) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…15999`. -/
theorem hgCF1733_7 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 2000 14000 (57182643, 57289918, 103162049462308) = (14162609, 14193998, 103156153302595) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `16000…16326`. -/
theorem hgCF1733_8 : AD.goT CF1733.rL CF1733.rH (CF1733.qEl * ilo17) (CF1733.qEh * iq17) CF1733.tr 327 16000 (14162609, 14193998, 103156153302595) = (11273001, 11298762, 103154615677049) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_7 : ∀ i, i < 2000 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (14000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1733_8 : ∀ i, i < 327 → AD.TbOKF (4 * (-20272201 : ℤ) + 1) CF1733.tr CF1733.st pdF1733 (16000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
