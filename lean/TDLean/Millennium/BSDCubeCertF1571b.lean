/-
  TDLean.Millennium.BSDCubeCertF1571b -- kernel checks `hgCF1571_0` … `htbF1571_5` of `BSDCubeCertF1571` (generated; see `BSDCubeCertF1571`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1571a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1571_0 : AD.goT CF1571.rL CF1571.rH (CF1571.qEl * ilo17) (CF1571.qEh * iq17) CF1571.tr 2000 0 ((CF1571.ld + 1 : ℕ), (CF1571.ld + 1 : ℕ), 0) = (214484805915, 214547064458, 1599316500328179) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1571_1 : AD.goT CF1571.rL CF1571.rH (CF1571.qEl * ilo17) (CF1571.qEh * iq17) CF1571.tr 2000 2000 (214484805915, 214547064458, 1599316500328179) = (46003731568, 46030443265, 1605843170458201) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1571_2 : AD.goT CF1571.rL CF1571.rH (CF1571.qEl * ilo17) (CF1571.qEh * iq17) CF1571.tr 2000 4000 (46003731568, 46030443265, 1605843170458201) = (9867100952, 9875696972, 1577172517283845) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1571_3 : AD.goT CF1571.rL CF1571.rH (CF1571.qEl * ilo17) (CF1571.qEh * iq17) CF1571.tr 2000 6000 (9867100952, 9875696972, 1577172517283845) = (2116342720, 2118802304, 1577955319752663) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1571_4 : AD.goT CF1571.rL CF1571.rH (CF1571.qEl * ilo17) (CF1571.qEh * iq17) CF1571.tr 2000 8000 (2116342720, 2118802304, 1577955319752663) = (453922849, 454583325, 1577433341081534) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11001`. -/
theorem hgCF1571_5 : AD.goT CF1571.rL CF1571.rH (CF1571.qEl * ilo17) (CF1571.qEh * iq17) CF1571.tr 1002 10000 (453922849, 454583325, 1577433341081534) = (209899299, 210235978, 1577529857959255) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1571_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-16659277 : ℤ) + 1) CF1571.tr CF1571.st pdF1571 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1571_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16659277 : ℤ) + 1) CF1571.tr CF1571.st pdF1571 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1571_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16659277 : ℤ) + 1) CF1571.tr CF1571.st pdF1571 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1571_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16659277 : ℤ) + 1) CF1571.tr CF1571.st pdF1571 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1571_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-16659277 : ℤ) + 1) CF1571.tr CF1571.st pdF1571 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1571_5 : ∀ i, i < 1002 → AD.TbOKF (4 * (-16659277 : ℤ) + 1) CF1571.tr CF1571.st pdF1571 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
