/-
  TDLean.Millennium.BSDCube2CertF2927b -- kernel checks `hgCKF2927_0` … `htbKF2927_6` of `BSDCube2CertF2927` (generated; see `BSDCube2CertF2927`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2927a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2927_0 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 2000 0 ((CKF2927.ld + 1 : ℕ), (CKF2927.ld + 1 : ℕ), 0) = (239022410886, 239087002935, 610755964972766) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2927_1 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 2000 2000 (239022410886, 239087002935, 610755964972766) = (57131712518, 57162595374, 685505934418361) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2927_2 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 2000 4000 (57131712518, 57162595374, 685505934418361) = (13655759160, 13666834109, 690264347711751) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2927_3 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 2000 6000 (13655759160, 13666834109, 690264347711751) = (3264031941, 3267562937, 688634659457622) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2927_4 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 2000 8000 (3264031941, 3267562937, 688634659457622) = (780176257, 781232366, 688536496845386) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2927_5 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 2000 10000 (780176257, 781232366, 688536496845386) = (186479083, 186783041, 688859364746530) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13196`. -/
theorem hgCKF2927_6 : AD.goT CKF2927.rL CKF2927.rH (CKF2927.qEl * ilo17) (CKF2927.qEh * iq17) CKF2927.tr 1197 12000 (186479083, 186783041, 688859364746530) = (79181449, 79324149, 688816900645134) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2927_6 : ∀ i, i < 1197 → AD.TbOKF (4 * (-57829471 : ℤ) + 1) CKF2927.tr CKF2927.st pdKF2927 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
