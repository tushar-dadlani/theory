/-
  TDLean.Millennium.BSDCube2CertF2297b -- kernel checks `hgCKF2297_0` … `htbKF2297_5` of `BSDCube2CertF2297` (generated; see `BSDCube2CertF2297`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2297a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2297_0 : AD.goT CKF2297.rL CKF2297.rH (CKF2297.qEl * ilo17) (CKF2297.qEh * iq17) CKF2297.tr 2000 0 ((CKF2297.ld + 1 : ℕ), (CKF2297.ld + 1 : ℕ), 0) = (161422642114, 161477909404, 117792079277456) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2297_1 : AD.goT CKF2297.rL CKF2297.rH (CKF2297.qEl * ilo17) (CKF2297.qEh * iq17) CKF2297.tr 2000 2000 (161422642114, 161477909404, 117792079277456) = (26057268997, 26075115621, 148994236342742) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2297_2 : AD.goT CKF2297.rL CKF2297.rH (CKF2297.qEl * ilo17) (CKF2297.qEh * iq17) CKF2297.tr 2000 4000 (26057268997, 26075115621, 148994236342742) = (4206232755, 4210555600, 144992706408458) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2297_3 : AD.goT CKF2297.rL CKF2297.rH (CKF2297.qEl * ilo17) (CKF2297.qEh * iq17) CKF2297.tr 2000 6000 (4206232755, 4210555600, 144992706408458) = (678980745, 679912176, 145467585325790) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2297_4 : AD.goT CKF2297.rL CKF2297.rH (CKF2297.qEl * ilo17) (CKF2297.qEh * iq17) CKF2297.tr 2000 8000 (678980745, 679912176, 145467585325790) = (109602401, 109791246, 145654354729421) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11528`. -/
theorem hgCKF2297_5 : AD.goT CKF2297.rL CKF2297.rH (CKF2297.qEl * ilo17) (CKF2297.qEh * iq17) CKF2297.tr 1529 10000 (109602401, 109791246, 145654354729421) = (27183305, 27238105, 145657332265388) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2297_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-35614411 : ℤ) + 1) CKF2297.tr CKF2297.st pdKF2297 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2297_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-35614411 : ℤ) + 1) CKF2297.tr CKF2297.st pdKF2297 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2297_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-35614411 : ℤ) + 1) CKF2297.tr CKF2297.st pdKF2297 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2297_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-35614411 : ℤ) + 1) CKF2297.tr CKF2297.st pdKF2297 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2297_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-35614411 : ℤ) + 1) CKF2297.tr CKF2297.st pdKF2297 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2297_5 : ∀ i, i < 1529 → AD.TbOKF (4 * (-35614411 : ℤ) + 1) CKF2297.tr CKF2297.st pdKF2297 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
