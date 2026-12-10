/-
  TDLean.Millennium.BSDCube2CertF2207b -- kernel checks `hgCKF2207_0` … `htbKF2207_4` of `BSDCube2CertF2207` (generated; see `BSDCube2CertF2207`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2207a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2207_0 : AD.goT CKF2207.rL CKF2207.rH (CKF2207.qEl * ilo17) (CKF2207.qEh * iq17) CKF2207.tr 2000 0 ((CKF2207.ld + 1 : ℕ), (CKF2207.ld + 1 : ℕ), 0) = (149853307641, 149906416369, 594285298188072) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2207_1 : AD.goT CKF2207.rL CKF2207.rH (CKF2207.qEl * ilo17) (CKF2207.qEh * iq17) CKF2207.tr 2000 2000 (149853307641, 149906416369, 594285298188072) = (22456013429, 22471934046, 572382249134506) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2207_2 : AD.goT CKF2207.rL CKF2207.rH (CKF2207.qEl * ilo17) (CKF2207.qEh * iq17) CKF2207.tr 2000 4000 (22456013429, 22471934046, 572382249134506) = (3365107451, 3368687545, 571290666103227) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2207_3 : AD.goT CKF2207.rL CKF2207.rH (CKF2207.qEl * ilo17) (CKF2207.qEh * iq17) CKF2207.tr 2000 6000 (3365107451, 3368687545, 571290666103227) = (504272035, 504988326, 570842742689917) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9552`. -/
theorem hgCKF2207_4 : AD.goT CKF2207.rL CKF2207.rH (CKF2207.qEl * ilo17) (CKF2207.qEh * iq17) CKF2207.tr 1553 8000 (504272035, 504988326, 570842742689917) = (115496352, 115693047, 570773465065139) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2207_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-32878231 : ℤ) + 1) CKF2207.tr CKF2207.st pdKF2207 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2207_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-32878231 : ℤ) + 1) CKF2207.tr CKF2207.st pdKF2207 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2207_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-32878231 : ℤ) + 1) CKF2207.tr CKF2207.st pdKF2207 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2207_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-32878231 : ℤ) + 1) CKF2207.tr CKF2207.st pdKF2207 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2207_4 : ∀ i, i < 1553 → AD.TbOKF (4 * (-32878231 : ℤ) + 1) CKF2207.tr CKF2207.st pdKF2207 (8000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
