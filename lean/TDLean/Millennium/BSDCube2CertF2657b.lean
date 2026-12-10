/-
  TDLean.Millennium.BSDCube2CertF2657b -- kernel checks `hgCKF2657_0` … `htbKF2657_4` of `BSDCube2CertF2657` (generated; see `BSDCube2CertF2657`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2657a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2657_0 : AD.goT CKF2657.rL CKF2657.rH (CKF2657.qEl * ilo17) (CKF2657.qEh * iq17) CKF2657.tr 2000 0 ((CKF2657.ld + 1 : ℕ), (CKF2657.ld + 1 : ℕ), 0) = (206670140535, 206731373219, 4031835893848306) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2657_1 : AD.goT CKF2657.rL CKF2657.rH (CKF2657.qEl * ilo17) (CKF2657.qEh * iq17) CKF2657.tr 2000 2000 (206670140535, 206731373219, 4031835893848306) = (42712546597, 42737861075, 4030011168325084) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2657_2 : AD.goT CKF2657.rL CKF2657.rH (CKF2657.qEl * ilo17) (CKF2657.qEh * iq17) CKF2657.tr 2000 4000 (42712546597, 42737861075, 4030011168325084) = (8827407525, 8835257196, 4043081663180744) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2657_3 : AD.goT CKF2657.rL CKF2657.rH (CKF2657.qEl * ilo17) (CKF2657.qEh * iq17) CKF2657.tr 2000 6000 (8827407525, 8835257196, 4043081663180744) = (1824361054, 1826525361, 4043340563113922) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9487`. -/
theorem hgCKF2657_4 : AD.goT CKF2657.rL CKF2657.rH (CKF2657.qEl * ilo17) (CKF2657.qEh * iq17) CKF2657.tr 1488 8000 (1824361054, 1826525361, 4043340563113922) = (564517092, 565312242, 4043476556220934) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2657_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-47652631 : ℤ) + 1) CKF2657.tr CKF2657.st pdKF2657 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2657_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-47652631 : ℤ) + 1) CKF2657.tr CKF2657.st pdKF2657 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2657_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-47652631 : ℤ) + 1) CKF2657.tr CKF2657.st pdKF2657 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2657_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-47652631 : ℤ) + 1) CKF2657.tr CKF2657.st pdKF2657 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2657_4 : ∀ i, i < 1488 → AD.TbOKF (4 * (-47652631 : ℤ) + 1) CKF2657.tr CKF2657.st pdKF2657 (8000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
