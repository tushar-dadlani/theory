/-
  TDLean.Millennium.BSDCube2CertF2243b -- kernel checks `hgCKF2243_0` … `htbKF2243_4` of `BSDCube2CertF2243` (generated; see `BSDCube2CertF2243`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2243a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2243_0 : AD.goT CKF2243.rL CKF2243.rH (CKF2243.qEl * ilo17) (CKF2243.qEh * iq17) CKF2243.tr 2000 0 ((CKF2243.ld + 1 : ℕ), (CKF2243.ld + 1 : ℕ), 0) = (154488480184, 154542612046, 561842279887446) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2243_1 : AD.goT CKF2243.rL CKF2243.rH (CKF2243.qEl * ilo17) (CKF2243.qEh * iq17) CKF2243.tr 2000 2000 (154488480184, 154542612046, 561842279887446) = (23866690125, 23883419322, 587651092033052) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2243_2 : AD.goT CKF2243.rL CKF2243.rH (CKF2243.qEl * ilo17) (CKF2243.qEh * iq17) CKF2243.tr 2000 4000 (23866690125, 23883419322, 587651092033052) = (3687128246, 3691006447, 576757410194505) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2243_3 : AD.goT CKF2243.rL CKF2243.rH (CKF2243.qEl * ilo17) (CKF2243.qEh * iq17) CKF2243.tr 2000 6000 (3687128246, 3691006447, 576757410194505) = (569618392, 570418229, 576360814792022) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9732`. -/
theorem hgCKF2243_4 : AD.goT CKF2243.rL CKF2243.rH (CKF2243.qEl * ilo17) (CKF2243.qEh * iq17) CKF2243.tr 1733 8000 (569618392, 570418229, 576360814792022) = (112917378, 113111135, 576498590208070) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2243_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-33959581 : ℤ) + 1) CKF2243.tr CKF2243.st pdKF2243 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2243_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-33959581 : ℤ) + 1) CKF2243.tr CKF2243.st pdKF2243 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2243_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-33959581 : ℤ) + 1) CKF2243.tr CKF2243.st pdKF2243 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2243_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-33959581 : ℤ) + 1) CKF2243.tr CKF2243.st pdKF2243 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2243_4 : ∀ i, i < 1733 → AD.TbOKF (4 * (-33959581 : ℤ) + 1) CKF2243.tr CKF2243.st pdKF2243 (8000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
