/-
  TDLean.Millennium.BSDCube2CertF2351b -- kernel checks `hgCKF2351_0` … `htbKF2351_5` of `BSDCube2CertF2351` (generated; see `BSDCube2CertF2351`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2351a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2351_0 : AD.goT CKF2351.rL CKF2351.rH (CKF2351.qEl * ilo17) (CKF2351.qEh * iq17) CKF2351.tr 2000 0 ((CKF2351.ld + 1 : ℕ), (CKF2351.ld + 1 : ℕ), 0) = (168327884721, 168384166694, 201738427434694) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2351_1 : AD.goT CKF2351.rL CKF2351.rH (CKF2351.qEl * ilo17) (CKF2351.qEh * iq17) CKF2351.tr 2000 2000 (168327884721, 168384166694, 201738427434694) = (28334276393, 28353227976, 148351604926527) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2351_2 : AD.goT CKF2351.rL CKF2351.rH (CKF2351.qEl * ilo17) (CKF2351.qEh * iq17) CKF2351.tr 2000 4000 (28334276393, 28353227976, 148351604926527) = (4769448352, 4774235128, 147383052477293) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2351_3 : AD.goT CKF2351.rL CKF2351.rH (CKF2351.qEl * ilo17) (CKF2351.qEh * iq17) CKF2351.tr 2000 6000 (4769448352, 4774235128, 147383052477293) = (802830692, 803906069, 147674826986716) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2351_4 : AD.goT CKF2351.rL CKF2351.rH (CKF2351.qEl * ilo17) (CKF2351.qEh * iq17) CKF2351.tr 2000 8000 (802830692, 803906069, 147674826986716) = (135138335, 135365514, 147887782835380) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11834`. -/
theorem hgCKF2351_5 : AD.goT CKF2351.rL CKF2351.rH (CKF2351.qEl * ilo17) (CKF2351.qEh * iq17) CKF2351.tr 1835 10000 (135138335, 135365514, 147887782835380) = (26349316, 26402610, 147883193693010) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2351_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-37308607 : ℤ) + 1) CKF2351.tr CKF2351.st pdKF2351 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2351_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-37308607 : ℤ) + 1) CKF2351.tr CKF2351.st pdKF2351 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2351_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-37308607 : ℤ) + 1) CKF2351.tr CKF2351.st pdKF2351 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2351_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-37308607 : ℤ) + 1) CKF2351.tr CKF2351.st pdKF2351 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2351_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-37308607 : ℤ) + 1) CKF2351.tr CKF2351.st pdKF2351 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2351_5 : ∀ i, i < 1835 → AD.TbOKF (4 * (-37308607 : ℤ) + 1) CKF2351.tr CKF2351.st pdKF2351 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
