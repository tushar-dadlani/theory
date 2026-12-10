/-
  TDLean.Millennium.BSDCube2CertF2621b -- kernel checks `hgCKF2621_0` … `htbKF2621_4` of `BSDCube2CertF2621` (generated; see `BSDCube2CertF2621`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2621a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2621_0 : AD.goT CKF2621.rL CKF2621.rH (CKF2621.qEl * ilo17) (CKF2621.qEh * iq17) CKF2621.tr 2000 0 ((CKF2621.ld + 1 : ℕ), (CKF2621.ld + 1 : ℕ), 0) = (202243176682, 202303908252, 2599270956904503) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2621_1 : AD.goT CKF2621.rL CKF2621.rH (CKF2621.qEl * ilo17) (CKF2621.qEh * iq17) CKF2621.tr 2000 2000 (202243176682, 202303908252, 2599270956904503) = (40902302117, 40926871693, 2542529622968331) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2621_2 : AD.goT CKF2621.rL CKF2621.rH (CKF2621.qEl * ilo17) (CKF2621.qEh * iq17) CKF2621.tr 2000 4000 (40902302117, 40926871693, 2542529622968331) = (8272211028, 8279666569, 2563113340703226) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2621_3 : AD.goT CKF2621.rL CKF2621.rH (CKF2621.qEl * ilo17) (CKF2621.qEh * iq17) CKF2621.tr 2000 6000 (8272211028, 8279666569, 2563113340703226) = (1672997743, 1675009410, 2563129311204325) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9895`. -/
theorem hgCKF2621_4 : AD.goT CKF2621.rL CKF2621.rH (CKF2621.qEl * ilo17) (CKF2621.qEh * iq17) CKF2621.tr 1896 8000 (1672997743, 1675009410, 2563129311204325) = (367674254, 368222114, 2563576274140131) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2621_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-46370077 : ℤ) + 1) CKF2621.tr CKF2621.st pdKF2621 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2621_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-46370077 : ℤ) + 1) CKF2621.tr CKF2621.st pdKF2621 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2621_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-46370077 : ℤ) + 1) CKF2621.tr CKF2621.st pdKF2621 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2621_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-46370077 : ℤ) + 1) CKF2621.tr CKF2621.st pdKF2621 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2621_4 : ∀ i, i < 1896 → AD.TbOKF (4 * (-46370077 : ℤ) + 1) CKF2621.tr CKF2621.st pdKF2621 (8000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
