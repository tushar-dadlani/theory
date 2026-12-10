/-
  TDLean.Millennium.BSDCube2CertF2459b -- kernel checks `hgCKF2459_0` … `htbKF2459_5` of `BSDCube2CertF2459` (generated; see `BSDCube2CertF2459`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2459a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2459_0 : AD.goT CKF2459.rL CKF2459.rH (CKF2459.qEl * ilo17) (CKF2459.qEh * iq17) CKF2459.tr 2000 0 ((CKF2459.ld + 1 : ℕ), (CKF2459.ld + 1 : ℕ), 0) = (182030077286, 182088386837, 558713469590073) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2459_1 : AD.goT CKF2459.rL CKF2459.rH (CKF2459.qEl * ilo17) (CKF2459.qEh * iq17) CKF2459.tr 2000 2000 (182030077286, 182088386837, 558713469590073) = (33134948646, 33156181011, 616845753639752) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2459_2 : AD.goT CKF2459.rL CKF2459.rH (CKF2459.qEl * ilo17) (CKF2459.qEh * iq17) CKF2459.tr 2000 4000 (33134948646, 33156181011, 616845753639752) = (6031556802, 6037355981, 615870338589567) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2459_3 : AD.goT CKF2459.rL CKF2459.rH (CKF2459.qEl * ilo17) (CKF2459.qEh * iq17) CKF2459.tr 2000 6000 (6031556802, 6037355981, 615870338589567) = (1097924271, 1099332885, 613447203345148) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2459_4 : AD.goT CKF2459.rL CKF2459.rH (CKF2459.qEl * ilo17) (CKF2459.qEh * iq17) CKF2459.tr 2000 8000 (1097924271, 1099332885, 613447203345148) = (199854762, 200176231, 613060987923947) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…10813`. -/
theorem hgCKF2459_5 : AD.goT CKF2459.rL CKF2459.rH (CKF2459.qEl * ilo17) (CKF2459.qEh * iq17) CKF2459.tr 814 10000 (199854762, 200176231, 613060987923947) = (99905977, 100080312, 613059425347813) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2459_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-40815097 : ℤ) + 1) CKF2459.tr CKF2459.st pdKF2459 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2459_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40815097 : ℤ) + 1) CKF2459.tr CKF2459.st pdKF2459 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2459_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40815097 : ℤ) + 1) CKF2459.tr CKF2459.st pdKF2459 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2459_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40815097 : ℤ) + 1) CKF2459.tr CKF2459.st pdKF2459 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2459_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-40815097 : ℤ) + 1) CKF2459.tr CKF2459.st pdKF2459 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2459_5 : ∀ i, i < 814 → AD.TbOKF (4 * (-40815097 : ℤ) + 1) CKF2459.tr CKF2459.st pdKF2459 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
