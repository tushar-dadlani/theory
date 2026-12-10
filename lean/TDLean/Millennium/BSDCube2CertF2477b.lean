/-
  TDLean.Millennium.BSDCube2CertF2477b -- kernel checks `hgCKF2477_0` … `htbKF2477_6` of `BSDCube2CertF2477` (generated; see `BSDCube2CertF2477`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2477a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2477_0 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 2000 0 ((CKF2477.ld + 1 : ℕ), (CKF2477.ld + 1 : ℕ), 0) = (184298078340, 184356375966, 108150410556822) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2477_1 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 2000 2000 (184298078340, 184356375966, 108150410556822) = (33965781281, 33987273757, 158209554991889) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2477_2 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 2000 4000 (33965781281, 33987273757, 158209554991889) = (6259827761, 6265771089, 152253992288737) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2477_3 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 2000 6000 (6259827761, 6265771089, 152253992288737) = (1153673740, 1155135331, 153104416008789) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2477_4 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 2000 8000 (1153673740, 1155135331, 153104416008789) = (212619382, 212957052, 152992091062977) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2477_5 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 2000 10000 (212619382, 212957052, 152992091062977) = (39184855, 39260472, 152985784269710) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12552`. -/
theorem hgCKF2477_6 : AD.goT CKF2477.rL CKF2477.rH (CKF2477.qEl * ilo17) (CKF2477.qEh * iq17) CKF2477.tr 553 12000 (39184855, 39260472, 152985784269710) = (24548840, 24598802, 152985254925979) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2477_6 : ∀ i, i < 553 → AD.TbOKF (4 * (-41414821 : ℤ) + 1) CKF2477.tr CKF2477.st pdKF2477 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
