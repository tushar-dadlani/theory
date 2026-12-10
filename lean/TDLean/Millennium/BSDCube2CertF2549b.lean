/-
  TDLean.Millennium.BSDCube2CertF2549b -- kernel checks `hgCKF2549_0` … `htbKF2549_6` of `BSDCube2CertF2549` (generated; see `BSDCube2CertF2549`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2549a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2549_0 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 2000 0 ((CKF2549.ld + 1 : ℕ), (CKF2549.ld + 1 : ℕ), 0) = (193315243685, 193374843880, 237415407402238) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2549_1 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 2000 2000 (193315243685, 193374843880, 237415407402238) = (37370783043, 37393830648, 146204974729334) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2549_2 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 2000 4000 (37370783043, 37393830648, 146204974729334) = (7224341554, 7231026627, 154459514740006) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2549_3 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 2000 6000 (7224341554, 7231026627, 154459514740006) = (1396574848, 1398299131, 156059271200791) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2549_4 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 2000 8000 (1396574848, 1398299131, 156059271200791) = (269978708, 270396369, 156008771930730) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2549_5 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 2000 10000 (269978708, 270396369, 156008771930730) = (52190514, 52288347, 155977628845727) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12963`. -/
theorem hgCKF2549_6 : AD.goT CKF2549.rL CKF2549.rH (CKF2549.qEl * ilo17) (CKF2549.qEh * iq17) CKF2549.tr 964 12000 (52190514, 52288347, 155977628845727) = (23635551, 23684034, 155969996484582) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2549_6 : ∀ i, i < 964 → AD.TbOKF (4 * (-43857457 : ℤ) + 1) CKF2549.tr CKF2549.st pdKF2549 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
