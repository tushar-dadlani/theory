/-
  TDLean.Millennium.BSDCube2CertF2819b -- kernel checks `hgCKF2819_0` … `htbKF2819_7` of `BSDCube2CertF2819` (generated; see `BSDCube2CertF2819`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2819a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2819_0 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 0 ((CKF2819.ld + 1 : ℕ), (CKF2819.ld + 1 : ℕ), 0) = (226269630540, 226333043061, 241296936309172) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2819_1 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 2000 (226269630540, 226333043061, 241296936309172) = (51197945301, 51226646784, 166523807215619) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2819_2 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 4000 (51197945301, 51226646784, 166523807215619) = (11584539687, 11594283350, 165628262785523) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2819_3 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 6000 (11584539687, 11594283350, 165628262785523) = (2621228994, 2624169947, 166278469106738) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2819_4 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 8000 (2621228994, 2624169947, 166278469106738) = (593103993, 593936887, 166446160732111) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2819_5 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 10000 (593103993, 593936887, 166446160732111) = (134200911, 134428063, 166621292398857) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCKF2819_6 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 2000 12000 (134200911, 134428063, 166621292398857) = (30365070, 30426035, 166595691637194) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…14518`. -/
theorem hgCKF2819_7 : AD.goT CKF2819.rL CKF2819.rH (CKF2819.qEl * ilo17) (CKF2819.qEh * iq17) CKF2819.tr 519 14000 (30365070, 30426035, 166595691637194) = (20648825, 20692214, 166582851879421) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2819_7 : ∀ i, i < 519 → AD.TbOKF (4 * (-53640637 : ℤ) + 1) CKF2819.tr CKF2819.st pdKF2819 (14000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
