/-
  TDLean.Millennium.BSDCube2CertF2333b -- kernel checks `hgCKF2333_0` … `htbKF2333_5` of `BSDCube2CertF2333` (generated; see `BSDCube2CertF2333`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2333a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2333_0 : AD.goT CKF2333.rL CKF2333.rH (CKF2333.qEl * ilo17) (CKF2333.qEh * iq17) CKF2333.tr 2000 0 ((CKF2333.ld + 1 : ℕ), (CKF2333.ld + 1 : ℕ), 0) = (166029832075, 166085346050, 140092550730812) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2333_1 : AD.goT CKF2333.rL CKF2333.rH (CKF2333.qEl * ilo17) (CKF2333.qEh * iq17) CKF2333.tr 2000 2000 (166029832075, 166085346050, 140092550730812) = (27565904753, 27584342559, 143848985911751) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2333_2 : AD.goT CKF2333.rL CKF2333.rH (CKF2333.qEl * ilo17) (CKF2333.qEh * iq17) CKF2333.tr 2000 4000 (27565904753, 27584342559, 143848985911751) = (4576762094, 4581355531, 147033680810118) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2333_3 : AD.goT CKF2333.rL CKF2333.rH (CKF2333.qEl * ilo17) (CKF2333.qEh * iq17) CKF2333.tr 2000 6000 (4576762094, 4581355531, 147033680810118) = (759878576, 760896484, 146961153553655) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2333_4 : AD.goT CKF2333.rL CKF2333.rH (CKF2333.qEl * ilo17) (CKF2333.qEh * iq17) CKF2333.tr 2000 8000 (759878576, 760896484, 146961153553655) = (126162039, 126374220, 146993596376993) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11733`. -/
theorem hgCKF2333_5 : AD.goT CKF2333.rL CKF2333.rH (CKF2333.qEl * ilo17) (CKF2333.qEh * iq17) CKF2333.tr 1734 10000 (126162039, 126374220, 146993596376993) = (26596397, 26649739, 146991311661814) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2333_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-36739501 : ℤ) + 1) CKF2333.tr CKF2333.st pdKF2333 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2333_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-36739501 : ℤ) + 1) CKF2333.tr CKF2333.st pdKF2333 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2333_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-36739501 : ℤ) + 1) CKF2333.tr CKF2333.st pdKF2333 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2333_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-36739501 : ℤ) + 1) CKF2333.tr CKF2333.st pdKF2333 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2333_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-36739501 : ℤ) + 1) CKF2333.tr CKF2333.st pdKF2333 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2333_5 : ∀ i, i < 1734 → AD.TbOKF (4 * (-36739501 : ℤ) + 1) CKF2333.tr CKF2333.st pdKF2333 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
