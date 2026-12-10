/-
  TDLean.Millennium.BSDCube2CertF2909b -- kernel checks `hgCKF2909_0` … `htbKF2909_5` of `BSDCube2CertF2909` (generated; see `BSDCube2CertF2909`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2909a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2909_0 : AD.goT CKF2909.rL CKF2909.rH (CKF2909.qEl * ilo17) (CKF2909.qEh * iq17) CKF2909.tr 2000 0 ((CKF2909.ld + 1 : ℕ), (CKF2909.ld + 1 : ℕ), 0) = (236915838187, 236979861236, 4409097797528659) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2909_1 : AD.goT CKF2909.rL CKF2909.rH (CKF2909.qEl * ilo17) (CKF2909.qEh * iq17) CKF2909.tr 2000 2000 (236915838187, 236979861236, 4409097797528659) = (56129113973, 56159455044, 4258091496571637) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2909_2 : AD.goT CKF2909.rL CKF2909.rH (CKF2909.qEl * ilo17) (CKF2909.qEh * iq17) CKF2909.tr 2000 4000 (56129113973, 56159455044, 4258091496571637) = (13297875568, 13308660360, 4298101080604218) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2909_3 : AD.goT CKF2909.rL CKF2909.rH (CKF2909.qEl * ilo17) (CKF2909.qEh * iq17) CKF2909.tr 2000 6000 (13297875568, 13308660360, 4298101080604218) = (3150476809, 3153885008, 4293954737005904) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2909_4 : AD.goT CKF2909.rL CKF2909.rH (CKF2909.qEl * ilo17) (CKF2909.qEh * iq17) CKF2909.tr 2000 8000 (3150476809, 3153885008, 4293954737005904) = (746397318, 747407757, 4294467879776298) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…10555`. -/
theorem hgCKF2909_5 : AD.goT CKF2909.rL CKF2909.rH (CKF2909.qEl * ilo17) (CKF2909.qEh * iq17) CKF2909.tr 556 10000 (746397318, 747407757, 4294467879776298) = (500157781, 500872967, 4294676746296247) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2909_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-57120397 : ℤ) + 1) CKF2909.tr CKF2909.st pdKF2909 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2909_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57120397 : ℤ) + 1) CKF2909.tr CKF2909.st pdKF2909 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2909_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57120397 : ℤ) + 1) CKF2909.tr CKF2909.st pdKF2909 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2909_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57120397 : ℤ) + 1) CKF2909.tr CKF2909.st pdKF2909 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2909_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-57120397 : ℤ) + 1) CKF2909.tr CKF2909.st pdKF2909 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2909_5 : ∀ i, i < 556 → AD.TbOKF (4 * (-57120397 : ℤ) + 1) CKF2909.tr CKF2909.st pdKF2909 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
