/-
  TDLean.Millennium.BSDCube2CertF2423b -- kernel checks `hgCKF2423_0` … `htbKF2423_6` of `BSDCube2CertF2423` (generated; see `BSDCube2CertF2423`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2423a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2423_0 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 2000 0 ((CKF2423.ld + 1 : ℕ), (CKF2423.ld + 1 : ℕ), 0) = (177480762675, 177538326467, 196510359012949) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2423_1 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 2000 2000 (177480762675, 177538326467, 196510359012949) = (31499420728, 31519857768, 144963836892675) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2423_2 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 2000 4000 (31499420728, 31519857768, 144963836892675) = (5590540762, 5595983241, 152225489634664) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2423_3 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 2000 6000 (5590540762, 5595983241, 152225489634664) = (992212958, 993501967, 151110080915338) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2423_4 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 2000 8000 (992212958, 993501967, 151110080915338) = (176098239, 176385161, 150962926824887) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2423_5 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 2000 10000 (176098239, 176385161, 150962926824887) = (31253571, 31315600, 150931117930561) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12243`. -/
theorem hgCKF2423_6 : AD.goT CKF2423.rL CKF2423.rH (CKF2423.qEl * ilo17) (CKF2423.qEh * iq17) CKF2423.tr 244 12000 (31253571, 31315600, 150931117930561) = (25310126, 25361576, 150930173188289) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2423_6 : ∀ i, i < 244 → AD.TbOKF (4 * (-39628771 : ℤ) + 1) CKF2423.tr CKF2423.st pdKF2423 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
