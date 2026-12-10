/-
  TDLean.Millennium.BSDCube2CertF2729b -- kernel checks `hgCKF2729_0` … `htbKF2729_6` of `BSDCube2CertF2729` (generated; see `BSDCube2CertF2729`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2729a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2729_0 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 2000 0 ((CKF2729.ld + 1 : ℕ), (CKF2729.ld + 1 : ℕ), 0) = (215448164422, 215510702447, 517415855548825) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2729_1 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 2000 2000 (215448164422, 215510702447, 517415855548825) = (46417911154, 46444863276, 677516787858604) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2729_2 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 2000 4000 (46417911154, 46444863276, 677516787858604) = (10000653266, 10009365600, 659465334835184) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2729_3 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 2000 6000 (10000653266, 10009365600, 659465334835184) = (2154621885, 2157125922, 658055480473893) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2729_4 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 2000 8000 (2154621885, 2157125922, 658055480473893) = (464208816, 464884230, 657302985056566) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2729_5 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 2000 10000 (464208816, 464884230, 657302985056566) = (100012421, 100188050, 657255164329022) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12182`. -/
theorem hgCKF2729_6 : AD.goT CKF2729.rL CKF2729.rH (CKF2729.qEl * ilo17) (CKF2729.qEh * iq17) CKF2729.tr 183 12000 (100012421, 100188050, 657255164329022) = (86906926, 87062023, 657263228972799) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2729_6 : ∀ i, i < 183 → AD.TbOKF (4 * (-50270227 : ℤ) + 1) CKF2729.tr CKF2729.st pdKF2729 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
