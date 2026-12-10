/-
  TDLean.Millennium.BSDCubeCertF1499b -- kernel checks `hgCF1499_0` … `htbF1499_6` of `BSDCubeCertF1499` (generated; see `BSDCubeCertF1499`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1499a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1499_0 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 2000 0 ((CF1499.ld + 1 : ℕ), (CF1499.ld + 1 : ℕ), 0) = (199196671579, 199256887616, 347137311066521) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1499_1 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 2000 2000 (199196671579, 199256887616, 347137311066521) = (39679313583, 39703307652, 400145032741098) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1499_2 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 2000 4000 (39679313583, 39703307652, 400145032741098) = (7903986723, 7911157997, 383645052472401) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1499_3 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 2000 6000 (7903986723, 7911157997, 383645052472401) = (1574447352, 1576353205, 380544624091211) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1499_4 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 2000 8000 (1574447352, 1576353205, 380544624091211) = (313624175, 314099735, 381141399941110) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1499_5 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 2000 10000 (313624175, 314099735, 381141399941110) = (62472397, 62587035, 381251367886181) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12141`. -/
theorem hgCF1499_6 : AD.goT CF1499.rL CF1499.rH (CF1499.qEl * ilo17) (CF1499.qEh * iq17) CF1499.tr 142 12000 (62472397, 62587035, 381251367886181) = (55710451, 55814013, 381249843589556) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1499_6 : ∀ i, i < 142 → AD.TbOKF (4 * (-15167257 : ℤ) + 1) CF1499.tr CF1499.st pdF1499 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
