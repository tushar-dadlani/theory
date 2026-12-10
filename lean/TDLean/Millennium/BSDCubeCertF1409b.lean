/-
  TDLean.Millennium.BSDCubeCertF1409b -- kernel checks `hgCF1409_0` … `htbF1409_6` of `BSDCubeCertF1409` (generated; see `BSDCubeCertF1409`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1409a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1409_0 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 2000 0 ((CF1409.ld + 1 : ℕ), (CF1409.ld + 1 : ℕ), 0) = (179689951628, 179747871747, 72444195707389) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1409_1 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 2000 2000 (179689951628, 179747871747, 72444195707389) = (32288478319, 32309297793, 78174049451246) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1409_2 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 2000 4000 (32288478319, 32309297793, 78174049451246) = (5801914647, 5807527988, 88481928674094) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1409_3 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 2000 6000 (5801914647, 5807527988, 88481928674094) = (1042545293, 1043891264, 90053129784634) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1409_4 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 2000 8000 (1042545293, 1043891264, 90053129784634) = (187334438, 187637723, 90285255361361) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1409_5 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 2000 10000 (187334438, 187637723, 90285255361361) = (33661642, 33727963, 90272702070311) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…12947`. -/
theorem hgCF1409_6 : AD.goT CF1409.rL CF1409.rH (CF1409.qEl * ilo17) (CF1409.qEh * iq17) CF1409.tr 948 12000 (33661642, 33727963, 90272702070311) = (14920055, 14952362, 90276792443637) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1409_6 : ∀ i, i < 948 → AD.TbOKF (4 * (-13400647 : ℤ) + 1) CF1409.tr CF1409.st pdF1409 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
