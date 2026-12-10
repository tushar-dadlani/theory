/-
  TDLean.Millennium.BSDCube2CertF2531b -- kernel checks `hgCKF2531_0` … `htbKF2531_5` of `BSDCube2CertF2531` (generated; see `BSDCube2CertF2531`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2531a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2531_0 : AD.goT CKF2531.rL CKF2531.rH (CKF2531.qEl * ilo17) (CKF2531.qEh * iq17) CKF2531.tr 2000 0 ((CKF2531.ld + 1 : ℕ), (CKF2531.ld + 1 : ℕ), 0) = (191068998057, 191128671237, 603357210030509) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2531_1 : AD.goT CKF2531.rL CKF2531.rH (CKF2531.qEl * ilo17) (CKF2531.qEh * iq17) CKF2531.tr 2000 2000 (191068998057, 191128671237, 603357210030509) = (36507361623, 36530169357, 641324228817646) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2531_2 : AD.goT CKF2531.rL CKF2531.rH (CKF2531.qEl * ilo17) (CKF2531.qEh * iq17) CKF2531.tr 2000 4000 (36507361623, 36530169357, 641324228817646) = (6975424547, 6981963192, 628119378771774) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2531_3 : AD.goT CKF2531.rL CKF2531.rH (CKF2531.qEl * ilo17) (CKF2531.qEh * iq17) CKF2531.tr 2000 6000 (6975424547, 6981963192, 628119378771774) = (1332786895, 1334453829, 624976171453251) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2531_4 : AD.goT CKF2531.rL CKF2531.rH (CKF2531.qEl * ilo17) (CKF2531.qEh * iq17) CKF2531.tr 2000 8000 (1332786895, 1334453829, 624976171453251) = (254653773, 255052876, 624742323382831) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11177`. -/
theorem hgCKF2531_5 : AD.goT CKF2531.rL CKF2531.rH (CKF2531.qEl * ilo17) (CKF2531.qEh * iq17) CKF2531.tr 1178 10000 (254653773, 255052876, 624742323382831) = (96065932, 96234952, 624791153604719) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2531_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-43240237 : ℤ) + 1) CKF2531.tr CKF2531.st pdKF2531 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2531_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43240237 : ℤ) + 1) CKF2531.tr CKF2531.st pdKF2531 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2531_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43240237 : ℤ) + 1) CKF2531.tr CKF2531.st pdKF2531 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2531_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43240237 : ℤ) + 1) CKF2531.tr CKF2531.st pdKF2531 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2531_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-43240237 : ℤ) + 1) CKF2531.tr CKF2531.st pdKF2531 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2531_5 : ∀ i, i < 1178 → AD.TbOKF (4 * (-43240237 : ℤ) + 1) CKF2531.tr CKF2531.st pdKF2531 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
