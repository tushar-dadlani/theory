/-
  TDLean.Millennium.BSDCube2CertF2963b -- kernel checks `hgCKF2963_0` … `htbKF2963_7` of `BSDCube2CertF2963` (generated; see `BSDCube2CertF2963`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube2CertF2963a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCKF2963_0 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 0 ((CKF2963.ld + 1 : ℕ), (CKF2963.ld + 1 : ℕ), 0) = (243214964548, 243280202094, 187586180139760) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCKF2963_1 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 2000 (243214964548, 243280202094, 187586180139760) = (59153518576, 59185257139, 176776971445021) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCKF2963_2 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 4000 (59153518576, 59185257139, 176776971445021) = (14387020421, 14398601817, 170664365198141) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCKF2963_3 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 6000 (14387020421, 14398601817, 170664365198141) = (3499138138, 3502895295, 172522369811143) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCKF2963_4 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 8000 (3499138138, 3502895295, 172522369811143) = (851042204, 852185608, 171929308993342) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCKF2963_5 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 10000 (851042204, 852185608, 171929308993342) = (206985675, 207320423, 171954454367156) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13999`. -/
theorem hgCKF2963_6 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 2000 12000 (206985675, 207320423, 171954454367156) = (50341479, 50437490, 171952478648343) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `14000…15356`. -/
theorem hgCKF2963_7 : AD.goT CKF2963.rL CKF2963.rH (CKF2963.qEl * ilo17) (CKF2963.qEh * iq17) CKF2963.tr 1357 14000 (50341479, 50437490, 171952478648343) = (19289023, 19330210, 171947421753440) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_6 : ∀ i, i < 2000 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbKF2963_7 : ∀ i, i < 1357 → AD.TbOKF (4 * (-59260741 : ℤ) + 1) CKF2963.tr CKF2963.st pdKF2963 (14000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
