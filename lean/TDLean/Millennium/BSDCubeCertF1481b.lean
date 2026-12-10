/-
  TDLean.Millennium.BSDCubeCertF1481b -- kernel checks `hgCF1481_0` … `htbF1481_5` of `BSDCubeCertF1481` (generated; see `BSDCubeCertF1481`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1481a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1481_0 : AD.goT CF1481.rL CF1481.rH (CF1481.qEl * ilo17) (CF1481.qEh * iq17) CF1481.tr 2000 0 ((CF1481.ld + 1 : ℕ), (CF1481.ld + 1 : ℕ), 0) = (195328494102, 195388323592, 420924981582976) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1481_1 : AD.goT CF1481.rL CF1481.rH (CF1481.qEl * ilo17) (CF1481.qEh * iq17) CF1481.tr 2000 2000 (195328494102, 195388323592, 420924981582976) = (38153220200, 38176597401, 400496524367747) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1481_2 : AD.goT CF1481.rL CF1481.rH (CF1481.qEl * ilo17) (CF1481.qEh * iq17) CF1481.tr 2000 4000 (38153220200, 38176597401, 400496524367747) = (7452410574, 7459261844, 379165364617370) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1481_3 : AD.goT CF1481.rL CF1481.rH (CF1481.qEl * ilo17) (CF1481.qEh * iq17) CF1481.tr 2000 6000 (7452410574, 7459261844, 379165364617370) = (1455667644, 1457453162, 377985515829056) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1481_4 : AD.goT CF1481.rL CF1481.rH (CF1481.qEl * ilo17) (CF1481.qEh * iq17) CF1481.tr 2000 8000 (1455667644, 1457453162, 377985515829056) = (284332874, 284769822, 377814489563932) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11977`. -/
theorem hgCF1481_5 : AD.goT CF1481.rL CF1481.rH (CF1481.qEl * ilo17) (CF1481.qEh * iq17) CF1481.tr 1978 10000 (284332874, 284769822, 377814489563932) = (56544502, 56649545, 377859387139660) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1481_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-14805187 : ℤ) + 1) CF1481.tr CF1481.st pdF1481 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1481_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-14805187 : ℤ) + 1) CF1481.tr CF1481.st pdF1481 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1481_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-14805187 : ℤ) + 1) CF1481.tr CF1481.st pdF1481 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1481_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-14805187 : ℤ) + 1) CF1481.tr CF1481.st pdF1481 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1481_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-14805187 : ℤ) + 1) CF1481.tr CF1481.st pdF1481 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1481_5 : ∀ i, i < 1978 → AD.TbOKF (4 * (-14805187 : ℤ) + 1) CF1481.tr CF1481.st pdF1481 (10000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
