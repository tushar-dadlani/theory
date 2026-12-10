/-
  TDLean.Millennium.BSDCubeCertF1697b -- kernel checks `hgCF1697_0` … `htbF1697_6` of `BSDCubeCertF1697` (generated; see `BSDCubeCertF1697`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertF1697a

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The head pass, terms `0…1999`. -/
theorem hgCF1697_0 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 2000 0 ((CF1697.ld + 1 : ℕ), (CF1697.ld + 1 : ℕ), 0) = (240457555665, 240522053942, 490515989205916) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `2000…3999`. -/
theorem hgCF1697_1 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 2000 2000 (240457555665, 240522053942, 490515989205916) = (57819835688, 57850858836, 421489310268971) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `4000…5999`. -/
theorem hgCF1697_2 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 2000 4000 (57819835688, 57850858836, 421489310268971) = (13903215861, 13914407889, 415938735926845) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `6000…7999`. -/
theorem hgCF1697_3 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 2000 6000 (13903215861, 13914407889, 415938735926845) = (3343132773, 3346722489, 412289034339859) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `8000…9999`. -/
theorem hgCF1697_4 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 2000 8000 (3343132773, 3346722489, 412289034339859) = (803881004, 804961104, 413588912459669) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `10000…11999`. -/
theorem hgCF1697_5 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 2000 10000 (803881004, 804961104, 413588912459669) = (193298735, 193611438, 413711570720849) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The head pass, terms `12000…13979`. -/
theorem hgCF1697_6 : AD.goT CF1697.rL CF1697.rH (CF1697.qEl * ilo17) (CF1697.qEh * iq17) CF1697.tr 1980 12000 (193298735, 193611438, 413711570720849) = (47146799, 47236665, 413683485138177) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_0 : ∀ m, m < 2000 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_1 : ∀ i, i < 2000 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_2 : ∀ i, i < 2000 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_3 : ∀ i, i < 2000 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_4 : ∀ i, i < 2000 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_5 : ∀ i, i < 2000 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbF1697_6 : ∀ i, i < 1980 → AD.TbOKF (4 * (-19438711 : ℤ) + 1) CF1697.tr CF1697.st pdF1697 (12000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
