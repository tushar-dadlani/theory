/-
  TDLean.Audit.RVZFinal3 -- **route T, final assembly: `L(E_p, 1) = 0` and BSD (rank part) for `x³ + y³ = p`,
  `p = 19, 37, 127, 163, 271, 379, 397, 433`, unconditionally** (Classical, Audit only).

  Per prime: `λ(0) = 0` (`lam0F<p>`, kernel), `|Re Λ_p(1)| ≤ 1/20` (`BSDRVZU<p>.lamU<p>_le`, choice-free), so
    `RVZFinal2.LZero_cube_of_U` gives
  **`LZero_E<p>`** (`L(E_p, 1) = 0` for every entire continuation), and `BridgeBSDCubeR2An.BSD_E<p>_of_zero` gives
  **`BSD_E<p>_rank2`**. **`BSD_cube_rank2_proved`** collects the eight.
-/
import TDLean.Audit.RVZFinal2
import TDLean.Millennium.BSDRVZUAll

noncomputable section

namespace RVZFinal

open TDLean.Audit TDLean.Constructive TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDSexticFE TDLean.Audit.BridgeBSDCubeR2An TDLean.Audit.BridgeBSDCubeRank

set_option linter.style.longLine false

/-! ### `x³ + y³ = 19` (`k = -2437`) -/

theorem lam0F19 : AD.lamX (4 * (-2437) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_19, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 2437, ·)` vanishes at `1`. -/
theorem LZero_E19 : LZero (BSDSMinimal.WX (-2437)) :=
  LZero_cube_of_U isPrime_19R2 AD.h5U19 AD.hkD219 (by norm_num) lam0F19 AD.lamU19_le

/-- **BSD (rank part) for `x³ + y³ = 19`**, unconditional. -/
theorem BSD_E19_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 19) ∧ BSDAt W (Ecs 19) :=
  BSD_E19_of_zero LZero_E19

/-! ### `x³ + y³ = 37` (`k = -9241`) -/

theorem lam0F37 : AD.lamX (4 * (-9241) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_37, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 9241, ·)` vanishes at `1`. -/
theorem LZero_E37 : LZero (BSDSMinimal.WX (-9241)) :=
  LZero_cube_of_U isPrime_37R2 AD.h5U37 AD.hkD237 (by norm_num) lam0F37 AD.lamU37_le

/-- **BSD (rank part) for `x³ + y³ = 37`**, unconditional. -/
theorem BSD_E37_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 37) ∧ BSDAt W (Ecs 37) :=
  BSD_E37_of_zero LZero_E37

/-! ### `x³ + y³ = 127` (`k = -108871`) -/

theorem lam0F127 : AD.lamX (4 * (-108871) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_127, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 108871, ·)` vanishes at `1`. -/
theorem LZero_E127 : LZero (BSDSMinimal.WX (-108871)) :=
  LZero_cube_of_U isPrime_127R2 AD.h5U127 AD.hkD2127 (by norm_num) lam0F127 AD.lamU127_le

/-- **BSD (rank part) for `x³ + y³ = 127`**, unconditional. -/
theorem BSD_E127_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 127) ∧ BSDAt W (Ecs 127) :=
  BSD_E127_of_zero LZero_E127

/-! ### `x³ + y³ = 163` (`k = -179341`) -/

theorem lam0F163 : AD.lamX (4 * (-179341) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_163, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 179341, ·)` vanishes at `1`. -/
theorem LZero_E163 : LZero (BSDSMinimal.WX (-179341)) :=
  LZero_cube_of_U isPrime_163R2 AD.h5U163 AD.hkD2163 (by norm_num) lam0F163 AD.lamU163_le

/-- **BSD (rank part) for `x³ + y³ = 163`**, unconditional. -/
theorem BSD_E163_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 163) ∧ BSDAt W (Ecs 163) :=
  BSD_E163_of_zero LZero_E163

/-! ### `x³ + y³ = 271` (`k = -495727`) -/

theorem lam0F271 : AD.lamX (4 * (-495727) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_271, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 495727, ·)` vanishes at `1`. -/
theorem LZero_E271 : LZero (BSDSMinimal.WX (-495727)) :=
  LZero_cube_of_U isPrime_271R2 AD.h5U271 AD.hkD2271 (by norm_num) lam0F271 AD.lamU271_le

/-- **BSD (rank part) for `x³ + y³ = 271`**, unconditional. -/
theorem BSD_E271_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 271) ∧ BSDAt W (Ecs 271) :=
  BSD_E271_of_zero LZero_E271

/-! ### `x³ + y³ = 379` (`k = -969577`) -/

theorem lam0F379 : AD.lamX (4 * (-969577) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_379, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 969577, ·)` vanishes at `1`. -/
theorem LZero_E379 : LZero (BSDSMinimal.WX (-969577)) :=
  LZero_cube_of_U isPrime_379R2 AD.h5U379 AD.hkD2379 (by norm_num) lam0F379 AD.lamU379_le

/-- **BSD (rank part) for `x³ + y³ = 379`**, unconditional. -/
theorem BSD_E379_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 379) ∧ BSDAt W (Ecs 379) :=
  BSD_E379_of_zero LZero_E379

/-! ### `x³ + y³ = 397` (`k = -1063861`) -/

theorem lam0F397 : AD.lamX (4 * (-1063861) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_397, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 1063861, ·)` vanishes at `1`. -/
theorem LZero_E397 : LZero (BSDSMinimal.WX (-1063861)) :=
  LZero_cube_of_U isPrime_397R2 AD.h5U397 AD.hkD2397 (by norm_num) lam0F397 AD.lamU397_le

/-- **BSD (rank part) for `x³ + y³ = 397`**, unconditional. -/
theorem BSD_E397_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 397) ∧ BSDAt W (Ecs 397) :=
  BSD_E397_of_zero LZero_E397

/-! ### `x³ + y³ = 433` (`k = -1265551`) -/

theorem lam0F433 : AD.lamX (4 * (-1265551) + 1) 0 = 0 := by decide +kernel

/-- **`L(E_433, 1) = 0`**: every entire continuation of `L(y² + y = x³ − 1265551, ·)` vanishes at `1`. -/
theorem LZero_E433 : LZero (BSDSMinimal.WX (-1265551)) :=
  LZero_cube_of_U isPrime_433R2 AD.h5U433 AD.hkD2433 (by norm_num) lam0F433 AD.lamU433_le

/-- **BSD (rank part) for `x³ + y³ = 433`**, unconditional. -/
theorem BSD_E433_rank2 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs 433) ∧ BSDAt W (Ecs 433) :=
  BSD_E433_of_zero LZero_E433

/-- **BSD (rank part) at the eight rank-2 primes `p ≡ 1 (mod 9)` for `x³ + y³ = p`**, unconditional. -/
theorem BSD_cube_rank2_proved :
    ∀ p ∈ ({19, 37, 127, 163, 271, 379, 397, 433} : Finset ℕ), ∃ W, IsMinimalModel W (Ecs p) ∧ BSDAt W (Ecs p) := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BSD_E19_rank2
  · exact BSD_E37_rank2
  · exact BSD_E127_rank2
  · exact BSD_E163_rank2
  · exact BSD_E271_rank2
  · exact BSD_E379_rank2
  · exact BSD_E397_rank2
  · exact BSD_E433_rank2

end RVZFinal

/-- info: 'RVZFinal.LZero_E19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E19

/-- info: 'RVZFinal.LZero_E37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E37

/-- info: 'RVZFinal.LZero_E127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E127

/-- info: 'RVZFinal.LZero_E163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E163

/-- info: 'RVZFinal.LZero_E271' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E271

/-- info: 'RVZFinal.LZero_E379' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E379

/-- info: 'RVZFinal.LZero_E397' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E397

/-- info: 'RVZFinal.LZero_E433' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_E433

/-- info: 'RVZFinal.BSD_cube_rank2_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.BSD_cube_rank2_proved
