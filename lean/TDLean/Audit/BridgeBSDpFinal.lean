/-
  TDLean.Audit.BridgeBSDpFinal -- **BSD (rank part) for `E_p : y² = x³ − p²x` at every prime
  `p ≡ 3 (mod 8)`** (classical).

  * **`BSD_Ep_of_S`**: `∀ p, IsPrime p → p % 8 = 3 → K41.S p ≠ (0, 0) →
    ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`. The inputs: the root number `rootNP p = 1`
    (`MCx.rootNP_mod8`), `Λ_p(1)` apart from `0` from Birch's formula (`MCx.LamP_one_apart`), the
    classical bridge `BridgeBSDpL.BSDAt_Wp_of_apart` (order of vanishing `0`), the minimal model
    `Wp_minimal` and `rank (Ep p)(ℚ) = 0` (`Ep_rank`, Genocchi's descent).
  * **`BSD_Ep`**: `∀ p, IsPrime p → p % 8 = 3 → ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`,
    unconditionally, with `S_p ≠ 0` from `KM8.S_p_ne` (choice-free, `S_p ≡ 4i mod 8`).
  * `BSD_Ep_3`, `BSD_Ep_11`: sanity instances.

  The kernel cross-check `S_p ≠ 0` for every prime `p ≡ 3 (mod 8)` below 1000, independent of
  `S_p_ne`, is `BridgeBSDpCheck`.
-/
import TDLean.Audit.BridgeBSDpL
import TDLean.Millennium.BSDpMod8

namespace TDLean.Audit.BridgeBSDpFinal

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDpL
open TDLean.Factor.EuclidLoop (IsPrime)

theorem three_le_of_mod8 {p : ℕ} (h8 : p % 8 = 3) : 3 ≤ p := by omega

theorem rootNP_eq_one {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) : MCx.rootNP p = 1 := by
  rw [MCx.rootNP_mod8 hp (three_le_of_mod8 h8), if_pos (Or.inr h8)]

/-- **BSD (rank part) for `y² = x³ − p²x`, uniformly over the primes `p ≡ 3 (mod 8)` with
`S_p ≠ 0`.** -/
theorem BSD_Ep_of_S (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 3) (hS : K41.S p ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  ⟨CF.Wp p, Wp_minimal hp (by omega),
    BSDAt_Wp_of_apart hp (three_le_of_mod8 h8) (Ep_rank hp h8)
      (MCx.LamP_one_apart hp (three_le_of_mod8 h8) (rootNP_eq_one hp h8) hS)⟩

/-- **The Birch and Swinnerton-Dyer conjecture (rank part, the Clay statement) holds for
`y² = x³ − p²x` at every prime `p ≡ 3 (mod 8)`.** -/
theorem BSD_Ep (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 3) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep_of_S p hp h8 (KM8.S_p_ne p hp h8)

theorem isPrime_11 : IsPrime 11 := Nat.prime_def.mp (by decide)

theorem BSD_Ep_3 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 3) ∧ BSDAt W (Ep 3) :=
  BSD_Ep 3 MCx.isPrime3P (by decide)

theorem BSD_Ep_11 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 11) ∧ BSDAt W (Ep 11) :=
  BSD_Ep 11 isPrime_11 (by decide)

end TDLean.Audit.BridgeBSDpFinal

/-- info: 'TDLean.Millennium.BSD.KM8.S_p_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.S_p_ne

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep_of_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep_of_S

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep_11' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep_11
