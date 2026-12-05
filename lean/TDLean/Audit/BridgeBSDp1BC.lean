/-
  TDLean.Audit.BridgeBSDp1BC -- **BSD (rank part) for `E_p : y² = x³ − p²x`, `p ≡ 1 (mod 8)`, with
  a single form of the quartic condition** (classical bridge).

  The uniform Barrucand–Cohn criterion `BC.zhao_iff` (choice-free, `Millennium/BSDp1BC`):
  `P1.Zhao p ↔ ∀ x y : ℕ, p ≠ x² + 32y²` for every prime `p ≡ 1 (mod 8)`, removes the redundant
  hypothesis from the bridges:

  * `rank_Ep1_ne`: rank `0` (second descent) from `p ≠ x² + 32y²`;
  * `BSD_Ep1_of_S_ne`: `BridgeBSDp1Final.BSD_Ep1_of_S` from `p ≠ x² + 32y²` and `S_p ≠ 0`;
  * `BSD_Ep1_of_C1_ne`: `BridgeBSDp1Final.BSD_Ep1_of_C1` from `p ≠ x² + 32y²`;
  * **`BSD_Ep1_of_Tunnell_ne`**, **`BSD_Ep1_of_Tunnell_Q`**: `BridgeBSDp1Tunnell.BSD_Ep1_of_Tunnell`
    with only `p ≠ x² + 32y²`, resp. only `Zhao p`; the remaining hypothesis is Tunnell's identity;
  * `BSD_Ep1_of_predS_ne`, `BSD_Ep1_of_predS_Q`: the same with Tunnell's identity in the
    `Th3h.predS` form (`p < 2⁶⁴`).
-/
import TDLean.Audit.BridgeBSDp1Tunnell
import TDLean.Millennium.BSDp1BCCurve

namespace TDLean.Audit.BridgeBSDp1BC

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDp1Rank TDLean.Audit.BridgeBSDp1Final TDLean.Audit.BridgeBSDp1Tunnell
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **Rank `0` for `y² = x³ − p²x`, `p ≡ 1 (mod 8)` prime, `p ≠ x² + 32y²`.** -/
theorem rank_Ep1_ne {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧
      Module.rank ℤ (Ep p).toAffine.Point = 0 :=
  rank_Ep1 hp h8 (BC.zhao_of_ne hp h8 hne)

/-- **BSD for `y² = x³ − p²x`, `p ≡ 1 (mod 8)` prime, `p ≠ x² + 32y²`, given `S_p ≠ 0`.** -/
theorem BSD_Ep1_of_S_ne (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hS : K41.S p ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 (BC.zhao_of_ne hp h8 hne) hS

/-- **BSD for `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`, from C1 and `h(−4p) ≡ 4 (8)`.** -/
theorem BSD_Ep1_of_C1_ne (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hC : V2.C1 p)
    (hBC : TDLean.Millennium.ClassNo.classNo (4 * p) % 8 = 4) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_C1 p hp h8 (BC.zhao_of_ne hp h8 hne) hC hBC

/-- **BSD (rank part) for `y² = x³ − p²x`, uniformly over the primes `p ≡ 1 (mod 8)` with
`p ≠ x² + 32y²`, from Tunnell's identity alone.** -/
theorem BSD_Ep1_of_Tunnell_ne (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hT : TunO.Tunnell p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_Tunnell p hp h8 (BC.zhao_of_ne hp h8 hne) hne hT

/-- **BSD (rank part) for `y² = x³ − p²x`, uniformly over the primes `p ≡ 1 (mod 8)` with
`(−4)^{(p−1)/8} ≢ 1 (mod p)`, from Tunnell's identity alone.** -/
theorem BSD_Ep1_of_Tunnell_Q (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (hT : TunO.Tunnell p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_Tunnell p hp h8 hQ (BC.ne_of_zhao hp h8 hQ) hT

/-- `BSD_Ep1_of_Tunnell_ne` with Tunnell's identity as `K41.S p = Th3h.predS p` (`p < 2⁶⁴`). -/
theorem BSD_Ep1_of_predS_ne (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 2 ^ 64)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hT : K41.S p = Th3h.predS p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_predS p hp h8 hlt (BC.zhao_of_ne hp h8 hne) hne hT

/-- `BSD_Ep1_of_Tunnell_Q` with Tunnell's identity as `K41.S p = Th3h.predS p` (`p < 2⁶⁴`). -/
theorem BSD_Ep1_of_predS_Q (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 2 ^ 64)
    (hQ : P1.Zhao p) (hT : K41.S p = Th3h.predS p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_predS p hp h8 hlt hQ (BC.ne_of_zhao hp h8 hQ) hT

/-- `S_p ≠ 0` from Tunnell's identity and `Zhao p` (choice-free). -/
theorem S_ne_of_Tunnell_Q (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (hT : TunO.Tunnell p) : K41.S p ≠ (0, 0) :=
  TunO.S_ne_of_Tunnell hp h8 hT (BC.ne_of_zhao hp h8 hQ)

end TDLean.Audit.BridgeBSDp1BC

/-- info: 'TDLean.Audit.BridgeBSDp1BC.rank_Ep1_ne' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.rank_Ep1_ne

/-- info: 'TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_S_ne' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_S_ne

/-- info: 'TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_C1_ne' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_C1_ne

/-- info: 'TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_Tunnell_ne' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_Tunnell_ne

/-- info: 'TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_Tunnell_Q' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_Tunnell_Q

/-- info: 'TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_predS_ne' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_predS_ne

/-- info: 'TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_predS_Q' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.BSD_Ep1_of_predS_Q

/-- info: 'TDLean.Audit.BridgeBSDp1BC.S_ne_of_Tunnell_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1BC.S_ne_of_Tunnell_Q
