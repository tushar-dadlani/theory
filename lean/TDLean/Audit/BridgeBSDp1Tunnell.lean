/-
  TDLean.Audit.BridgeBSDp1Tunnell -- **BSD (rank part) for `E_p : y² = x³ − p²x` at every prime
  `p ≡ 1 (mod 8)` with `(−4)^{(p−1)/8} ≢ 1 (mod p)` and `p ≠ x² + 32y²`, conditional only on
  Tunnell's identity** (classical bridge).

  * **`BSD_Ep1_of_Tunnell`**: `∀ p, IsPrime p → p % 8 = 1 → P1.Zhao p → (∀ x y, p ≠ x² + 32y²) →
    TunO.Tunnell p → ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`.
    Inputs: `S_p ≠ 0` from Tunnell's identity and the sign-orbit count (`TunO.S_ne_of_Tunnell`,
    choice-free: `c(p) ≡ 4 (mod 8)`, so `v₂(S_p) = 4`), and `BridgeBSDp1Final.BSD_Ep1_of_S` (rank `0`
    by the second descent under `Zhao p`, `Λ_p(1)` apart from `0`, minimal model).
  * `BSD_Ep1_of_predS`: the same for `p < 2⁶⁴` with Tunnell's identity as `K41.S p = Th3h.predS p`.
  * `S_ne_of_Tunnell'`: the analytic half alone (`S_p ≠ 0`, needs no `Zhao p`), choice-free.

  The hypothesis `TunO.Tunnell p` is `K41.S p = TunO.predST p`, i.e. for `p ≡ 1 (mod 8)`
  `S_p = c(p)²` with `c(p) = (2·#{x² + 2y² + 32z² = p} − #{x² + 2y² + 8z² = p})/2` (counts over `ℤ³`):
  Tunnell's theorem (1983, via Waldspurger) in the Birch-sum normalisation (`Millennium/BSDp1Tunnell`).
  It is assumed, not proved and not an axiom.

  The two quartic hypotheses `Zhao p` and `p ≠ x² + 32y²` are equivalent by Barrucand–Cohn (1969);
  that equivalence is not formalised here, so both are kept.
-/
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Millennium.BSDp1TunnellSqrt

namespace TDLean.Audit.BridgeBSDp1Tunnell

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDp1Final
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **BSD (rank part) for `y² = x³ − p²x`, uniformly over the primes `p ≡ 1 (mod 8)` with
`(−4)^{(p−1)/8} ≢ 1 (mod p)` and `p ≠ x² + 32y²`, from Tunnell's identity alone.** -/
theorem BSD_Ep1_of_Tunnell (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hT : TunO.Tunnell p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 hQ (TunO.S_ne_of_Tunnell hp h8 hT hne)

/-- `S_p ≠ 0` from Tunnell's identity (`p ≡ 1 mod 8` prime, `p ≠ x² + 32y²`). -/
theorem S_ne_of_Tunnell' (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hT : TunO.Tunnell p) : K41.S p ≠ (0, 0) :=
  TunO.S_ne_of_Tunnell hp h8 hT hne

/-- The same with Tunnell's identity in the original form `K41.S p = Th3h.predS p` of `BSDTheta3h1`
(square-root-based counts, exact below `2⁶⁴`). -/
theorem BSD_Ep1_of_predS (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 2 ^ 64) (hQ : P1.Zhao p)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hT : K41.S p = Th3h.predS p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_Tunnell p hp h8 hQ hne (TunO.Tunnell_of_predS hlt hT)

end TDLean.Audit.BridgeBSDp1Tunnell

/-- info: 'TDLean.Audit.BridgeBSDp1Tunnell.BSD_Ep1_of_Tunnell' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Tunnell.BSD_Ep1_of_Tunnell

/-- info: 'TDLean.Audit.BridgeBSDp1Tunnell.S_ne_of_Tunnell'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Tunnell.S_ne_of_Tunnell'

/-- info: 'TDLean.Audit.BridgeBSDp1Tunnell.BSD_Ep1_of_predS' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Tunnell.BSD_Ep1_of_predS
