/-
  TDLean.Audit.BridgeBSDp1Place -- **BSD (rank part) for `E_p : y² = x³ − p²x` at every prime
  `p ≡ 1 (mod 8)` with `p ≠ x² + 32y²`, conditional only on the place at 2 (`HeckeC3Place.PlaceAt2`)**
  (classical bridge).

  * **`BSD_Ep1_of_PlaceAt2`**: `IsPrime p → p % 8 = 1 → (∀ x y, p ≠ x² + 32y²) → PlaceAt2 p →`
    (route C's global data `a₀, b₀, r, c`) `→ ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`.
    Inputs: `S_p ≠ 0` from `HeckeC3PlaceFinal.S_ne_of_placeAt2'` (choice-free: route C + the local
    digit at `v₀ | 2`, with `GaussSq`, `RouteCComb`, `Delta1` proved), `P1.Zhao p` from Barrucand–Cohn
    (`BSD.BC.zhao_of_ne`), and `BridgeBSDp1Final.BSD_Ep1_of_S`.

  `PlaceAt2 p` (the place `v₀ | 2` of `L = K(p)` with inertia `τ = σ_e ∘ c` and Lemma A) is assumed,
  not proved and not an axiom.
-/
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Millennium.HeckeC3PlaceFinal

namespace TDLean.Audit.BridgeBSDp1Place

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDp1Final
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Place (PlaceAt2)

/-- **BSD (rank part) for `y² = x³ − p²x` from the place at 2**, for a prime `p ≡ 1 (mod 8)` with
`p ≠ x² + 32y²` and route C's global data (`p = a₀² + b₀²`, `b₀` even, `a₀ + b₀ ≡ 1 mod 4`, `r² ≡ −1`,
`c ≡ 2a₀ mod p`). -/
theorem BSD_Ep1_of_PlaceAt2 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hPl : PlaceAt2 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 (BC.zhao_of_ne hp h8 hne)
    (TDLean.Millennium.HeckeC3PlaceFinal.S_ne_of_placeAt2' hp h8 hne hPl hsum hb2 hprim hrp hr hc)

end TDLean.Audit.BridgeBSDp1Place

/-- info: 'TDLean.Audit.BridgeBSDp1Place.BSD_Ep1_of_PlaceAt2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Place.BSD_Ep1_of_PlaceAt2
