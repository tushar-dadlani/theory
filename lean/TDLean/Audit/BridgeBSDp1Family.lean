/-
  TDLean.Audit.BridgeBSDp1Family -- **BSD (rank part) for `E_p : y² = x³ − p²x` at every prime
  `p ≡ 1 (mod 8)` with `p ≠ x² + 32y²`, with no further hypothesis** (classical bridge).

  * **`BSD_Ep1_family`**: `IsPrime p → p % 8 = 1 → (∀ x y, p ≠ x² + 32y²) →
    ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`. Inputs: `S_p ≠ 0` from
    `HeckeC3PairCongFamily.S_ne_family` (choice-free: `PairCong p` from route C's `RootPoly` and the local
    witness `HeckeC3TorBridgeU.localWit_of_torAct_u`; `a₀, b₀, r` produced, not assumed), `P1.Zhao p` from
    Barrucand–Cohn (`BSD.BC.zhao_of_ne`), and `BridgeBSDp1Final.BSD_Ep1_of_S`.

  This mirrors `BridgeBSDp1Place.BSD_Ep1_of_PlaceAt2`, without `PlaceAt2` and without route C's global
  data as hypotheses.
-/
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Millennium.HeckeC3PairCongFamily

namespace TDLean.Audit.BridgeBSDp1Family

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDp1Final
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **BSD (rank part) for `y² = x³ − p²x`**, for every prime `p ≡ 1 (mod 8)` with `p ≠ x² + 32y²`. -/
theorem BSD_Ep1_family (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 (BC.zhao_of_ne hp h8 hne)
    (TDLean.Millennium.HeckeC3PairCongFamily.S_ne_family hp h8 hne)

end TDLean.Audit.BridgeBSDp1Family

/-- info: 'TDLean.Audit.BridgeBSDp1Family.BSD_Ep1_family' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Family.BSD_Ep1_family
