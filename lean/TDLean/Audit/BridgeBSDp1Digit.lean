/-
  TDLean.Audit.BridgeBSDp1Digit -- **BSD (rank part) for `E_p : y² = x³ − p²x` at every prime
  `p ≡ 1 (mod 8)` with `(−4)^{(p−1)/8} ≢ 1 (mod p)`, conditional only on Zhao's step 4 for route C's
  `z = τ_p·W`** (classical bridge).

  * **`BSD_Ep1_of_ZhaoStep4`**: `IsPrime p → p % 8 = 1 → P1.Zhao p → HeckeC3Digit.ZhaoStep4 p →`
    (route C's global data `a₀, b₀, r, c`) `→ ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`.
    Inputs: `S_p ≠ 0` from `HeckeC3Digit.S_ne_of_zhao` (choice-free: route C's
    `p·S_p = (1+i)⁷·τ_p·W` plus the one-digit lemma `mod32_cxq`) and
    `BridgeBSDp1Final.BSD_Ep1_of_S`.

  `ZhaoStep4 p` (one named algebraic statement: `τ_p·W = (1+i)u + 2t` with `u` a unit mod `(1+i)`, in
  route C's tower) is assumed, not proved and not an axiom. It is false when `p = x² + 32y²`
  (then `64 ∣ S_p`), consistent with `P1.Zhao p` being the quartic condition.
-/
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Millennium.HeckeC3Digit

namespace TDLean.Audit.BridgeBSDp1Digit

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDp1Final
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Digit (ZhaoStep4 S_ne_of_zhao)

/-- **BSD (rank part) for `y² = x³ − p²x` from Zhao's step 4**, for a prime `p ≡ 1 (mod 8)` with
`P1.Zhao p` and route C's global data (`p = a₀² + b₀²`, `b₀` even, `a₀ + b₀ ≡ 1 mod 4`, `r² ≡ −1`,
`c ≡ 2a₀ mod p`). -/
theorem BSD_Ep1_of_ZhaoStep4 (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (hZ : ZhaoStep4 p) {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  BSD_Ep1_of_S p hp h8 hQ (S_ne_of_zhao hp h8 hZ hsum hb2 hprim hrp hr hc)

end TDLean.Audit.BridgeBSDp1Digit

/-- info: 'TDLean.Audit.BridgeBSDp1Digit.BSD_Ep1_of_ZhaoStep4' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp1Digit.BSD_Ep1_of_ZhaoStep4
