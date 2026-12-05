import TDLean.Millennium.BSDp1BC
import TDLean.Millennium.BSDp1Descent

/-!
# The second descent for `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`, choice-free

`BSDp1Descent.curve_pointsP1` with its hypothesis `Zhao p` replaced, via the uniform
Barrucand–Cohn criterion `BC.zhao_iff` (`BSDp1BC`), by `∀ x y, p ≠ x² + 32y²`:

* **`curve_pointsP1_ne`**: for a prime `p ≡ 1 (mod 8)` that is not `x² + 32y²`, the integer
  projective points of `Y²Z = X³ − p²XZ²` with `Z ≠ 0` are 2-torsion.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.BC

open TDLean.Factor.EuclidLoop (IsPrime)

/-- **`p ≡ 1 (mod 8)` prime, `p ≠ x² + 32y²`, is not a congruent number** (choice-free). -/
theorem curve_pointsP1_ne {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - (p : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = (p : ℤ) * Z ∨ X = -(p : ℤ) * Z) :=
  P1.curve_pointsP1 hp h8 (zhao_of_ne hp h8 hne)

end TDLean.Millennium.BSD.BC
