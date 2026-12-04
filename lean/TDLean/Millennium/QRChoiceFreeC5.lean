import TDLean.Millennium.QRChoiceFree
import TDLean.Millennium.BSDpRoot

/-!
# `(2a₀/p) = 1` for `p = a₀² + b₀² ≡ 1 (mod 8)`, choice-free

The number-theory input of `docs/c5_scoping.md` §1.3 ("reduce to level π"): for a prime
`p ≡ 1 (mod 8)` written as `p = a₀² + b₀²` with `a₀` odd, the symbol `(c/p)` of `c = 2a₀` is `1`.

* **`leg_two_a0`**: `leg p (2a₀) = leg p 2 · leg p a₀ = 1 · 1`, from the second supplement
  `MCx.leg_two_mod8` and `QRCF.leg_sum_two_sq` (quadratic reciprocity, `QRChoiceFree.lean`).
-/

namespace TDLean.Millennium.BSD.QRCF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

/-- **`(2a₀/p) = 1`** for a prime `p ≡ 1 (mod 8)` with `p = a₀² + b₀²`, `a₀` odd. -/
theorem leg_two_a0 {p : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (ha : a₀ % 2 = 1) : leg p (2 * a₀) = 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  rw [leg_mul hp hp3, TDLean.Millennium.BSD.MCx.leg_two_mod8 hp hp3, if_pos (Or.inl h8),
    leg_sum_two_sq hp (by omega) hsum ha]
  rfl

/-- info: 'TDLean.Millennium.BSD.QRCF.leg_two_a0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.leg_two_a0

end TDLean.Millennium.BSD.QRCF
