import TDLean.Millennium.BSDp1ZhaoCheckA
import TDLean.Millennium.BSDp1ZhaoCheckB

/-!
# `Zhao p ⟺ p ≠ x² + 32y²` for every prime `p ≡ 1 (mod 8)`, `p < 20000` (choice-free)

Barrucand–Cohn's criterion in the form used by the second descent (`BSDp1Descent`), checked by
the kernel on the range: the checker `chkZ` (`BSDp1ZhaoCheck`, sound and complete) holds on
`[0, 20000)` (`zRange_20000`, from the eight blocks of `BSDp1ZhaoCheckA`/`B`), so

* **`zhao_iff_lt20000`**: `p < 20000`, `p` prime, `p ≡ 1 (8)` ⟹
  `(P1.Zhao p ↔ ∀ x y : ℕ, p ≠ x² + 32y²)`;
* `zhao_of_ne_lt20000`, `ne_of_zhao_lt20000`: the two directions.

Of the 556 primes `p ≡ 1 (mod 8)` below `20000`, 285 satisfy `Zhao p`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.ZC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.P1 (Zhao)

/-- The check passes on `[0, 20000)`. -/
theorem zRange_20000 : zRange 0 20000 = true := by
  have a1 : zRange 0 5000 = true := zcons zRange_0 zRange_2500 rfl rfl
  have a2 : zRange 0 7500 = true := zcons a1 zRange_5000 rfl rfl
  have a3 : zRange 0 10000 = true := zcons a2 zRange_7500 rfl rfl
  have a4 : zRange 0 12500 = true := zcons a3 zRange_10000 rfl rfl
  have a5 : zRange 0 15000 = true := zcons a4 zRange_12500 rfl rfl
  have a6 : zRange 0 17500 = true := zcons a5 zRange_15000 rfl rfl
  exact zcons a6 zRange_17500 rfl rfl

theorem chkZ_lt_20000 {p : Nat} (hlt : p < 20000) : chkZ p = true :=
  zRange_spec 20000 0 zRange_20000 p (Nat.zero_le p) hlt

/-- **Barrucand–Cohn, `p < 20000`**: for a prime `p ≡ 1 (mod 8)` below `20000`,
`(−4)^{(p−1)/8} ≢ 1 (mod p)` iff `p` is not of the form `x² + 32y²`. -/
theorem zhao_iff_lt20000 : ∀ p : Nat, p < 20000 → IsPrime p → p % 8 = 1 →
    (Zhao p ↔ ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) :=
  fun _ hlt hp h8 => zhao_iff_of_chk (chkZ_lt_20000 hlt) hp h8

theorem zhao_of_ne_lt20000 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) : Zhao p :=
  (zhao_iff_lt20000 p hlt hp h8).2 hne

theorem ne_of_zhao_lt20000 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hQ : Zhao p) : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2 :=
  (zhao_iff_lt20000 p hlt hp h8).1 hQ

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_20000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_20000

/-- info: 'TDLean.Millennium.BSD.ZC.zhao_iff_lt20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zhao_iff_lt20000

/-- info: 'TDLean.Millennium.BSD.ZC.zhao_of_ne_lt20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zhao_of_ne_lt20000

/-- info: 'TDLean.Millennium.BSD.ZC.ne_of_zhao_lt20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.ne_of_zhao_lt20000
