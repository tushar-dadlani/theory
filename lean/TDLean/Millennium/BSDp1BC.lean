import TDLean.Millennium.BSDp1BCRep

/-!
# Barrucand–Cohn: `Zhao p ⟺ p ≠ x² + 32y²` for every prime `p ≡ 1 (mod 8)`, choice-free

**`zhao_iff`**: for every prime `p ≡ 1 (mod 8)`,
`(−4)^{(p−1)/8} ≢ 1 (mod p)` ⟺ `∀ x y : ℕ, p ≠ x² + 32y²` (Barrucand–Cohn 1969). This supersedes
the kernel check `ZC.zhao_iff_lt20000` (`p < 20000`).

Proof: `bc_cong` (`BSDp1BCCong`) gives `(−4)^{(p−1)/8} ≡ (−1)^y (mod p)` for **every**
representation `p = x² + 8y²`, so

* `ne_of_zhao`: `p = X² + 32Y²` is `p = X² + 8(2Y)²`, hence `(−4)^{(p−1)/8} ≡ 1`;
* `zhao_of_ne`: by `rep_x2_8y2` (`BSDp1BCRep`, Euler's descent) `p = x² + 8y²`; if
  `(−4)^{(p−1)/8} ≡ 1` then `(−1)^y ≡ 1`, so `y` is even (`p ∤ 2`) and `p = x² + 32(y/2)²`.

No uniqueness of the representation is needed. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.BC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.P1 (Zhao three_leP1)

/-- `p = X² + 32Y²` ⟹ `(−4)^{(p−1)/8} ≡ 1 (mod p)`. -/
theorem ne_of_zhao {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : Zhao p) :
    ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2 := by
  intro x y h
  apply hQ
  have hc := bc_cong hp h8 (x := x) (y := 2 * y) (by rw [h]; ring)
  rwa [pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow] at hc

/-- `p ≠ x² + 32y²` for all `x, y` ⟹ `(−4)^{(p−1)/8} ≢ 1 (mod p)`. -/
theorem zhao_of_ne {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) : Zhao p := by
  intro hd
  obtain ⟨x, y, h⟩ := rep_x2_8y2 hp h8
  obtain ⟨c, hc⟩ := bc_cong hp h8 h
  obtain ⟨d, hd⟩ := hd
  rcases Nat.mod_two_eq_zero_or_one y with e | e
  · obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
    exact hne x t (by rw [h]; ring)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t + 1 := ⟨y / 2, by omega⟩
    rw [pow_succ, pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow] at hc
    exact not_dvd_small (three_leP1 hp h8) (n := 2) (by decide) (by decide)
      ⟨c - d, by linear_combination hc - hd⟩

/-- **Barrucand–Cohn's criterion** (uniform): for every prime `p ≡ 1 (mod 8)`,
`(−4)^{(p−1)/8} ≢ 1 (mod p)` iff `p` is not of the form `x² + 32y²`. -/
theorem zhao_iff {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    Zhao p ↔ ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2 :=
  ⟨ne_of_zhao hp h8, zhao_of_ne hp h8⟩

/-- The same, quantified like `ZC.zhao_iff_lt20000` (without the bound). -/
theorem zhao_iff' : ∀ p : ℕ, IsPrime p → p % 8 = 1 →
    (Zhao p ↔ ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :=
  fun _ hp h8 => zhao_iff hp h8

/-- The positive form: `p = x² + 32y²` for some `x, y` iff `(−4)^{(p−1)/8} ≡ 1 (mod p)`
(the forward direction constructs `x, y` from Euler's descent). -/
theorem bc_pos {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    (∃ x y : ℕ, p = x ^ 2 + 32 * y ^ 2) ↔ (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - 1 := by
  constructor
  · intro ⟨x, y, h⟩
    have hc := bc_cong hp h8 (x := x) (y := 2 * y) (by rw [h]; ring)
    rwa [pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow] at hc
  · intro hd
    obtain ⟨x, y, h⟩ := rep_x2_8y2 hp h8
    obtain ⟨c, hc⟩ := bc_cong hp h8 h
    obtain ⟨d, hd⟩ := hd
    rcases Nat.mod_two_eq_zero_or_one y with e | e
    · obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
      exact ⟨x, t, by rw [h]; ring⟩
    · exfalso
      obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t + 1 := ⟨y / 2, by omega⟩
      rw [pow_succ, pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow] at hc
      exact not_dvd_small (three_leP1 hp h8) (n := 2) (by decide) (by decide)
        ⟨c - d, by linear_combination hc - hd⟩

end TDLean.Millennium.BSD.BC
