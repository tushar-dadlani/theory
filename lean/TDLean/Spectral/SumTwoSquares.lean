/-
  TDLean.Spectral.SumTwoSquares

  ORACLE: spectral-theory/SumTwoSquares.v

  WHAT IS PROVED. The Rocq file proves the two "pillars" of Fermat's two-square theorem and
  explicitly leaves the theorem itself (the descent) as "the next target":
  * `sum2 n` (`n = a² + b²` over ℤ) iff `n` is a Gaussian norm (`sum2_norm`), sums of two
    squares are closed under products (`sum2_mul`), the Brahmagupta–Fibonacci identity
    (`brahmagupta_fibonacci`);
  * the square roots of `1` mod a prime are `1` and `p − 1` (`sqrt1`), and `−1` is a square
    mod `p` when `4 ∣ p − 1` (`neg1_QR`, from wave 4's primitive root
    `PrimitiveRoot.units_cyclic`: `x = g^((p−1)/4)`);
  * the master conjunction `sum_two_squares_pillars`.
  All 6 Rocq results are ported with their names and the Rocq proofs.

  BEYOND ROCQ (mathlib). The theorem the pillars are for:
  * `fermat_sum_two_squares`: a prime `p` with `4 ∣ p − 1` is a sum of two squares
    (`Nat.Prime.sq_add_sq`); `sum2_prime_iff`: a prime is `sum2` iff `p % 4 ≠ 3`;
  * `sum2_natCast_iff`: `n ∈ ℕ` is `sum2` iff every prime `q ≡ 3 (mod 4)` divides `n` to an even
    power (`Nat.eq_sq_add_sq_iff`).

  MATHLIB IDENTIFICATIONS.
  * `sum2 n ↔ ∃ z : GaussianInt, n = z.norm` (`sum2_iff_gaussianInt_norm`, through wave 1's
    `GaussianIntegers.toGaussianInt` and `toGaussianInt_norm`); `sum2_mul` is `Zsqrtd.norm_mul`,
    equivalently mathlib's `sq_add_sq_mul`.
  * `neg1_QR`'s conclusion is `IsSquare (−1 : ZMod p)` (`neg1_QR_iff_isSquare`), which mathlib
    characterises as `p % 4 ≠ 3` (`ZMod.exists_sq_eq_neg_one_iff`).
  * `sqrt1` is `sq_eq_one_iff_of_ne_zero`-style: in the field `ZMod p`, `y² = 1 ↔ y = ±1`.

  FINDINGS. All true as stated; nothing vacuous. `neg1_QR`'s hypothesis `4 ∣ p − 1` is
  sufficient, not necessary: `p = 2` also has `1² + 1 ≡ 0` (`neg1_QR_two`); the exact
  condition is `p % 4 ≠ 3` (`neg1_QR_iff`). `sum2` is over ℤ, so negative integers are never
  `sum2`, and `0 = 0² + 0²` is.
  Rocq "Closed under the global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussianIntegers
import TDLean.Spectral.PrimitiveRoot
import Mathlib.NumberTheory.SumTwoSquares

namespace TDLean.Spectral.SumTwoSquares

open TDLean.Spectral.GaussianIntegers
open TDLean.Spectral.ZmodOrder
open TDLean.Spectral.PrimitiveRoot (units_cyclic)

/-! ## Pillar 1. Sums of two squares via the Gaussian norm -/

/-- Rocq `sum2 n := ∃ a b : ℤ, n = a·a + b·b`. -/
def sum2 (n : ℤ) : Prop := ∃ a b : ℤ, n = a * a + b * b

/-- ORACLE: spectral-theory/SumTwoSquares.v : sum2_norm. -/
theorem sum2_norm (n : ℤ) : sum2 n ↔ ∃ z, n = ZInorm (-1) z := by
  constructor
  · rintro ⟨a, b, hn⟩; exact ⟨⟨a, b⟩, by rw [ZInorm_neg1]; exact hn⟩
  · rintro ⟨z, hz⟩; exact ⟨z.zRe, z.zIm, by rw [hz, ZInorm_neg1]⟩

/-- ORACLE: spectral-theory/SumTwoSquares.v : sum2_mul.
Brahmagupta–Fibonacci, as multiplicativity of the Gaussian norm (`ZInorm_mul`). -/
theorem sum2_mul (m n : ℤ) (hm : sum2 m) (hn : sum2 n) : sum2 (m * n) := by
  obtain ⟨x, hx⟩ := (sum2_norm m).mp hm
  obtain ⟨y, hy⟩ := (sum2_norm n).mp hn
  exact (sum2_norm _).mpr ⟨ZImul x y, by rw [ZImul, ZInorm_mul, ← hx, ← hy]⟩

/-- ORACLE: spectral-theory/SumTwoSquares.v : brahmagupta_fibonacci. -/
theorem brahmagupta_fibonacci (a b c d : ℤ) :
    (a * a + b * b) * (c * c + d * d)
      = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by ring

/-- mathlib form of `sum2_norm`: `sum2 n` iff `n` is the norm of a Gaussian integer. -/
theorem sum2_iff_gaussianInt_norm (n : ℤ) : sum2 n ↔ ∃ z : GaussianInt, n = z.norm := by
  rw [sum2_norm]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨toGaussianInt z, by rw [toGaussianInt_norm, hz]⟩
  · rintro ⟨z, hz⟩
    exact ⟨toGaussianInt.symm z, by rw [← toGaussianInt_norm, Equiv.apply_symm_apply, hz]⟩

/-! ## Pillar 2. `−1` is a square mod `p` for `p ≡ 1 (mod 4)` -/

/-- ORACLE: spectral-theory/SumTwoSquares.v : sqrt1. -/
theorem sqrt1 (p y : ℕ) (hp : p.Prime) (hy : 1 ≤ y ∧ y ≤ p - 1) (hmod : y * y % p = 1) :
    y = 1 ∨ y = p - 1 := by
  have hp2 := hp.two_le
  have hd : p ∣ (y - 1) * (y + 1) := by
    have h1 : (y - 1) * (y + 1) = y * y - 1 := by
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring_nf; omega
    rw [h1]
    exact (Nat.modEq_iff_dvd' (by nlinarith)).mp
      (by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hp.one_lt])
  rcases TDLean.Spectral.ZmodPStar.prime_mult_nat p _ _ hp hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    rcases k with _ | k
    · omega
    · have : p ≤ y - 1 := by rw [hk]; exact Nat.le_mul_of_pos_right p (by omega)
      omega
  · right
    rcases k with _ | _ | k
    · omega
    · omega
    · have : 2 * p ≤ y + 1 := by rw [hk]; nlinarith
      omega

/-- ORACLE: spectral-theory/SumTwoSquares.v : neg1_QR.
Rocq's proof: `x = g^((p−1)/4)` for a primitive root `g`, so `x² = g^((p−1)/2)` is a square
root of `1` other than `1`, hence `p − 1` by `sqrt1`. -/
theorem neg1_QR (p : ℕ) (hp : p.Prime) (hdiv : 4 ∣ p - 1) : ∃ x, (x * x + 1) % p = 0 := by
  have hp2 := hp.two_le
  obtain ⟨c, hc⟩ := hdiv
  have hc1 : 1 ≤ c := by omega
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  refine ⟨pw p g c, ?_⟩
  have hxx : pw p g c * pw p g c % p = pw p g (2 * c) := by
    rw [← pw_add]; congr 1; omega
  have hyy : pw p g (2 * c) * pw p g (2 * c) % p = 1 := by
    rw [← pw_add, show 2 * c + 2 * c = p - 1 by omega, ← hord]
    exact ord_period p g hp hg
  have hyu := TDLean.Spectral.PrimitiveRoot.pw_unit p g (2 * c) hp hg
  have hyne1 : pw p g (2 * c) ≠ 1 := by
    intro h1
    have h0 : pw p g (2 * c) = pw p g 0 := by rw [pw_0 p g hp2, h1]
    have := pow_inj_below p g (2 * c) 0 hp hg (by rw [hord]; omega) (by rw [hord]; omega) h0
    omega
  have hyval : pw p g (2 * c) = p - 1 :=
    (sqrt1 p _ hp hyu hyy).resolve_left hyne1
  rw [← Nat.mod_add_mod, hxx, hyval, Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- ORACLE: spectral-theory/SumTwoSquares.v : sum_two_squares_pillars. -/
theorem sum_two_squares_pillars :
    (∀ m n, sum2 m → sum2 n → sum2 (m * n))
    ∧ (∀ p : ℕ, p.Prime → 4 ∣ p - 1 → ∃ x, (x * x + 1) % p = 0) :=
  ⟨sum2_mul, neg1_QR⟩

/-! ## Mathlib identifications and the theorem the pillars are for -/

/-- `neg1_QR`'s conclusion is `IsSquare (−1 : ZMod p)`. -/
theorem neg1_QR_iff_isSquare (p : ℕ) (hp : p.Prime) :
    (∃ x, (x * x + 1) % p = 0) ↔ IsSquare (-1 : ZMod p) := by
  haveI := Fact.mk hp
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    have : ((x * x + 1 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hx
    push_cast at this
    linear_combination -this
  · rintro ⟨y, hy⟩
    refine ⟨y.val, ?_⟩
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hy]; ring

/-- The exact condition for `neg1_QR`'s conclusion: `p % 4 ≠ 3` (mathlib's
`ZMod.exists_sq_eq_neg_one_iff`). -/
theorem neg1_QR_iff (p : ℕ) (hp : p.Prime) : (∃ x, (x * x + 1) % p = 0) ↔ p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  rw [neg1_QR_iff_isSquare p hp, ZMod.exists_sq_eq_neg_one_iff]

/-- `4 ∣ p − 1` is not necessary: at `p = 2`, `1·1 + 1 ≡ 0`. -/
theorem neg1_QR_two : ¬ 4 ∣ 2 - 1 ∧ ∃ x, (x * x + 1) % 2 = 0 := ⟨by decide, 1, rfl⟩

theorem sum2_natCast_iff_exists (n : ℕ) : sum2 n ↔ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify; rw [sq_abs, sq_abs, h]; ring
  · rintro ⟨x, y, h⟩; exact ⟨x, y, by rw [h]; push_cast; ring⟩

/-- **Fermat** (the target the Rocq file leaves open): a prime with `4 ∣ p − 1` is a sum of
two squares. Via mathlib's `Nat.Prime.sq_add_sq` (Gaussian-integer route). -/
theorem fermat_sum_two_squares (p : ℕ) (hp : p.Prime) (hdiv : 4 ∣ p - 1) : sum2 p := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact (sum2_natCast_iff_exists p).mpr ⟨a, b, h.symm⟩

/-- A prime is a sum of two squares iff `p % 4 ≠ 3`. -/
theorem sum2_prime_iff (p : ℕ) (hp : p.Prime) : sum2 p ↔ p % 4 ≠ 3 := by
  haveI := Fact.mk hp
  constructor
  · rw [sum2_natCast_iff_exists]
    rintro ⟨x, y, h⟩ h3
    have : (x ^ 2 + y ^ 2) % 4 = 3 := h ▸ h3
    have hx := Nat.mod_lt x (show 0 < 4 by norm_num)
    have hy := Nat.mod_lt y (show 0 < 4 by norm_num)
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod y] at this
    interval_cases (x % 4) <;> interval_cases (y % 4) <;> simp_all
  · intro h
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) h
    exact (sum2_natCast_iff_exists p).mpr ⟨a, b, hab.symm⟩

/-- `n ∈ ℕ` is a sum of two squares iff each prime `q ≡ 3 (mod 4)` occurs to an even power
(mathlib's `Nat.eq_sq_add_sq_iff`). -/
theorem sum2_natCast_iff (n : ℕ) :
    sum2 n ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
  rw [sum2_natCast_iff_exists, Nat.eq_sq_add_sq_iff]

end TDLean.Spectral.SumTwoSquares
