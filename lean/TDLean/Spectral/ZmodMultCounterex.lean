/-
  TDLean.Spectral.ZmodMultCounterex

  ORACLE: spectral-theory/ZmodMultCounterex.v

  WHAT IS PROVED. Rocq's zero-adjunction `Adj G` (with `aop` built from an arbitrary binary
  operation `gop` on `G`) is mathlib's `WithZero G` with `[Mul G]` (`MonoidAlgebraZero`).
  All five Rocq results:
  * `aop_no_zero_div`: `x * y = 0 → x = 0 ∨ y = 0` in `WithZero G` (mathlib:
    `NoZeroDivisors (WithZero G)`, `mul_eq_zero`);
  * `absorbing_unique`: `0` is the only left-absorbing element;
  * `no_iso_of_zero_divisor`: if `a · b ≡ 0 (mod n)` with `0 < a, b < n`, no bijection
    `f : {0, …, n−1} → WithZero G` carries `(x, y) ↦ x y mod n` to `*` (`f 0 = 0` is derived);
  * `zmod4_not_adj` (`2·2 ≡ 0`), `zmod6_not_adj` (`2·3 ≡ 0`).

  MATHLIB IDENTIFICATIONS. The Rocq source `({0,…,n−1}, (x y) mod n)` is `ZMod n`'s
  multiplicative monoid. `not_mulEquiv_withZero`: for every composite `n` (`1 < n`, not
  prime), `ZMod n` is not `≃*` to any `WithZero G` (any `[Mul G]`), because the image of a
  nonzero zero divisor would be one in `WithZero G`. Counterpart:
  for prime `p`, `ZMod p ≃* WithZero (ZMod p)ˣ` (`TDLean.MonoidAlgebra.zmodPrimeEquiv`, the
  B6 brick). Hence `zmod_mulEquiv_withZero_iff`: for `1 < n`,
  `(∃ G, Nonempty (ZMod n ≃* WithZero G)) ↔ n.Prime` — the full content of bricks 3/B6.

  FINDINGS. All true as stated. The header's distinction ("4 fails by non-squarefreeness, 6
  by compositeness") is commentary: both proofs are the same zero-divisor argument, and
  every composite `n` fails the same way (`not_mulEquiv_withZero`). The hypothesis `0 < n`
  of `no_iso_of_zero_divisor` is implied by `a < n`. Lean: `[propext, Classical.choice,
  Quot.sound]` or fewer.
-/
import TDLean.Spectral.MonoidAlgebraZero
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Data.ZMod.Basic

namespace TDLean.Spectral.ZmodMultCounterex

/-- ORACLE: spectral-theory/ZmodMultCounterex.v : mmul. Multiplication mod `n`. -/
def mmul (n x y : ℕ) : ℕ := x * y % n

/-- ORACLE: spectral-theory/ZmodMultCounterex.v : aop_no_zero_div. -/
theorem aop_no_zero_div {G : Type*} [Mul G] (x y : WithZero G) (h : x * y = 0) :
    x = 0 ∨ y = 0 :=
  mul_eq_zero.mp h

/-- ORACLE: spectral-theory/ZmodMultCounterex.v : absorbing_unique. -/
theorem absorbing_unique {G : Type*} [Mul G] (z : WithZero G) (hz : ∀ x, z * x = z) :
    z = 0 := by
  have := hz 0; rwa [mul_zero, eq_comm] at this

/-- ORACLE: spectral-theory/ZmodMultCounterex.v : no_iso_of_zero_divisor. -/
theorem no_iso_of_zero_divisor {G : Type*} [Mul G] (n a b : ℕ) (f : ℕ → WithZero G)
    (H0n : 0 < n) (Han : a < n) (Hbn : b < n) (Ha0 : a ≠ 0) (Hb0 : b ≠ 0) (Hab : mmul n a b = 0)
    (Hhom : ∀ x y, x < n → y < n → f (mmul n x y) = f x * f y)
    (Hinj : ∀ x y, x < n → y < n → f x = f y → x = y)
    (Hsurj : ∀ z : WithZero G, ∃ x, x < n ∧ f x = z) : False := by
  have Hzero : f 0 = 0 := by
    apply absorbing_unique
    intro z
    obtain ⟨x, hx, rfl⟩ := Hsurj z
    rw [← Hhom 0 x H0n hx]; simp [mmul]
  have Hprod : f a * f b = 0 := by rw [← Hhom a b Han Hbn, Hab, Hzero]
  rcases aop_no_zero_div _ _ Hprod with h | h
  · exact Ha0 (Hinj a 0 Han H0n (h.trans Hzero.symm))
  · exact Hb0 (Hinj b 0 Hbn H0n (h.trans Hzero.symm))

/-- ORACLE: spectral-theory/ZmodMultCounterex.v : zmod4_not_adj. -/
theorem zmod4_not_adj {G : Type*} [Mul G] (f : ℕ → WithZero G)
    (Hhom : ∀ x y, x < 4 → y < 4 → f (mmul 4 x y) = f x * f y)
    (Hinj : ∀ x y, x < 4 → y < 4 → f x = f y → x = y)
    (Hsurj : ∀ z : WithZero G, ∃ x, x < 4 ∧ f x = z) : False :=
  no_iso_of_zero_divisor 4 2 2 f (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl Hhom Hinj Hsurj

/-- ORACLE: spectral-theory/ZmodMultCounterex.v : zmod6_not_adj. -/
theorem zmod6_not_adj {G : Type*} [Mul G] (f : ℕ → WithZero G)
    (Hhom : ∀ x y, x < 6 → y < 6 → f (mmul 6 x y) = f x * f y)
    (Hinj : ∀ x y, x < 6 → y < 6 → f x = f y → x = y)
    (Hsurj : ∀ z : WithZero G, ∃ x, x < 6 ∧ f x = z) : False :=
  no_iso_of_zero_divisor 6 2 3 f (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl Hhom Hinj Hsurj

/-! ## Bundled form over `ZMod n` -/

/-- A multiplicative equivalence `M ≃* WithZero G` is impossible as soon as `M` (a monoid
with zero) has a nonzero zero divisor. -/
theorem no_mulEquiv_of_zero_divisor {M G : Type*} [MulZeroClass M] [Mul G]
    (e : M ≃* WithZero G) {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : False := by
  have h0 : e 0 = 0 := by
    apply absorbing_unique
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [← map_mul, zero_mul]
  have : e a * e b = 0 := by rw [← map_mul, hab, h0]
  rcases mul_eq_zero.mp this with h | h
  · exact ha (e.injective (h.trans h0.symm))
  · exact hb (e.injective (h.trans h0.symm))

/-- For composite `n` (`1 < n`, not prime), the multiplicative monoid of `ZMod n` is not a
zero-adjunction `WithZero G`, for any `G`. -/
theorem not_mulEquiv_withZero {n : ℕ} (h1 : 1 < n) (hn : ¬ n.Prime) (G : Type*) [Mul G] :
    IsEmpty (ZMod n ≃* WithZero G) := by
  constructor
  intro e
  obtain ⟨a, ha, han, hab⟩ : ∃ a, a ∣ n ∧ a ≠ 1 ∧ a ≠ n := by
    by_contra hcon
    push_neg at hcon
    exact hn (Nat.prime_def.mpr ⟨h1, fun m hm => by
      by_cases h : m = 1
      · exact Or.inl h
      · exact Or.inr (hcon m hm h)⟩)
  obtain ⟨b, rfl⟩ := ha
  have hn0 : a * b ≠ 0 := by omega
  have ha0 : a ≠ 0 := by rintro rfl; simp at hn0
  have hb0 : b ≠ 0 := by rintro rfl; simp at hn0
  have hblt : b < a * b := by
    have : 2 ≤ a := by omega
    nlinarith [Nat.pos_of_ne_zero hb0]
  have halt : a < a * b := by
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b <;> simp_all
    · nlinarith [Nat.pos_of_ne_zero ha0]
  refine no_mulEquiv_of_zero_divisor e (a := (a : ZMod (a * b))) (b := (b : ZMod (a * b)))
    ?_ ?_ ?_
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) h) (by omega)
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h) (by omega)
  · rw [← Nat.cast_mul, ZMod.natCast_self]

/-- Bricks 3 + B6: for `1 < n`, `ZMod n` is a zero-adjunction iff `n` is prime. -/
theorem zmod_mulEquiv_withZero_iff {n : ℕ} (h1 : 1 < n) :
    (∃ G : Type, ∃ _ : Monoid G, Nonempty (ZMod n ≃* WithZero G)) ↔ n.Prime := by
  constructor
  · rintro ⟨G, _, ⟨e⟩⟩
    by_contra hn
    exact (not_mulEquiv_withZero h1 hn G).false e
  · intro hp
    haveI := Fact.mk hp
    exact ⟨(ZMod n)ˣ, inferInstance, ⟨(TDLean.MonoidAlgebra.zmodPrimeEquiv n).symm⟩⟩

end TDLean.Spectral.ZmodMultCounterex
