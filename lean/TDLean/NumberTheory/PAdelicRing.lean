/-
  TDLean.NumberTheory.PAdelicRing

  ORACLE: number-theory/PAdelicRing.v

  What the Rocq file proves (all on `ℕ`, for the single modulus pair 3, 2):
  * `adelic_encode n = (n % 3, n % 2)` and `adelic_decode r3 r2 = (4 r3 + 3 r2) % 6` are
    mutually inverse between `{0,…,5}` and `{0,1,2} × {0,1}` (the Chinese remainder theorem
    for `6 = 3 · 2`, with idempotents 4 and 3);
  * `n % 3` and `n % 2` respect `+` and `*` (`Nat.add_mod`, `Nat.mul_mod`);
  * `n ↦ n / 2` is not injective and every `n < 6` reaches 0 under iteration.

  mathlib identification.
  * `adelicRingEquiv : ZMod 6 ≃+* ZMod 3 × ZMod 2` is `ZMod.chineseRemainder` for the
    coprime pair (3, 2). `adelic_encode` is this ring isomorphism read on representatives
    (`adelic_encode_eq`), and `adelic_decode` is its inverse (`adelic_decode_eq`, which
    needs no bounds on `r3, r2`). The Coq "ring homomorphism" claim (b) is then
    `map_add`/`map_mul` of a bundled `≃+*`.
  * The "generalizes to k primes" remark is `TDLean.MonoidAlgebra.primorialRingEquiv`
    (`ZMod (∏ p ∈ s, p) ≃+* ((p : s) → ZMod p)`); the two-modulus injectivity for any
    coprime pair is `adelic_encoding_injective_coprime`.
  * `gd_half_step = (· / 2)` iterated `k` times is `(· / 2 ^ k)` (`iter_gd_half_step`), so
    every `n` (not only `n < 6`) reaches 0 after `n` steps (`gd_collapses_to_zero_all`).

  Findings.
  * "Lossless" holds only on the fundamental domain `{0,…,5}`, i.e. on `ZMod 6`; on `ℕ`
    `adelic_encode` is not injective (`adelic_encode_not_injective`: 0 and 6 collide).
  * `gd_not_injective` carries a vacuous conjunct `0 ≠ 1`; the honest statement is
    `¬ Function.Injective gd_half_step` (`gd_half_step_not_injective`).
  * Nothing about real-valued weights, gradient descent on ℝ, `PoleCollapse.v`, or machine
    learning is formalised; "GD" is `n ↦ n / 2` on `ℕ`. The capstone's "replacing real
    weights with adelic weights makes ML lossless" is interpretation only: what is proved
    is CRT for 6 = 3·2 contrasted with the non-injectivity of halving.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.PAdelicRing

/-! ## Part 1: the two coprime coordinates (verbatim) -/

/-- ORACLE: number-theory/PAdelicRing.v : adelic_encode. -/
def adelic_encode (n : ℕ) : ℕ × ℕ := (n % 3, n % 2)

/-- ORACLE: number-theory/PAdelicRing.v : adelic_decode. -/
def adelic_decode (r3 r2 : ℕ) : ℕ := (4 * r3 + 3 * r2) % 6

/-! ## Part 2: the inverse maps -/

/-- ORACLE: number-theory/PAdelicRing.v : adelic_decode_bound. -/
theorem adelic_decode_bound (r3 r2 : ℕ) : adelic_decode r3 r2 < 6 :=
  Nat.mod_lt _ (by norm_num)

/-- ORACLE: number-theory/PAdelicRing.v : adelic_decode_mod3. -/
theorem adelic_decode_mod3 (r3 r2 : ℕ) (h3 : r3 < 3) (_h2 : r2 < 2) :
    adelic_decode r3 r2 % 3 = r3 := by
  unfold adelic_decode; omega

/-- ORACLE: number-theory/PAdelicRing.v : adelic_decode_mod2. -/
theorem adelic_decode_mod2 (r3 r2 : ℕ) (_h3 : r3 < 3) (h2 : r2 < 2) :
    adelic_decode r3 r2 % 2 = r2 := by
  unfold adelic_decode; omega

/-! ## Part 3: losslessness on `[0, 6)` -/

/-- ORACLE: number-theory/PAdelicRing.v : adelic_decode_encode_id. -/
theorem adelic_decode_encode_id (n : ℕ) (hn : n < 6) : adelic_decode (n % 3) (n % 2) = n := by
  unfold adelic_decode; omega

/-- ORACLE: number-theory/PAdelicRing.v : adelic_encode_decode_id. -/
theorem adelic_encode_decode_id (r3 r2 : ℕ) (h3 : r3 < 3) (h2 : r2 < 2) :
    adelic_encode (adelic_decode r3 r2) = (r3, r2) := by
  simp only [adelic_encode, adelic_decode_mod3 r3 r2 h3 h2, adelic_decode_mod2 r3 r2 h3 h2]

/-! ## Part 4: injectivity on `[0, 6)` -/

/-- ORACLE: number-theory/PAdelicRing.v : adelic_encoding_injective. -/
theorem adelic_encoding_injective (n m : ℕ) (hn : n < 6) (hm : m < 6)
    (heq : adelic_encode n = adelic_encode m) : n = m := by
  simp only [adelic_encode, Prod.mk.injEq] at heq
  omega

/-- Injectivity fails on all of `ℕ`: `0` and `6` have the same encoding. -/
theorem adelic_encode_not_injective : ¬ Function.Injective adelic_encode :=
  fun h => absurd (h (a₁ := 0) (a₂ := 6) rfl) (by norm_num)

/-- The same injectivity for any coprime pair `(p, q)` on `[0, p q)`, via mathlib's
  `Nat.modEq_and_modEq_iff_modEq_mul`. -/
theorem adelic_encoding_injective_coprime {p q n m : ℕ} (hpq : p.Coprime q)
    (hn : n < p * q) (hm : m < p * q) (h1 : n % p = m % p) (h2 : n % q = m % q) :
    n = m := by
  have : n ≡ m [MOD p * q] := (ZModChoiceFree.modEq_and_modEq_iff_modEq_mul hpq).1 ⟨h1, h2⟩
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this

/-! ## Part 5: ring homomorphism -/

/-- ORACLE: number-theory/PAdelicRing.v : adelic_add_hom. Instances of `Nat.add_mod`. -/
theorem adelic_add_hom (a b : ℕ) :
    (a + b) % 3 = (a % 3 + b % 3) % 3 ∧ (a + b) % 2 = (a % 2 + b % 2) % 2 :=
  ⟨Nat.add_mod a b 3, Nat.add_mod a b 2⟩

/-- ORACLE: number-theory/PAdelicRing.v : adelic_mul_hom. Instances of `Nat.mul_mod`. -/
theorem adelic_mul_hom (a b : ℕ) :
    (a * b) % 3 = (a % 3 * (b % 3)) % 3 ∧ (a * b) % 2 = (a % 2 * (b % 2)) % 2 :=
  ⟨Nat.mul_mod a b 3, Nat.mul_mod a b 2⟩

/-! ## mathlib identification: the CRT ring isomorphism -/

/-- The Chinese remainder isomorphism for `6 = 3 · 2` (mathlib's `ZMod.chineseRemainder`). -/
def adelicRingEquiv : ZMod 6 ≃+* ZMod 3 × ZMod 2 :=
  ZMod.chineseRemainder (m := 3) (n := 2) (by decide)

/-- On a natural number, the CRT isomorphism is reduction mod 3 and mod 2. -/
theorem adelicRingEquiv_natCast (n : ℕ) : adelicRingEquiv n = ((n : ZMod 3), (n : ZMod 2)) :=
  map_natCast adelicRingEquiv n

/-- `adelic_encode` is the CRT ring isomorphism, read on canonical representatives. -/
theorem adelic_encode_eq (n : ℕ) :
    adelic_encode n = ((adelicRingEquiv n).1.val, (adelicRingEquiv n).2.val) := by
  rw [adelicRingEquiv_natCast, ZMod.val_natCast, ZMod.val_natCast]; rfl

/-- `adelic_decode` is the inverse CRT isomorphism (Bezout idempotents 4 and 3), for all
  `r3, r2` — the bounds of the Coq statement are not needed in `ZMod`. -/
theorem adelic_decode_eq (r3 r2 : ℕ) :
    (adelic_decode r3 r2 : ZMod 6) = adelicRingEquiv.symm ((r3 : ZMod 3), (r2 : ZMod 2)) := by
  rw [RingEquiv.eq_symm_apply, adelicRingEquiv_natCast, Prod.mk.injEq,
    ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  unfold adelic_decode
  constructor <;> (simp only [Nat.ModEq]; omega)

/-- The Coq "ring homomorphism" claim (b), honestly: the encoding is additive and
  multiplicative as a map into `ZMod 3 × ZMod 2`. -/
theorem adelic_hom_zmod (a b : ℕ) :
    adelicRingEquiv ((a + b : ℕ) : ZMod 6) = adelicRingEquiv a + adelicRingEquiv b ∧
    adelicRingEquiv ((a * b : ℕ) : ZMod 6) = adelicRingEquiv a * adelicRingEquiv b := by
  push_cast; exact ⟨map_add _ _ _, map_mul _ _ _⟩

/-! ## Part 6: halving is not injective -/

/-- ORACLE: number-theory/PAdelicRing.v : gd_half_step. -/
def gd_half_step (n : ℕ) : ℕ := n / 2

/-- ORACLE: number-theory/PAdelicRing.v : gd_not_injective.
  The conjunct `0 ≠ 1` is vacuous; see `gd_half_step_not_injective`. -/
theorem gd_not_injective : gd_half_step 0 = gd_half_step 1 ∧ (0 : ℕ) ≠ 1 := by decide

/-- Honest version: halving is not injective. -/
theorem gd_half_step_not_injective : ¬ Function.Injective gd_half_step :=
  fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by norm_num)

/-- ORACLE: number-theory/PAdelicRing.v : adelic_distinguishes_0_1. -/
theorem adelic_distinguishes_0_1 : adelic_encode 0 ≠ adelic_encode 1 := by decide

/-! ## Part 7: collapse vs. no collapse -/

/-- `k` half-steps divide by `2 ^ k`. -/
theorem iter_gd_half_step (k n : ℕ) : gd_half_step^[k] n = n / 2 ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, gd_half_step, Nat.div_div_eq_div_mul, pow_succ,
      Nat.mul_comm (2 ^ k)]

/-- Every natural number (not only `n < 6`) reaches 0 after `n` half-steps. -/
theorem gd_collapses_to_zero_all (n : ℕ) : gd_half_step^[n] n = 0 := by
  rw [iter_gd_half_step]; exact Nat.div_eq_of_lt n.lt_two_pow_self

/-- ORACLE: number-theory/PAdelicRing.v : gd_collapses_to_zero. (Coq's `Nat.iter k f`
  is `f^[k]`.) Holds for all `n`, see `gd_collapses_to_zero_all`. -/
theorem gd_collapses_to_zero (n : ℕ) (_hn : n < 6) : ∃ k, gd_half_step^[k] n = 0 :=
  ⟨n, gd_collapses_to_zero_all n⟩

/-- ORACLE: number-theory/PAdelicRing.v : adelic_never_collapses. -/
theorem adelic_never_collapses (n m : ℕ) (hn : n < 6) (hm : m < 6) (hne : n ≠ m) :
    adelic_encode n ≠ adelic_encode m :=
  fun h => hne (adelic_encoding_injective n m hn hm h)

/-! ## Part 8: the capstone -/

/-- ORACLE: number-theory/PAdelicRing.v : ADELIC_REPLACES_WEIGHTS_LOSSLESSLY.
  The conjunction of the results above: CRT for `6 = 3 · 2` on representatives, the
  residue laws `Nat.add_mod`/`Nat.mul_mod`, and non-injectivity/collapse of `n ↦ n / 2`.
  Nothing about weights or learning is formalised. -/
theorem ADELIC_REPLACES_WEIGHTS_LOSSLESSLY :
    (∀ n, n < 6 → adelic_decode (n % 3) (n % 2) = n) ∧
    (∀ r3 r2, r3 < 3 → r2 < 2 → adelic_encode (adelic_decode r3 r2) = (r3, r2)) ∧
    (∀ a b : ℕ, (a + b) % 3 = (a % 3 + b % 3) % 3 ∧ (a + b) % 2 = (a % 2 + b % 2) % 2) ∧
    (∀ a b : ℕ, (a * b) % 3 = (a % 3 * (b % 3)) % 3 ∧ (a * b) % 2 = (a % 2 * (b % 2)) % 2) ∧
    (∀ n m, n < 6 → m < 6 → n ≠ m → adelic_encode n ≠ adelic_encode m) ∧
    (gd_half_step 0 = gd_half_step 1 ∧ (0 : ℕ) ≠ 1) ∧
    (∀ n, n < 6 → ∃ k, gd_half_step^[k] n = 0) :=
  ⟨adelic_decode_encode_id, adelic_encode_decode_id, adelic_add_hom, adelic_mul_hom,
    adelic_never_collapses, gd_not_injective, gd_collapses_to_zero⟩

end TDLean.NumberTheory.PAdelicRing
