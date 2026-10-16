/-
  TDLean.NumberTheory.AdelicPadic

  ORACLE: number-theory/adelic_padic.v

  What the Rocq file proves. Over the shared alphabet `Sym3 = {I, N, F}` (here
  `TDLean.NumberTheory.Sym3`, `field_op = Sym3.op`, i.e. `SignType` multiplication):
  * `n % p < p` for `p ≠ 0`;
  * `adele_of n primes` unfolds to its definition `map (fun p => (p, n % p)) primes`;
  * `field_full n` (F if `3 ∣ n`, else I if `2 ∣ n`, else N) has period 6, with the table
    `0 ↦ F, 1 ↦ N, 2 ↦ I, 3 ↦ F, 4 ↦ I, 5 ↦ N`;
  * `prime_axis p` (the same classifier) takes one of three values;
  and one statement (`crt_adelic_iso`) whose conclusion is `True`.
  No adele ring, no `ℚ_p`, no completion and no restricted product occurs in it.

  mathlib identification.
  * `local_residue n p = (n : ZMod p).val` (`local_residue_eq_val`, `ZMod.val_natCast`).
  * `field_full n = classify (n : ZMod 3) (n : ZMod 2)` (`field_full_eq_classify`):
    `field_full` factors through `ZMod 3 × ZMod 2 ≃+* ZMod 6` (`ZMod.chineseRemainder`),
    which is why it is 6-periodic (`field_full_periodic : Function.Periodic field_full 6`).
  * Honest CRT (`crt_adelic_iso_honest`): for coprime `p, q`, agreement mod `p` and mod `q`
    implies agreement mod `p q` (`Nat.modEq_and_modEq_iff_modEq_mul`); the ring
    isomorphism is `ZMod.chineseRemainder : ZMod (p * q) ≃+* ZMod p × ZMod q`
    (`crtEquiv`).
  * Honest "p-adic inverse exists": `Nat.gcd n p = 1 ↔ IsUnit (n : ZMod p)`
    (`padic_inverse_iff`, mathlib's `ZMod.isUnit_iff_coprime`).

  Findings.
  * `crt_adelic_iso` is vacuous: its conclusion is `True`. Worse, the intended CRT
    conclusion `m % (p*q) = n % (p*q)` appears among its hypotheses.
  * `padic_inverse_is_spectral_zero` ignores both hypotheses; its conclusion
    (`prime_axis p` is F, N or I) holds for every element of `Sym3`
    (`padic_inverse_is_spectral_zero` is an instance of `Sym3` exhaustion).
  * `adele_is_diagonal` is `rfl` (unfolding `adele_of`), not a statement about a diagonal.
  * `prime_axis` on primes: 3 ↦ F, 2 ↦ I, every other prime ↦ N (`prime_axis_prime`).
  * `field_full` is not a monoid map `(ℕ, ·) → (Sym3, field_op)`:
    `field_full (1 * 1) = N ≠ I = field_op (field_full 1) (field_full 1)`
    (`field_full_not_mul`), so the "field operation" is not the arithmetic of `field_full`.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Periodic
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.AdelicPadic

open TDLean.NumberTheory (Sym3)
open TDLean.NumberTheory.Sym3

/-- ORACLE: number-theory/adelic_padic.v : field_op (= `TDLean.NumberTheory.Sym3.op`). -/
abbrev field_op := Sym3.op

/-- ORACLE: number-theory/adelic_padic.v : prime_axis, verbatim. -/
def prime_axis (p : ℕ) : Sym3 :=
  if p % 3 = 0 then F else if p % 2 = 0 then I else N

/-- ORACLE: number-theory/adelic_padic.v : local_residue. -/
def local_residue (n p : ℕ) : ℕ := n % p

/-- ORACLE: number-theory/adelic_padic.v : AdeleApprox. -/
abbrev AdeleApprox := List (ℕ × ℕ)

/-- ORACLE: number-theory/adelic_padic.v : adele_of. -/
def adele_of (n : ℕ) (primes : List ℕ) : AdeleApprox :=
  primes.map (fun p => (p, n % p))

/-! ## Theorem 1: local residues -/

/-- ORACLE: number-theory/adelic_padic.v : local_is_field_residue. `Nat.mod_lt`. -/
theorem local_is_field_residue (n p : ℕ) (hp : p ≠ 0) : local_residue n p < p :=
  Nat.mod_lt n (Nat.pos_of_ne_zero hp)

/-- `local_residue n p` is the canonical representative of `n` in `ZMod p`. -/
theorem local_residue_eq_val (n p : ℕ) [NeZero p] : local_residue n p = (n : ZMod p).val :=
  (ZMod.val_natCast p n).symm

/-! ## Theorem 2: CRT -/

/-- ORACLE: number-theory/adelic_padic.v : crt_adelic_iso.
  VACUOUS: the conclusion is `True`. (The intended conclusion is even a hypothesis.)
  See `crt_adelic_iso_honest` and `crtEquiv`. -/
theorem crt_adelic_iso (n p q : ℕ) (_ : p > 0) (_ : q > 0) (_ : Nat.gcd p q = 1)
    (m : ℕ) (_ : m % p = n % p) (_ : m % q = n % q) (_ : m % (p * q) = n % (p * q)) :
    True := trivial

/-- The CRT statement `crt_adelic_iso` intends: for coprime `p, q`, agreeing residues
  mod `p` and mod `q` force agreement mod `p * q`. -/
theorem crt_adelic_iso_honest (n p q : ℕ) (hpq : Nat.gcd p q = 1) (m : ℕ)
    (hp : m % p = n % p) (hq : m % q = n % q) : m % (p * q) = n % (p * q) :=
  (ZModChoiceFree.modEq_and_modEq_iff_modEq_mul hpq).1 ⟨hp, hq⟩

/-- The CRT ring isomorphism (mathlib's `ZMod.chineseRemainder`). -/
def crtEquiv {p q : ℕ} (hpq : Nat.gcd p q = 1) : ZMod (p * q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder hpq

theorem crtEquiv_natCast {p q : ℕ} (hpq : Nat.gcd p q = 1) (n : ℕ) :
    crtEquiv hpq n = ((n : ZMod p), (n : ZMod q)) :=
  map_natCast _ n

/-! ## Theorem 3 -/

/-- ORACLE: number-theory/adelic_padic.v : adele_is_diagonal.
  Definitional unfolding of `adele_of` (proved by `rfl`). -/
theorem adele_is_diagonal (n : ℕ) (primes : List ℕ) :
    adele_of n primes = primes.map (fun p => (p, n % p)) := rfl

/-! ## Theorem 4: period 6 -/

/-- ORACLE: number-theory/adelic_padic.v : field_full, verbatim. -/
def field_full (n : ℕ) : Sym3 :=
  if n % 3 = 0 then F else if n % 2 = 0 then I else N

/-- The classifier on `ZMod 3 × ZMod 2`. -/
def classify (a : ZMod 3) (b : ZMod 2) : Sym3 :=
  if a = 0 then F else if b = 0 then I else N

/-- `field_full` factors through `ZMod 3 × ZMod 2` (≃+* `ZMod 6` by CRT). -/
theorem field_full_eq_classify (n : ℕ) : field_full n = classify (n : ZMod 3) (n : ZMod 2) := by
  simp only [field_full, classify, ZModChoiceFree.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- `field_full` factors through `ZMod 6`. -/
theorem field_full_eq_crt (n : ℕ) :
    field_full n = Function.uncurry classify (crtEquiv (p := 3) (q := 2) rfl (n : ZMod 6)) := by
  rw [crtEquiv_natCast, field_full_eq_classify]; rfl

/-- `field_full` is 6-periodic. -/
theorem field_full_periodic : Function.Periodic field_full 6 := fun n => by
  rw [field_full_eq_classify, field_full_eq_classify]
  have h3 : (6 : ZMod 3) = 0 := by decide
  have h2 : (6 : ZMod 2) = 0 := by decide
  push_cast
  rw [h3, h2, add_zero, add_zero]

/-- ORACLE: number-theory/adelic_padic.v : adelic_period_6. -/
theorem adelic_period_6 (n : ℕ) : field_full n = field_full (n + 6) :=
  (field_full_periodic n).symm

/-! ## Theorem 5 -/

/-- ORACLE: number-theory/adelic_padic.v : padic_inverse_is_spectral_zero.
  Both hypotheses are unused: the conclusion holds for every element of `Sym3`. For what
  the hypothesis `Nat.gcd n p = 1` actually means, see `padic_inverse_iff`. -/
theorem padic_inverse_is_spectral_zero (n p : ℕ) (_ : p > 1) (_ : Nat.gcd n p = 1) :
    prime_axis p = F ∨ prime_axis p = N ∨ prime_axis p = I := by
  cases prime_axis p <;> simp

/-- `n` has an inverse mod `p` iff `gcd n p = 1` (mathlib's `ZMod.isUnit_iff_coprime`). -/
theorem padic_inverse_iff (n p : ℕ) : IsUnit (n : ZMod p) ↔ Nat.gcd n p = 1 :=
  ZModChoiceFree.isUnit_iff_coprime n p

/-- `prime_axis` on primes: `3 ↦ F`, `2 ↦ I`, any other prime `↦ N`. -/
theorem prime_axis_prime {p : ℕ} (hp : p.Prime) :
    prime_axis p = if p = 3 then F else if p = 2 then I else N := by
  unfold prime_axis
  by_cases h3 : p = 3
  · subst h3; rfl
  by_cases h2 : p = 2
  · subst h2; rfl
  have h3' : p % 3 ≠ 0 := fun h =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  have h2' : p % 2 ≠ 0 := fun h =>
    h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  simp [h3, h2, h3', h2']

/-- `prime_axis` and `field_full` are the same function. -/
theorem prime_axis_eq_field_full : prime_axis = field_full := rfl

/-- `field_full` is not multiplicative for `field_op`. -/
theorem field_full_not_mul : field_full (1 * 1) ≠ field_op (field_full 1) (field_full 1) := by
  decide

/-! ## Master theorem -/

/-- ORACLE: number-theory/adelic_padic.v : ADELIC_PADIC_DUALITY.
  Conjunction of: `Sym3` exhaustion for `prime_axis p`, `Nat.mod_lt`, the definition of
  `adele_of`, 6-periodicity of `field_full`, and its table on `0..5`. -/
theorem ADELIC_PADIC_DUALITY :
    (∀ p, prime_axis p = I ∨ prime_axis p = N ∨ prime_axis p = F) ∧
    (∀ n p, p > 0 → local_residue n p < p) ∧
    (∀ n primes, adele_of n primes = primes.map (fun p => (p, n % p))) ∧
    (∀ n, field_full n = field_full (n + 6)) ∧
    (field_full 0 = F ∧ field_full 1 = N ∧ field_full 2 = I ∧ field_full 3 = F ∧
      field_full 4 = I ∧ field_full 5 = N) :=
  ⟨fun p => by cases prime_axis p <;> simp,
    fun n p hp => local_is_field_residue n p (Nat.pos_iff_ne_zero.1 hp),
    adele_is_diagonal, adelic_period_6, by decide⟩

end TDLean.NumberTheory.AdelicPadic
