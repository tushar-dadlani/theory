/-
  TDLean.NumberTheory.GaussianPrimesCorollary

  ORACLE: number-theory/GaussianPrimesCorollary.v

  WHAT THE ROCQ FILE PROVES (mathematically). It works with pairs `(a, b) : ℕ × ℕ` ("GPoint")
  and the quantity `gnorm_sq a b = a² + b²`. Its closed results are:
  * the swap `T (a, b) = (b, a)` is an involution whose fixed points are the pairs `a = b`;
  * small evaluations of `a² + b²` (`(1,1) ↦ 2`, `(1,2) ↦ 5`, `(2,3) ↦ 13`, `(n,n) ↦ 2n²`);
  * `prime_0deg p := p ≥ 2 ∧ ∀ a b, p = a * b → a = 1 ∨ b = 1` holds for 2, 3 and not 4;
  * squares are 0 or 1 mod 4, hence no natural number `≡ 3 (mod 4)` is a sum of two squares.
  Its "Gaussian irreducibility" is a *definition*: `gaussian_irreducible a b` IS
  `prime_0deg (a² + b²)`, so `prime_norm_implies_gaussian_irreducible` is the identity map.

  IDENTIFICATIONS WITH MATHLIB.
  * `GPoint` ↦ `GaussianInt` (`ℤ[i] = Zsqrtd (-1)`) by `toGaussianInt (a, b) = a + b i`;
    `gnorm_sq a b = (toGaussianInt ⟨a, b⟩).norm` (`norm_toGaussianInt`), and `T` is
    `z ↦ i · conj z` (`toGaussianInt_T`).
  * `prime_0deg p ↔ Nat.Prime p` (`prime_0deg_iff`).
  * The multiplicativity the file wants is `Zsqrtd.norm_mul` (`norm_multiplicative_gaussianInt`)
    and, as a polynomial identity over `ℤ`, `brahmagupta_fibonacci_int`.
  * The honest "irreducible" statement: prime norm ⇒ `Irreducible` in `ℤ[i]`
    (`irreducible_of_gaussian_irreducible`); the converse fails
    (`three_irreducible_not_prime_norm`).
  * Splitting: for a prime `p`, `splits_on_diagonal p ↔ p % 4 ≠ 3`
    (`prime_splits_iff`, via `Nat.Prime.sq_add_sq`), and `p % 4 = 3 → Prime (p : ℤ[i])`
    (`prime_mod4_3_prime_in_gaussianInt`, via
    `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`).
  * Ramification of 2: `2 = -i (1 + i)²` in `ℤ[i]` (`two_eq_neg_i_mul_one_add_i_sq`).

  FINDINGS.
  * The two `Admitted` theorems are FALSE as stated, because the Rocq file uses truncated
    natural subtraction (`x - y = 0` when `x < y`):
    - `brahmagupta_fibonacci` fails at `(a, b, c, d) = (0, 1, 1, 1)`: LHS `1 · 2 = 2`, both
      right-hand sides equal `1` (`brahmagupta_fibonacci` proves the negation).
    - `norm_multiplicative` fails at `(1, 1, 1, 2)`: LHS `2 · 5 = 10`, the first disjunct
      `gnorm_sq 3 3 = 18` (that formula has no minus sign at all; it is off by `4abcd`,
      `gnorm_sq_add_add`), the second `gnorm_sq 0 3 = 9`.
    Consequently the "ALL THEOREMS CLOSED" master theorem `primes_corollary_of_gaussian_line`
    (whose conjunct 2 is `norm_multiplicative`) is FALSE; its negation is proved here, and a
    corrected version `primes_corollary_of_gaussian_line_corrected` is proved instead.
    The correct `ℕ` forms hold under the hypotheses `b c ≤ a d` resp. `b d ≤ a c`
    (`brahmagupta_fibonacci_of_le`, `norm_multiplicative_of_le`).
  * `prime_norm_implies_gaussian_irreducible` is `id` (definitional); `factored_norm_implies_
    reducible` likewise only restates that a composite is not `prime_0deg`. Neither says
    anything about factorisation in `ℤ[i]`.
  * `prime_mod4_3_stays_on_0deg` is vacuous: `stays_on_0deg p` (every representation has
    `b = 0`) holds because there are no representations at all; the primality hypothesis is
    unused. The genuine fact (`p` stays prime in `ℤ[i]`) is proved separately.
  * `splits_on_diagonal` is defined but no Rocq theorem mentions it; "primes ≡ 1 (mod 4)
    split" is only illustrated by 5 and 13. Proved here in general (`prime_splits_iff`).
  * `two_ramifies` only says `1² + 1² = 2`; the ramification identity is proved separately.
  * `norm_product_divides` is `a ∣ a * b`.
-/
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace TDLean.NumberTheory.GaussianPrimesCorollary

/-! ## Part 1: points and the swap -/

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : GPoint. -/
structure GPoint where
  gp_a : ℕ
  gp_b : ℕ
  deriving DecidableEq, Repr

/-- ORACLE: GaussianPrimesCorollary.v : on_diagonal. -/
def on_diagonal (p : GPoint) : Prop := p.gp_a = p.gp_b

/-- ORACLE: GaussianPrimesCorollary.v : T (axis swap). -/
def T (p : GPoint) : GPoint := ⟨p.gp_b, p.gp_a⟩

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : T_invol. -/
theorem T_invol (p : GPoint) : T (T p) = p := rfl

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : diagonal_is_fixed_point. -/
theorem diagonal_is_fixed_point (p : GPoint) : T p = p ↔ on_diagonal p := by
  obtain ⟨a, b⟩ := p
  simp only [T, on_diagonal, GPoint.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- The point `(a, b)` as the Gaussian integer `a + b i`. -/
def toGaussianInt (p : GPoint) : GaussianInt := ⟨p.gp_a, p.gp_b⟩

theorem toGaussianInt_injective : Function.Injective toGaussianInt := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toGaussianInt, Zsqrtd.mk.injEq, Nat.cast_inj] at h
  rw [h.1, h.2]

/-- The swap `T` is `z ↦ i · conj z` on `ℤ[i]`. -/
theorem toGaussianInt_T (p : GPoint) :
    toGaussianInt (T p) = ⟨0, 1⟩ * star (toGaussianInt p) := by
  ext <;> simp [toGaussianInt, T]

/-! ## Part 2: the norm -/

/-- ORACLE: GaussianPrimesCorollary.v : gnorm_sq. -/
def gnorm_sq (a b : ℕ) : ℕ := a * a + b * b

/-- `gnorm_sq` is mathlib's norm on `ℤ[i]`. -/
theorem norm_toGaussianInt (a b : ℕ) :
    (toGaussianInt ⟨a, b⟩).norm = (gnorm_sq a b : ℤ) := by
  simp [toGaussianInt, gnorm_sq, Zsqrtd.norm_def]

theorem natAbs_norm_toGaussianInt (a b : ℕ) :
    (toGaussianInt ⟨a, b⟩).norm.natAbs = gnorm_sq a b := by
  rw [norm_toGaussianInt, Int.natAbs_natCast]

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : diagonal_norm. -/
theorem diagonal_norm (n : ℕ) : gnorm_sq n n = 2 * (n * n) := by
  unfold gnorm_sq; ring

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : norm_unit. -/
theorem norm_unit : gnorm_sq 1 0 = 1 := rfl

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : norm_zero. -/
theorem norm_zero : gnorm_sq 0 0 = 0 := rfl

/-! ## Part 3: multiplicativity -/

/-- The Rocq statement of `brahmagupta_fibonacci` (with truncated `ℕ` subtraction). -/
def brahmagupta_fibonacci_statement : Prop :=
  ∀ a b c d : ℕ,
    (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) ∨
    (a * a + b * b) * (c * c + d * d) =
      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : brahmagupta_fibonacci.
  `Admitted` in Rocq, and FALSE: at `(0, 1, 1, 1)` the left side is `2` and both disjuncts'
  right sides are `1` (truncated subtraction kills the `-1`). We prove the negation. -/
theorem brahmagupta_fibonacci : ¬ brahmagupta_fibonacci_statement := fun h =>
  absurd (h 0 1 1 1) (by decide)

/-- The Brahmagupta–Fibonacci identity, both forms, over `ℤ`. -/
theorem brahmagupta_fibonacci_int (a b c d : ℤ) :
    (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) ∧
    (a * a + b * b) * (c * c + d * d) =
      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) :=
  ⟨by ring, by ring⟩

/-- The correct `ℕ` form: the Rocq disjunction holds when one of the subtractions is honest. -/
theorem brahmagupta_fibonacci_of_le (a b c d : ℕ) (h : b * c ≤ a * d ∨ b * d ≤ a * c) :
    (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) ∨
    (a * a + b * b) * (c * c + d * d) =
      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by
  rcases h with h | h
  · left; zify [h]; ring
  · right; zify [h]; ring

/-- The Rocq statement of `norm_multiplicative`. -/
def norm_multiplicative_statement : Prop :=
  ∀ a b c d : ℕ,
    gnorm_sq a b * gnorm_sq c d = gnorm_sq (a * c + b * d) (a * d + b * c) ∨
    gnorm_sq a b * gnorm_sq c d = gnorm_sq (a * c - b * d) (a * d + b * c)

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : norm_multiplicative.
  `Admitted` in Rocq, and FALSE: at `(1, 1, 1, 2)` the left side is `2 · 5 = 10`, while the
  disjuncts give `gnorm_sq 3 3 = 18` and `gnorm_sq 0 3 = 9`. We prove the negation. -/
theorem norm_multiplicative : ¬ norm_multiplicative_statement := fun h =>
  absurd (h 1 1 1 2) (by decide)

/-- Why the first Rocq disjunct is wrong: it overshoots by `4abcd`. -/
theorem gnorm_sq_add_add (a b c d : ℕ) :
    gnorm_sq (a * c + b * d) (a * d + b * c) = gnorm_sq a b * gnorm_sq c d + 4 * a * b * c * d := by
  unfold gnorm_sq; ring

/-- The correct `ℕ` form of the second disjunct (`b d ≤ a c`). -/
theorem norm_multiplicative_of_le (a b c d : ℕ) (h : b * d ≤ a * c) :
    gnorm_sq a b * gnorm_sq c d = gnorm_sq (a * c - b * d) (a * d + b * c) := by
  unfold gnorm_sq; zify [h]; ring

/-- Multiplicativity of the norm on `ℤ[i]` (mathlib's `Zsqrtd.norm_mul`). -/
theorem norm_multiplicative_gaussianInt (z w : GaussianInt) :
    (z * w).norm = z.norm * w.norm := Zsqrtd.norm_mul z w

/-- The product of two points in `ℤ[i]`, in coordinates, and its norm. -/
theorem toGaussianInt_mul_norm (a b c d : ℕ) :
    toGaussianInt ⟨a, b⟩ * toGaussianInt ⟨c, d⟩ =
        ⟨(a * c : ℤ) - b * d, (a * d : ℤ) + b * c⟩ ∧
    ((toGaussianInt ⟨a, b⟩ * toGaussianInt ⟨c, d⟩).norm.natAbs = gnorm_sq a b * gnorm_sq c d) := by
  refine ⟨by ext <;> simp [toGaussianInt]; ring, ?_⟩
  rw [Zsqrtd.norm_mul, Int.natAbs_mul, natAbs_norm_toGaussianInt, natAbs_norm_toGaussianInt]

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : norm_product_divides.
  (Only `x ∣ x * y`.) -/
theorem norm_product_divides (a b c d k : ℕ) (h : gnorm_sq a b * gnorm_sq c d = k) :
    gnorm_sq a b ∣ k := ⟨gnorm_sq c d, h.symm⟩

/-! ## Part 4: primality -/

/-- ORACLE: GaussianPrimesCorollary.v : prime_0deg. -/
def prime_0deg (p : ℕ) : Prop :=
  p ≥ 2 ∧ ∀ a b : ℕ, p = a * b → a = 1 ∨ b = 1

/-- `prime_0deg` is `Nat.Prime` (it is irreducibility in `ℕ`). -/
theorem prime_0deg_iff (p : ℕ) : prime_0deg p ↔ p.Prime := by
  rw [← Nat.irreducible_iff_nat_prime]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
    simpa [Nat.isUnit_iff] using h a b hab
  · intro h
    refine ⟨((Nat.irreducible_iff_nat_prime p).mp h).two_le, fun a b hab => ?_⟩
    simpa [Nat.isUnit_iff] using h.isUnit_or_isUnit hab

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : two_is_prime_0deg. -/
theorem two_is_prime_0deg : prime_0deg 2 := (prime_0deg_iff 2).2 Nat.prime_two

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : three_is_prime_0deg. -/
theorem three_is_prime_0deg : prime_0deg 3 := (prime_0deg_iff 3).2 Nat.prime_three

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : four_not_prime_0deg. -/
theorem four_not_prime_0deg : ¬ prime_0deg 4 := by
  rw [prime_0deg_iff]; norm_num

/-! ## Part 5: "Gaussian irreducibility" -/

/-- ORACLE: GaussianPrimesCorollary.v : gaussian_unit_norm. -/
def gaussian_unit_norm (n : ℕ) : Prop := n = 1

/-- `gaussian_unit_norm` of a norm is mathlib's `IsUnit` in `ℤ[i]`. -/
theorem gaussian_unit_norm_iff (a b : ℕ) :
    gaussian_unit_norm (gnorm_sq a b) ↔ IsUnit (toGaussianInt ⟨a, b⟩) := by
  rw [← Zsqrtd.norm_eq_one_iff, natAbs_norm_toGaussianInt, gaussian_unit_norm]

/-- ORACLE: GaussianPrimesCorollary.v : gaussian_irreducible. By definition this is primality
  of the norm, NOT irreducibility in `ℤ[i]` (see `three_irreducible_not_prime_norm`). -/
def gaussian_irreducible (a b : ℕ) : Prop := prime_0deg (gnorm_sq a b)

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : prime_norm_implies_gaussian_irreducible.
  Definitional (`id`): `gaussian_irreducible a b` is `prime_0deg (gnorm_sq a b)`. The genuine
  statement is `irreducible_of_gaussian_irreducible`. -/
theorem prime_norm_implies_gaussian_irreducible (a b : ℕ) (h : prime_0deg (gnorm_sq a b)) :
    gaussian_irreducible a b := h

/-- Honest version: a point of prime norm is an irreducible element of `ℤ[i]`. -/
theorem irreducible_of_gaussian_irreducible {a b : ℕ} (h : gaussian_irreducible a b) :
    Irreducible (toGaussianInt ⟨a, b⟩) := by
  have hp : (gnorm_sq a b).Prime := (prime_0deg_iff _).1 h
  have hn := natAbs_norm_toGaussianInt a b
  refine ⟨fun hu => ?_, fun x y hxy => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff, hn] at hu
    exact hp.one_lt.ne' hu
  · have hxy' : gnorm_sq a b = x.norm.natAbs * y.norm.natAbs := by
      rw [← hn, hxy, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases h.2 _ _ hxy' with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 h1)
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.1 h1)

/-- The converse fails: `3 = 3 + 0 i` is irreducible in `ℤ[i]` but its norm `9` is not prime. -/
theorem three_irreducible_not_prime_norm :
    Irreducible (toGaussianInt ⟨3, 0⟩) ∧ ¬ gaussian_irreducible 3 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : toGaussianInt ⟨3, 0⟩ = ((3 : ℕ) : GaussianInt) := by
    ext <;> simp [toGaussianInt]
  refine ⟨?_, ?_⟩
  · rw [h3]
    exact ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).2 rfl).irreducible
  · rw [gaussian_irreducible, prime_0deg_iff]; norm_num [gnorm_sq]

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : factored_norm_implies_reducible.
  (Only: a composite number is not `prime_0deg`.) -/
theorem factored_norm_implies_reducible (a b m n : ℕ) (hnorm : gnorm_sq a b = m * n)
    (hm : m > 1) (hn : n > 1) : ¬ gaussian_irreducible a b := by
  rintro ⟨_, h⟩
  rcases h m n hnorm with h | h <;> omega

/-! ## Part 6: the mod 4 structure -/

/-- ORACLE: GaussianPrimesCorollary.v : splits_on_diagonal. -/
def splits_on_diagonal (p : ℕ) : Prop := ∃ a b : ℕ, b > 0 ∧ gnorm_sq a b = p

/-- ORACLE: GaussianPrimesCorollary.v : stays_on_0deg. -/
def stays_on_0deg (p : ℕ) : Prop := ∀ a b : ℕ, gnorm_sq a b = p → b = 0

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : sq_mod4. -/
theorem sq_mod4 (n : ℕ) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  all_goals simp [h]

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : mod4_3_not_sum_of_squares. -/
theorem mod4_3_not_sum_of_squares (p : ℕ) (hp : p % 4 = 3) (a b : ℕ) : gnorm_sq a b ≠ p := by
  intro h
  unfold gnorm_sq at h
  have ha := sq_mod4 a
  have hb := sq_mod4 b
  omega

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : prime_mod4_3_stays_on_0deg.
  VACUOUS: `stays_on_0deg p` holds because `p` has no representation `a² + b²` at all
  (`mod4_3_not_sum_of_squares`); the primality hypothesis is unused. The genuine fact is
  `prime_mod4_3_prime_in_gaussianInt`. -/
theorem prime_mod4_3_stays_on_0deg (p : ℕ) (_hp : prime_0deg p) (hmod : p % 4 = 3) :
    stays_on_0deg p := fun a b h => absurd h (mod4_3_not_sum_of_squares p hmod a b)

/-- A prime `p ≡ 3 (mod 4)` remains prime in `ℤ[i]` (mathlib). -/
theorem prime_mod4_3_prime_in_gaussianInt (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) :
    Prime (p : GaussianInt) :=
  have : Fact p.Prime := ⟨hp⟩
  (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).2 hmod

/-- Fermat's two-squares theorem in the file's language: a prime splits on the diagonal
  (is `a² + b²` with `b > 0`) iff it is not `≡ 3 (mod 4)`. -/
theorem prime_splits_iff (p : ℕ) (hp : p.Prime) : splits_on_diagonal p ↔ p % 4 ≠ 3 := by
  constructor
  · rintro ⟨a, b, _, h⟩ h3
    exact mod4_3_not_sum_of_squares p h3 a b h
  · intro h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exfalso
      have : a ^ 2 = p := by simpa using hab
      exact absurd ((hp.pow_eq_iff).1 this).2 (by norm_num)
    · exact ⟨a, b, hb, by rw [← hab, gnorm_sq]; ring⟩

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : two_ramifies. (Only `1² + 1² = 2`; the
  ramification itself is `two_eq_neg_i_mul_one_add_i_sq`.) -/
theorem two_ramifies : gnorm_sq 1 1 = 2 := rfl

/-- `2 = -i (1 + i)²` in `ℤ[i]`: 2 ramifies. -/
theorem two_eq_neg_i_mul_one_add_i_sq :
    (2 : GaussianInt) = -⟨0, 1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 := by
  ext <;> simp [sq]

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : five_splits. -/
theorem five_splits : gnorm_sq 1 2 = 5 ∧ gnorm_sq 2 1 = 5 := ⟨rfl, rfl⟩

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : five_mod4. -/
theorem five_mod4 : 5 % 4 = 1 := rfl

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : seven_mod4. -/
theorem seven_mod4 : 7 % 4 = 3 := rfl

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : seven_not_sum_of_squares. -/
theorem seven_not_sum_of_squares (a b : ℕ) : gnorm_sq a b ≠ 7 :=
  mod4_3_not_sum_of_squares 7 rfl a b

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : thirteen_splits. -/
theorem thirteen_splits : gnorm_sq 2 3 = 13 := rfl

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : thirteen_mod4. -/
theorem thirteen_mod4 : 13 % 4 = 1 := rfl

/-! ## Part 7: the master corollary -/

/-- The Rocq statement of `primes_corollary_of_gaussian_line`, verbatim. -/
def primes_corollary_of_gaussian_line_statement : Prop :=
  (∀ a b : ℕ, gnorm_sq a b = a * a + b * b) ∧
  norm_multiplicative_statement ∧
  (∀ a b : ℕ, prime_0deg (gnorm_sq a b) → gaussian_irreducible a b) ∧
  (∀ p a b : ℕ, p % 4 = 3 → gnorm_sq a b ≠ p) ∧
  gnorm_sq 1 1 = 2 ∧
  gnorm_sq 1 2 = 5 ∧
  (∀ a b : ℕ, gnorm_sq a b ≠ 7)

/-- ORACLE: number-theory/GaussianPrimesCorollary.v : primes_corollary_of_gaussian_line.
  Closed in Rocq only through the `Admitted` `norm_multiplicative`; FALSE, since its second
  conjunct is `norm_multiplicative_statement`. We prove the negation; see
  `primes_corollary_of_gaussian_line_corrected` for the true version. -/
theorem primes_corollary_of_gaussian_line : ¬ primes_corollary_of_gaussian_line_statement :=
  fun h => norm_multiplicative h.2.1

/-- The corrected master corollary: conjunct 2 replaced by multiplicativity of the norm on
  `ℤ[i]`, conjunct 3 by genuine irreducibility in `ℤ[i]`, plus the full splitting law. -/
theorem primes_corollary_of_gaussian_line_corrected :
    (∀ a b : ℕ, (toGaussianInt ⟨a, b⟩).norm = (gnorm_sq a b : ℤ)) ∧
    (∀ z w : GaussianInt, (z * w).norm = z.norm * w.norm) ∧
    (∀ a b : ℕ, (gnorm_sq a b).Prime → Irreducible (toGaussianInt ⟨a, b⟩)) ∧
    (∀ p a b : ℕ, p % 4 = 3 → gnorm_sq a b ≠ p) ∧
    (∀ p : ℕ, p.Prime → (splits_on_diagonal p ↔ p % 4 ≠ 3)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → Prime (p : GaussianInt)) ∧
    (2 : GaussianInt) = -⟨0, 1⟩ * (⟨1, 1⟩ : GaussianInt) ^ 2 :=
  ⟨norm_toGaussianInt, norm_multiplicative_gaussianInt,
    fun _ _ h => irreducible_of_gaussian_irreducible ((prime_0deg_iff _).2 h),
    fun p a b h => mod4_3_not_sum_of_squares p h a b, prime_splits_iff,
    prime_mod4_3_prime_in_gaussianInt,
    two_eq_neg_i_mul_one_add_i_sq⟩

end TDLean.NumberTheory.GaussianPrimesCorollary
