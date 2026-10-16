/-
  TDLean.NumberTheory.AxialPrimalityConjecture

  ORACLE: number-theory/axial_primality_conjecture.v

  WHAT IS PROVED. Despite the name, the file contains no conjecture: every statement is a
  closed theorem about residues of the numbers `Fₙ = 2^(2^n) + 1` and `Mₚ = 2^p - 1`
  (natural-number subtraction) modulo 3, 4 and 12:

  * `fermat_mod12` : `n ≥ 1 → Fₙ % 12 = 5`;
  * `mersenne_mod12` : `p ≥ 3 → p odd → Mₚ % 12 = 7` (no primality hypothesis on `p`);
  * `primality_interior` : every prime `p > 3` has `p % 3 ≠ 0` and `p % 4 ∈ {1, 3}`;
  * `axial_symmetry`, `fermat_mersenne_dual` : the "reflection" `(a, b) ↦ (-a, -b)` on
    `ℤ/3 × ℤ/4` sends `(2, 1)` to `(1, 3)`, hence `Fₙ ≡ -Mₚ (mod 12)`;
  * `axial_distance` facts on the residue-circle distance `dist3 + dist4`.

  MATHLIB IDENTIFICATIONS.
  * Coq `divides d n := ∃ k, n = d * k` is *definitionally* `d ∣ n` on `ℕ`, and Coq
    `is_prime` is `Nat.Prime` (`is_prime_iff`).
  * `axial_pos n = ((n : ZMod 3).val, (n : ZMod 4).val)` (`axial_pos_eq_val`); the CRT
    lemmas `crt_unique`/`crt_compute` are the injectivity half of
    `ZMod.chineseRemainder : ZMod 12 ≃+* ZMod 3 × ZMod 4` (`axial_crt`).
  * `reflect3 a = (-(a : ZMod 3)).val`, `reflect4 b = (-(b : ZMod 4)).val`
    (`reflect3_eq_neg`, `reflect4_eq_neg`): the "reflection" is negation.
  * Honest form of the duality: `(Fₙ : ZMod 12) = 5`, `(Mₚ : ZMod 12) = 7`, and
    `(Fₙ : ZMod 12) + (Mₚ : ZMod 12) = 0` (`fermat_add_mersenne_zmod12`).

  FINDINGS.
  1. The header lists `mersenne_mod3` and `mersenne_mod4` (items 9, 10); no such theorems
     exist in the Coq file (their content is `pow2_mod3_odd` / `pow2_mod4_ge2`).
  2. Header item 11 says "for odd primes p ≥ 3"; the theorem only assumes `p` odd, `p ≥ 3`.
     Nothing in the file uses primality of `Fₙ` or `Mₚ`: all Fermat/Mersenne statements
     are about every `Fₙ` (n ≥ 1) and every `Mₚ` (p odd ≥ 3), prime or not.
  3. `fermat_mersenne_dual` is commented "If both are prime"; there is no primality
     hypothesis — it is a residue identity.
  4. `axial_dist_minimum` ("stable positions have dist ≥ 2", "both positions achieve the
     minimum"): in fact *every* stable `n` (not only `n < 12`) has axial distance exactly
     2 (`axial_distance_of_stable`), so 5 and 7 are not distinguished by it at all — all
     four stable residues 1, 5, 7, 11 have distance 2. And distance 2 is not
     characteristic of stability either (`axial_distance 6 = 2`, 6 unstable).
  5. `is_stable n ↔ Nat.Coprime n 12` (`is_stable_iff_coprime`): "stable" means unit mod 12.
  6. `refined_axial_conjecture` is a conjunction of the above theorems; no open statement.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

namespace TDLean.NumberTheory.AxialPrimalityConjecture

/-! ## Section 0 — infrastructure -/

/-- ORACLE: axial_primality_conjecture.v : is_stable. -/
def is_stable (n : ℕ) : Prop :=
  n % 3 ≠ 0 ∧ (n % 4 = 1 ∨ n % 4 = 3)

/-- ORACLE: axial_primality_conjecture.v : divides (definitionally `d ∣ n`). -/
def divides (d n : ℕ) : Prop := ∃ k, n = d * k

/-- ORACLE: axial_primality_conjecture.v : is_prime. -/
def is_prime (p : ℕ) : Prop :=
  p ≥ 2 ∧ ∀ d, divides d p → d = 1 ∨ d = p

theorem divides_iff (d n : ℕ) : divides d n ↔ d ∣ n := Iff.rfl

/-- Coq's `is_prime` is mathlib's `Nat.Prime`. -/
theorem is_prime_iff (p : ℕ) : is_prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]; rfl

/-- `is_stable` means "unit modulo 12". -/
theorem is_stable_iff_coprime (n : ℕ) : is_stable n ↔ Nat.Coprime n 12 := by
  unfold is_stable
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  have h3 : n % 3 = n % 12 % 3 := (Nat.mod_mod_of_dvd n (by decide)).symm
  have h4 : n % 4 = n % 12 % 4 := (Nat.mod_mod_of_dvd n (by decide)).symm
  rw [h3, h4]
  have : n % 12 < 12 := Nat.mod_lt _ (by decide)
  generalize n % 12 = r at this ⊢
  revert r; decide

/-! ## Section 1 — the orthogonal axes -/

/-- ORACLE: number-theory/axial_primality_conjecture.v : axes_orthogonal. -/
theorem axes_orthogonal : Nat.gcd 3 4 = 1 := rfl

/-- ORACLE: number-theory/axial_primality_conjecture.v : crt3. -/
theorem crt3 (n : ℕ) : n % 3 = (n % 12) % 3 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-theory/axial_primality_conjecture.v : crt4. -/
theorem crt4 (n : ℕ) : n % 4 = (n % 12) % 4 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-theory/axial_primality_conjecture.v : crt_unique. -/
theorem crt_unique (r s : ℕ) (hr : r < 12) (hs : s < 12)
    (h3 : r % 3 = s % 3) (h4 : r % 4 = s % 4) : r = s := by
  omega

/-- ORACLE: number-theory/axial_primality_conjecture.v : crt_compute. -/
theorem crt_compute (x r : ℕ) (hr : r < 12)
    (h3 : x % 3 = r % 3) (h4 : x % 4 = r % 4) : x % 12 = r := by
  omega

/-- The CRT lemmas are mathlib's `ZMod.chineseRemainder` for `12 = 3 * 4`. -/
theorem axial_crt (x : ℕ) :
    ZMod.chineseRemainder (m := 3) (n := 4) (by decide) (x : ZMod 12) =
      ((x : ZMod 3), (x : ZMod 4)) := by
  rw [map_natCast]; ext <;> simp

/-! ## Section 2 — powers of 2 -/

/-- ORACLE: number-theory/axial_primality_conjecture.v : pow2_mod3_even. -/
theorem pow2_mod3_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, (by decide : 2 ^ 2 % 3 = 1), Nat.one_pow]

/-- ORACLE: number-theory/axial_primality_conjecture.v : pow2_mod3_odd. -/
theorem pow2_mod3_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow2_mod3_even]

/-- ORACLE: number-theory/axial_primality_conjecture.v : pow2_mod4_ge2. -/
theorem pow2_mod4_ge2 (k : ℕ) (hk : k ≥ 2) : 2 ^ k % 4 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.pow_add, (by decide : 2 ^ 2 = 4)]; exact Nat.mul_mod_left _ _

/-! ## Section 3 — subtraction helpers -/

/-- ORACLE: number-theory/axial_primality_conjecture.v : sub1_mod3. -/
theorem sub1_mod3 (x : ℕ) (hx : x ≥ 2) (h : x % 3 = 2) : (x - 1) % 3 = 1 := by
  omega

/-- ORACLE: number-theory/axial_primality_conjecture.v : sub1_mod4. -/
theorem sub1_mod4 (x : ℕ) (hx : x ≥ 4) (h : x % 4 = 0) : (x - 1) % 4 = 3 := by
  omega

/-! ## Section 4 — Fermat numbers -/

/-- ORACLE: number-theory/axial_primality_conjecture.v : pow2_even. -/
theorem pow2_even (n : ℕ) (hn : n ≥ 1) : ∃ k, 2 ^ n = 2 * k :=
  ⟨2 ^ (n - 1), by rw [← pow_succ']; congr 1; omega⟩

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_exp_ge2. -/
theorem fermat_exp_ge2 (n : ℕ) (hn : n ≥ 1) : 2 ^ n ≥ 2 := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_mod3. -/
theorem fermat_mod3 (n : ℕ) (hn : n ≥ 1) : 2 ^ (2 ^ n) % 3 = 1 := by
  obtain ⟨k, hk⟩ := pow2_even n hn
  rw [hk]; exact pow2_mod3_even k

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_mod4. -/
theorem fermat_mod4 (n : ℕ) (hn : n ≥ 1) : 2 ^ (2 ^ n) % 4 = 0 :=
  pow2_mod4_ge2 _ (fermat_exp_ge2 n hn)

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_mod12.
  Every Fermat number `Fₙ`, `n ≥ 1` (prime or not), is `≡ 5 (mod 12)`. -/
theorem fermat_mod12 (n : ℕ) (hn : n ≥ 1) : (2 ^ (2 ^ n) + 1) % 12 = 5 := by
  have h3 := fermat_mod3 n hn
  have h4 := fermat_mod4 n hn
  omega

/-! ## Section 5 — Mersenne numbers -/

private theorem odd_ge3_facts (p : ℕ) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    2 ^ p % 3 = 2 ∧ 2 ^ p % 4 = 0 ∧ 2 ^ p ≥ 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  refine ⟨pow2_mod3_odd k, pow2_mod4_ge2 _ (by omega), ?_⟩
  calc 8 = 2 ^ 3 := rfl
    _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) hp

/-- ORACLE: number-theory/axial_primality_conjecture.v : mersenne_mod12.
  The Coq header says "for odd primes p ≥ 3"; the hypothesis is only `p` odd, `p ≥ 3`. -/
theorem mersenne_mod12 (p : ℕ) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    (2 ^ p - 1) % 12 = 7 := by
  obtain ⟨h3, h4, h8⟩ := odd_ge3_facts p hp hodd
  omega

/-! ## Section 6 — axial positions -/

/-- ORACLE: axial_primality_conjecture.v : axial_pos. -/
def axial_pos (n : ℕ) : ℕ × ℕ := (n % 3, n % 4)

/-- `axial_pos` is the pair of canonical representatives in `ZMod 3 × ZMod 4`. -/
theorem axial_pos_eq_val (n : ℕ) :
    axial_pos n = ((n : ZMod 3).val, (n : ZMod 4).val) := by
  simp [axial_pos, ZMod.val_natCast]

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_axial_pos. -/
theorem fermat_axial_pos (n : ℕ) (hn : n ≥ 1) : axial_pos (2 ^ (2 ^ n) + 1) = (2, 1) := by
  have h3 := fermat_mod3 n hn
  have h4 := fermat_mod4 n hn
  simp only [axial_pos, Prod.mk.injEq]; omega

/-- ORACLE: number-theory/axial_primality_conjecture.v : mersenne_axial_pos. -/
theorem mersenne_axial_pos (p : ℕ) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    axial_pos (2 ^ p - 1) = (1, 3) := by
  obtain ⟨h3, h4, h8⟩ := odd_ge3_facts p hp hodd
  simp only [axial_pos, Prod.mk.injEq]; omega

/-! ## Section 7 — axial symmetry (= negation in `ZMod 3 × ZMod 4`) -/

/-- ORACLE: axial_primality_conjecture.v : reflect3. -/
def reflect3 (a : ℕ) : ℕ := (3 - a % 3) % 3

/-- ORACLE: axial_primality_conjecture.v : reflect4. -/
def reflect4 (b : ℕ) : ℕ := (4 - b % 4) % 4

/-- `reflect3` is negation in `ZMod 3`. -/
theorem reflect3_eq_neg (a : ℕ) : reflect3 a = (-(a : ZMod 3)).val := by
  rw [← ZMod.natCast_mod a 3, reflect3]
  have : a % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases a % 3 <;> rfl

/-- `reflect4` is negation in `ZMod 4`. -/
theorem reflect4_eq_neg (b : ℕ) : reflect4 b = (-(b : ZMod 4)).val := by
  rw [← ZMod.natCast_mod b 4, reflect4]
  have : b % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases b % 4 <;> rfl

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_reflects_to_mersenne. -/
theorem fermat_reflects_to_mersenne : (reflect3 2, reflect4 1) = (1, 3) := rfl

/-- ORACLE: number-theory/axial_primality_conjecture.v : mersenne_reflects_to_fermat. -/
theorem mersenne_reflects_to_fermat : (reflect3 1, reflect4 3) = (2, 1) := rfl

/-- ORACLE: number-theory/axial_primality_conjecture.v : axial_symmetry.
  A closed computation: `-(2,1) = (1,3)` and `-(1,3) = (2,1)` in `ℤ/3 × ℤ/4`. -/
theorem axial_symmetry :
    (reflect3 (2, 1).1, reflect4 (2, 1).2) = (1, 3) ∧
    (reflect3 (1, 3).1, reflect4 (1, 3).2) = (2, 1) := ⟨rfl, rfl⟩

/-! ## Section 8 — axial distance -/

/-- ORACLE: axial_primality_conjecture.v : dist3. -/
def dist3 (n : ℕ) : ℕ := let r := n % 3; if r ≤ 1 then r else 3 - r

/-- ORACLE: axial_primality_conjecture.v : dist4. -/
def dist4 (n : ℕ) : ℕ := let r := n % 4; if r ≤ 2 then r else 4 - r

/-- ORACLE: axial_primality_conjecture.v : axial_distance. -/
def axial_distance (n : ℕ) : ℕ := dist3 n + dist4 n

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_axial_dist. -/
theorem fermat_axial_dist : axial_distance 5 = 2 := rfl

/-- ORACLE: number-theory/axial_primality_conjecture.v : mersenne_axial_dist. -/
theorem mersenne_axial_dist : axial_distance 7 = 2 := rfl

/-- Honest version of `axial_dist_minimum`: every stable `n` (no bound `n < 12`) has
  axial distance *exactly* 2. So the "minimum" is attained by all of 1, 5, 7, 11. -/
theorem axial_distance_of_stable (n : ℕ) (h : is_stable n) : axial_distance n = 2 := by
  obtain ⟨h3, h4⟩ := h
  unfold axial_distance dist3 dist4
  have : n % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize n % 3 = r at this h3 ⊢
  cases h4 with
  | inl h4 => rw [h4]; revert r; decide
  | inr h4 => rw [h4]; revert r; decide

/-- Distance 2 does not characterise stability: `6` is unstable with distance 2. -/
theorem axial_distance_two_not_stable : axial_distance 6 = 2 ∧ ¬ is_stable 6 := by
  refine ⟨rfl, ?_⟩; unfold is_stable; decide

/-- ORACLE: number-theory/axial_primality_conjecture.v : axial_dist_minimum.
  Stated for `r < 12` only; it holds for all `n`, with equality
  (`axial_distance_of_stable`). -/
theorem axial_dist_minimum (r : ℕ) (_hr : r < 12)
    (h : r % 3 ≠ 0 ∧ (r % 4 = 1 ∨ r % 4 = 3)) : axial_distance r ≥ 2 :=
  (axial_distance_of_stable r h).ge

/-! ## Section 9 — stability -/

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_stable.
  (No primality of `Fₙ` is assumed or used.) -/
theorem fermat_stable (n : ℕ) (hn : n ≥ 1) : is_stable (2 ^ (2 ^ n) + 1) := by
  have h3 := fermat_mod3 n hn
  have h4 := fermat_mod4 n hn
  unfold is_stable; omega

/-- ORACLE: number-theory/axial_primality_conjecture.v : mersenne_stable.
  (No primality of `p` or `Mₚ` is assumed or used.) -/
theorem mersenne_stable (p : ℕ) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    is_stable (2 ^ p - 1) := by
  obtain ⟨h3, h4, h8⟩ := odd_ge3_facts p hp hodd
  unfold is_stable; omega

/-! ## Section 10 — primes > 3 -/

/-- Mathlib form: a prime `p > 3` is coprime to 12. -/
theorem prime_gt3_coprime_12 (p : ℕ) (hp : p.Prime) (h : p > 3) : Nat.Coprime p 12 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  rw [h12, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by decide)]
  refine ⟨(Nat.coprime_primes hp Nat.prime_two).2 (by omega),
    (Nat.coprime_primes hp Nat.prime_three).2 (by omega)⟩

/-- ORACLE: number-theory/axial_primality_conjecture.v : primality_interior. -/
theorem primality_interior (p : ℕ) (hp : is_prime p) (h : p > 3) :
    p % 3 ≠ 0 ∧ (p % 4 = 1 ∨ p % 4 = 3) :=
  (is_stable_iff_coprime p).2 (prime_gt3_coprime_12 p ((is_prime_iff p).1 hp) h)

/-- ORACLE: number-theory/axial_primality_conjecture.v : fermat_mersenne_dual.
  The Coq comment says "If both are prime"; there is no primality hypothesis. -/
theorem fermat_mersenne_dual (n p : ℕ) (hn : n ≥ 1) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    (reflect3 (axial_pos (2 ^ (2 ^ n) + 1)).1, reflect4 (axial_pos (2 ^ (2 ^ n) + 1)).2) =
      axial_pos (2 ^ p - 1) := by
  rw [fermat_axial_pos n hn, mersenne_axial_pos p hp hodd]; rfl

/-- Honest form of the duality: `Fₙ ≡ -Mₚ (mod 12)` for every `n ≥ 1` and odd `p ≥ 3`. -/
theorem fermat_add_mersenne_zmod12 (n p : ℕ) (hn : n ≥ 1) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    ((2 ^ (2 ^ n) + 1 : ℕ) : ZMod 12) + ((2 ^ p - 1 : ℕ) : ZMod 12) = 0 := by
  rw [← ZMod.natCast_mod (2 ^ (2 ^ n) + 1), fermat_mod12 n hn,
    ← ZMod.natCast_mod (2 ^ p - 1), mersenne_mod12 p hp hodd]
  decide

/-! ## Section 11 — the packaged statement -/

/-- ORACLE: number-theory/axial_primality_conjecture.v : refined_axial_conjecture.
  A conjunction of the theorems above; nothing in it is conjectural. -/
theorem refined_axial_conjecture :
    Nat.gcd 3 4 = 1 ∧
    (∀ n, n ≥ 1 → (2 ^ (2 ^ n) + 1) % 12 = 5) ∧
    (∀ p, p ≥ 3 → p % 2 = 1 → (2 ^ p - 1) % 12 = 7) ∧
    (axial_distance 5 = 2 ∧ axial_distance 7 = 2) ∧
    ((reflect3 2, reflect4 1) = (1, 3) ∧ (reflect3 1, reflect4 3) = (2, 1)) ∧
    (∀ p, is_prime p → p > 3 → is_stable p) ∧
    (∀ n, n ≥ 1 → is_stable (2 ^ (2 ^ n) + 1)) ∧
    (∀ p, p ≥ 3 → p % 2 = 1 → is_stable (2 ^ p - 1)) :=
  ⟨axes_orthogonal, fermat_mod12, mersenne_mod12, ⟨fermat_axial_dist, mersenne_axial_dist⟩,
    ⟨fermat_reflects_to_mersenne, mersenne_reflects_to_fermat⟩, primality_interior,
    fermat_stable, mersenne_stable⟩

end TDLean.NumberTheory.AxialPrimalityConjecture
