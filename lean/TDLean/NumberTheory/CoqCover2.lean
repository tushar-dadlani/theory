/-
  TDLean.NumberTheory.CoqCover2 — accounting for the unnamed results of six
  `number-systems/` files (phase 2 of the Coq → Lean migration):
  `arithmetic_field_conjecture.v`, `NaturalField.v`, `div_mod_field.v`,
  `QInterval.v`, `RInterval.v`, `LinAlgInterval.v`.

  Dispositions: `docs/migration/dispositions/number-systems.tsv`.

  Findings (re-checked against the Rocq source):
  * `arithmetic_field_conjecture.v` proves, under the name "conjecture", the
    elementary fact that primes `> 3` are `≡ 1, 5, 7, 11 (mod 12)` and that this
    residue set is multiplicatively closed. All 33 results are true; ported.
  * `NaturalField.v`'s "field" is `ℤ/1 × ℤ/2 × ℤ/3` (≅ ℤ/6, not a field); its
    lemmas are finite checks, ported by case analysis. The coinductive `CoNat`
    has no Lean counterpart (bisimulation reflexivity/symmetry not ported).
  * `div_mod_field.v` is division with remainder by 2 and 8 read off `n mod 6`
    and `n mod 72`; all true, proved by `omega`.
  * `QInterval.v` / `RInterval.v` / `LinAlgInterval.v` are facts about `(0,1]`
    over ℚ and ℝ. Two classical axioms appear: `classic_q`/`classic_r`
    (excluded middle, used only for `P ∪ Pᶜ = univ`) and `RInterval.v :
    Axiom Q_dense_in_R`, which is true: `Q_dense_in_interval` is proved here
    from mathlib's `exists_rat_btwn`. Several headlines restate each other
    (`axiom_justified` = `interval_predicates_eq_derived`, …).

  Axiom tier: the ℕ sections are `omega`/`decide` proofs; the ℚ/ℝ sections use
  mathlib's ordered fields and depend on `Classical.choice` like all of
  mathlib's `ℝ`. Tiers are pinned in `TDLean/Audit/NumberTheoryCover2.lean`.
-/
import TDLean.NumberTheory.DiagonalPrimalityConjecture
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TDLean.NumberTheory.CoqCover2

/-! ## `arithmetic_field_conjecture.v` -/
namespace AFC

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : mod_multiple -/
theorem mod_multiple (k n : ℕ) : (k * n) % n = 0 := Nat.mul_mod_left k n

abbrev in_V0 (n : ℕ) : Prop := n % 4 = 0
abbrev in_V1 (n : ℕ) : Prop := n % 4 = 1
abbrev in_V2 (n : ℕ) : Prop := n % 4 = 2
abbrev in_V3 (n : ℕ) : Prop := n % 4 = 3

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : vacuum_total -/
theorem vacuum_total (n : ℕ) : in_V0 n ∨ in_V1 n ∨ in_V2 n ∨ in_V3 n := by
  unfold in_V0 in_V1 in_V2 in_V3; omega

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : vacuum_exclusive -/
theorem vacuum_exclusive (n : ℕ) :
    ¬ (in_V0 n ∧ in_V1 n) ∧ ¬ (in_V0 n ∧ in_V2 n) ∧ ¬ (in_V0 n ∧ in_V3 n) ∧
    ¬ (in_V1 n ∧ in_V2 n) ∧ ¬ (in_V1 n ∧ in_V3 n) ∧ ¬ (in_V2 n ∧ in_V3 n) := by
  unfold in_V0 in_V1 in_V2 in_V3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : square_mod4 -/
theorem square_mod4 (n : ℕ) : n * n % 4 = 0 ∨ n * n % 4 = 1 := by
  rw [Nat.mul_mod]
  have h : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize n % 4 = r at h ⊢
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;> subst h <;> decide

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : squares_in_vacuum -/
theorem squares_in_vacuum (n : ℕ) : in_V0 (n * n) ∨ in_V1 (n * n) := square_mod4 n

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : two_self_annihilates -/
theorem two_self_annihilates : in_V0 (2 * 2) := rfl

abbrev in_A0 (n : ℕ) : Prop := n % 3 = 0
abbrev in_A1 (n : ℕ) : Prop := n % 3 = 1
abbrev in_A2 (n : ℕ) : Prop := n % 3 = 2

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : attractor_total -/
theorem attractor_total (n : ℕ) : in_A0 n ∨ in_A1 n ∨ in_A2 n := by
  unfold in_A0 in_A1 in_A2; omega

/-- `1` has no additive inverse in ℕ (the Rocq name "attractor_no_inverse" says no more).
ORACLE: number-systems/arithmetic_field_conjecture.v : attractor_no_inverse -/
theorem attractor_no_inverse : ¬ ∃ n : ℕ, 1 + n = 0 :=
  fun ⟨n, h⟩ => Nat.succ_ne_zero n ((Nat.add_comm n 1).trans h)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : attractor_has_inv -/
theorem attractor_has_inv : (1 * 1) % 3 = 1 ∧ (2 * 2) % 3 = 1 := ⟨rfl, rfl⟩

abbrev is_stable (n : ℕ) : Prop := n % 3 ≠ 0 ∧ (n % 4 = 1 ∨ n % 4 = 3)

def is_stable_bool (n : ℕ) : Bool :=
  !(n % 3 == 0) && (n % 4 == 1 || n % 4 == 3)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_bool_spec -/
theorem stable_bool_spec (n : ℕ) : is_stable_bool n = true ↔ is_stable n := by
  simp [is_stable_bool, is_stable]

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : mod12_mod3 -/
theorem mod12_mod3 (n : ℕ) : n % 3 = (n % 12) % 3 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : mod12_mod4 -/
theorem mod12_mod4 (n : ℕ) : n % 4 = (n % 12) % 4 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : field_factorizes -/
theorem field_factorizes : (12 : ℕ) = 4 * 3 := rfl

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_small_fwd -/
theorem stable_small_fwd (r : ℕ) (hr : r < 12) (h3 : r % 3 ≠ 0)
    (h4 : r % 4 = 1 ∨ r % 4 = 3) : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
  omega

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_small_bwd -/
theorem stable_small_bwd (r : ℕ) (hr : r < 12) (h : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    r % 3 ≠ 0 ∧ (r % 4 = 1 ∨ r % 4 = 3) := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_iff_mod12 -/
theorem stable_iff_mod12 (n : ℕ) :
    is_stable n ↔ (n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) := by
  unfold is_stable
  constructor
  · intro h; omega
  · intro h; constructor <;> omega

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : V1_mul_V1 -/
theorem V1_mul_V1 (a b : ℕ) (ha : in_V1 a) (hb : in_V1 b) : in_V1 (a * b) := by
  unfold in_V1 at *; rw [Nat.mul_mod, ha, hb]

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : V3_mul_V3 -/
theorem V3_mul_V3 (a b : ℕ) (ha : in_V3 a) (hb : in_V3 b) : in_V1 (a * b) := by
  unfold in_V1 in_V3 at *; rw [Nat.mul_mod, ha, hb]

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : V1_mul_V3 -/
theorem V1_mul_V3 (a b : ℕ) (ha : in_V1 a) (hb : in_V3 b) : in_V3 (a * b) := by
  unfold in_V1 in_V3 at *; rw [Nat.mul_mod, ha, hb]

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : mod3_integral_domain -/
theorem mod3_integral_domain (a b : ℕ) (h : (a * b) % 3 = 0) : a % 3 = 0 ∨ b % 3 = 0 := by
  rw [Nat.mul_mod] at h
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  generalize a % 3 = x at *
  generalize b % 3 = y at *
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;>
  first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_mul_closed -/
theorem stable_mul_closed (a b : ℕ) (ha : is_stable a) (hb : is_stable b) :
    is_stable (a * b) := by
  obtain ⟨ha3, ha4⟩ := ha
  obtain ⟨hb3, hb4⟩ := hb
  refine ⟨fun h => ?_, ?_⟩
  · rcases mod3_integral_domain a b h with h' | h'
    · exact ha3 h'
    · exact hb3 h'
  · rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4
    · exact Or.inl (V1_mul_V1 a b ha4 hb4)
    · exact Or.inr (V1_mul_V3 a b ha4 hb4)
    · exact Or.inr (by rw [Nat.mul_comm]; exact V1_mul_V3 b a hb4 ha4)
    · exact Or.inl (V3_mul_V3 a b ha4 hb4)

abbrev divides (d n : ℕ) : Prop := ∃ k, n = d * k

abbrev is_prime (p : ℕ) : Prop := p ≥ 2 ∧ ∀ d, divides d p → d = 1 ∨ d = p

private theorem small_div_aux {d p : ℕ} (hd : 1 < d) (hdp : d ≤ 3) (h : p > 3) :
    d = 1 ∨ d = p → False
  | .inl h' => absurd h' (Nat.ne_of_gt hd)
  | .inr h' => absurd (h' ▸ hdp : p ≤ 3) (Nat.not_le_of_lt h)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : prime_gt3_not_even -/
theorem prime_gt3_not_even (p : ℕ) (hp : is_prime p) (h : p > 3) : ¬ divides 2 p :=
  fun hd => small_div_aux (by decide) (by decide) h (hp.2 2 hd)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : prime_gt3_not_div3 -/
theorem prime_gt3_not_div3 (p : ℕ) (hp : is_prime p) (h : p > 3) : ¬ divides 3 p :=
  fun hd => small_div_aux (by decide) (by decide) h (hp.2 3 hd)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : prime_gt3_odd -/
theorem prime_gt3_odd (p : ℕ) (hp : is_prime p) (h : p > 3) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hne := prime_gt3_not_even p hp h
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h0 | h1 | h2 | h3
  · exact absurd ⟨p / 2, by omega⟩ hne
  · exact Or.inl h1
  · exact absurd ⟨p / 2, by omega⟩ hne
  · exact Or.inr h3

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : prime_gt3_not_A0 -/
theorem prime_gt3_not_A0 (p : ℕ) (hp : is_prime p) (h : p > 3) : p % 3 ≠ 0 :=
  fun h0 => prime_gt3_not_div3 p hp h ⟨p / 3, by omega⟩

/-- Primes `> 3` are `≡ 1, 5, 7, 11 (mod 12)` (the Rocq "arithmetic field conjecture", a theorem).
ORACLE: number-systems/arithmetic_field_conjecture.v : AFC_I -/
theorem AFC_I (p : ℕ) (hp : is_prime p) (h : p > 3) : is_stable p :=
  ⟨prime_gt3_not_A0 p hp h, prime_gt3_odd p hp h⟩

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : product_of_primes -/
theorem product_of_primes (p q : ℕ) (hp : is_prime p) (hq : is_prime q) (hp3 : p > 3)
    (hq3 : q > 3) : is_stable (p * q) :=
  stable_mul_closed p q (AFC_I p hp hp3) (AFC_I q hq hq3)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : two_not_stable -/
theorem two_not_stable : ¬ is_stable 2 := by decide

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : three_not_stable -/
theorem three_not_stable : ¬ is_stable 3 := by decide

private theorem not_even_aux (k : ℕ) : (2 * k) % 4 = 1 ∨ (2 * k) % 4 = 3 → False
  | .inl h => by omega
  | .inr h => by omega

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_no_even_factor -/
theorem stable_no_even_factor (n : ℕ) (hn : is_stable n) : ¬ divides 2 n :=
  fun ⟨k, hk⟩ => not_even_aux k (hk ▸ hn.2)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_no_3_factor -/
theorem stable_no_3_factor (n : ℕ) (hn : is_stable n) : ¬ divides 3 n :=
  fun ⟨k, hk⟩ => hn.1 (hk ▸ Nat.mul_mod_right 3 k)

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_pow -/
theorem stable_pow (n k : ℕ) (hn : is_stable n) (hk : k ≥ 1) : is_stable (n ^ k) := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact hn
    · rw [Nat.pow_succ]; exact stable_mul_closed _ _ (ih hpos) hn

private theorem two_three_or_gt (p : ℕ) (h : p ≥ 2) : p = 2 ∨ p = 3 ∨ p > 3 := by
  rcases p with _ | _ | _ | _ | p
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by omega))

/-- ORACLE: number-systems/arithmetic_field_conjecture.v : stable_prime_factor_gt3 -/
theorem stable_prime_factor_gt3 (n p : ℕ) (hs : is_stable n) (hp : is_prime p)
    (hd : divides p n) : p > 3 := by
  obtain ⟨hge, _⟩ := hp
  rcases two_three_or_gt p hge with h | h | h
  · subst h; exact absurd hd (stable_no_even_factor n hs)
  · subst h; exact absurd hd (stable_no_3_factor n hs)
  · exact h

end AFC

/-! ## `NaturalField.v`: positions in `ℤ/1 × ℤ/2 × ℤ/3` -/
namespace NatField

inductive Mod1 | zero1 deriving DecidableEq
inductive Mod2 | zero2 | one2 deriving DecidableEq
inductive Mod3 | zero3 | one3 | two3 deriving DecidableEq

open Mod1 Mod2 Mod3

def succ_mod1 : Mod1 → Mod1
  | zero1 => zero1
def succ_mod2 : Mod2 → Mod2
  | zero2 => one2
  | one2 => zero2
def succ_mod3 : Mod3 → Mod3
  | zero3 => one3
  | one3 => two3
  | two3 => zero3

structure FieldPos where
  f1 : Mod1
  f2 : Mod2
  f3 : Mod3

def field_origin : FieldPos := ⟨zero1, zero2, zero3⟩

def field_succ (p : FieldPos) : FieldPos :=
  ⟨succ_mod1 p.f1, succ_mod2 p.f2, succ_mod3 p.f3⟩

/-- ORACLE: number-systems/NaturalField.v : mod2_period2 -/
theorem mod2_period2 (x : Mod2) : succ_mod2 (succ_mod2 x) = x := by cases x <;> rfl

/-- ORACLE: number-systems/NaturalField.v : mod3_period3 -/
theorem mod3_period3 (x : Mod3) : succ_mod3 (succ_mod3 (succ_mod3 x)) = x := by
  cases x <;> rfl

/-- ORACLE: number-systems/NaturalField.v : mod1_fixed -/
theorem mod1_fixed (x : Mod1) : succ_mod1 x = x := by cases x; rfl

/-- ORACLE: number-systems/NaturalField.v : field_period6_mod2 -/
theorem field_period6_mod2 (p : FieldPos) :
    (field_succ (field_succ (field_succ (field_succ (field_succ (field_succ p)))))).f2
      = p.f2 := by
  rcases p with ⟨a, b, c⟩; cases b <;> rfl

/-- ORACLE: number-systems/NaturalField.v : field_period6_mod3 -/
theorem field_period6_mod3 (p : FieldPos) :
    (field_succ (field_succ (field_succ (field_succ (field_succ (field_succ p)))))).f3
      = p.f3 := by
  rcases p with ⟨a, b, c⟩; cases c <;> rfl

/-- ORACLE: number-systems/NaturalField.v : period6_full -/
theorem period6_full (p : FieldPos) :
    (field_succ (field_succ (field_succ (field_succ (field_succ (field_succ p)))))).f2
      = p.f2 ∧
    (field_succ (field_succ (field_succ (field_succ (field_succ (field_succ p)))))).f3
      = p.f3 :=
  ⟨field_period6_mod2 p, field_period6_mod3 p⟩

abbrev on_diagonal_A (p : FieldPos) : Prop := p.f2 = one2 ∧ p.f3 = one3
abbrev on_diagonal_B (p : FieldPos) : Prop := p.f2 = one2 ∧ p.f3 = two3
abbrev on_prime_diagonal (p : FieldPos) : Prop := on_diagonal_A p ∨ on_diagonal_B p

/-- ORACLE: number-systems/NaturalField.v : origin_not_on_diagonal -/
theorem origin_not_on_diagonal : ¬ on_prime_diagonal field_origin := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h

/-- ORACLE: number-systems/NaturalField.v : pos1_on_diagonal_A -/
theorem pos1_on_diagonal_A : on_diagonal_A (field_succ field_origin) := ⟨rfl, rfl⟩

/-- ORACLE: number-systems/NaturalField.v : pos5_on_diagonal_B -/
theorem pos5_on_diagonal_B :
    on_diagonal_B (field_succ (field_succ (field_succ (field_succ (field_succ
      field_origin))))) := ⟨rfl, rfl⟩

/-- ORACLE: number-systems/NaturalField.v : pos2_not_on_diagonal -/
theorem pos2_not_on_diagonal : ¬ on_prime_diagonal (field_succ (field_succ field_origin)) := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h

/-- ORACLE: number-systems/NaturalField.v : pos3_not_on_diagonal -/
theorem pos3_not_on_diagonal :
    ¬ on_prime_diagonal (field_succ (field_succ (field_succ field_origin))) := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

/-- ORACLE: number-systems/NaturalField.v : pos4_not_on_diagonal -/
theorem pos4_not_on_diagonal :
    ¬ on_prime_diagonal (field_succ (field_succ (field_succ (field_succ field_origin)))) := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h

/-- ORACLE: number-systems/NaturalField.v : diagonals_exclusive -/
theorem diagonals_exclusive (p : FieldPos) (hA : on_diagonal_A p) (hB : on_diagonal_B p) :
    False := by
  have h := hA.2.symm.trans hB.2
  cases h

structure FieldDist where
  d2 : Mod2
  d3 : Mod3

def sub_mod2 : Mod2 → Mod2 → Mod2
  | zero2, zero2 => zero2
  | one2, one2 => zero2
  | zero2, one2 => one2
  | one2, zero2 => one2

def sub_mod3 : Mod3 → Mod3 → Mod3
  | zero3, zero3 => zero3
  | one3, one3 => zero3
  | two3, two3 => zero3
  | one3, zero3 => one3
  | two3, one3 => one3
  | zero3, two3 => one3
  | two3, zero3 => two3
  | zero3, one3 => two3
  | one3, two3 => two3

def field_dist (p q : FieldPos) : FieldDist :=
  ⟨sub_mod2 p.f2 q.f2, sub_mod3 p.f3 q.f3⟩

/-- ORACLE: number-systems/NaturalField.v : field_dist_refl_mod2 -/
theorem field_dist_refl_mod2 (p : FieldPos) : (field_dist p p).d2 = zero2 := by
  rcases p with ⟨a, b, c⟩; cases b <;> rfl

/-- ORACLE: number-systems/NaturalField.v : field_dist_refl_mod3 -/
theorem field_dist_refl_mod3 (p : FieldPos) : (field_dist p p).d3 = zero3 := by
  rcases p with ⟨a, b, c⟩; cases c <;> rfl

/-- ORACLE: number-systems/NaturalField.v : field_dist_sym_mod2 -/
theorem field_dist_sym_mod2 (p q : FieldPos) : (field_dist p q).d2 = (field_dist q p).d2 := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨a', b', c'⟩
  cases b <;> cases b' <;> rfl

/-- ORACLE: number-systems/NaturalField.v : field_dist_sym_mod3_zero -/
theorem field_dist_sym_mod3_zero (p q : FieldPos) :
    (field_dist p q).d3 = zero3 ↔ (field_dist q p).d3 = zero3 := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨a', b', c'⟩
  cases c <;> cases c' <;> first | exact Iff.rfl | (constructor <;> intro h <;> cases h)

/-- ORACLE: number-systems/NaturalField.v : dist_zero_mod2 -/
theorem dist_zero_mod2 (p q : FieldPos) (h : (field_dist p q).d2 = zero2) : p.f2 = q.f2 := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨a', b', c'⟩
  cases b <;> cases b' <;> first | rfl | cases h

/-- ORACLE: number-systems/NaturalField.v : dist_zero_mod3 -/
theorem dist_zero_mod3 (p q : FieldPos) (h : (field_dist p q).d3 = zero3) : p.f3 = q.f3 := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨a', b', c'⟩
  cases c <;> cases c' <;> first | rfl | cases h

/-- ORACLE: number-systems/NaturalField.v : field_succ_preserves_mod1 -/
theorem field_succ_preserves_mod1 (p : FieldPos) (_h : p.f1 = zero1) :
    (field_succ p).f1 = zero1 := by
  rcases p with ⟨a, b, c⟩; cases a; rfl

/-- ORACLE: number-systems/NaturalField.v : pos1_mod1 pos2_mod1 origin_returns_mod2 origin_returns_mod3 -/
theorem natField_origin_table :
    (field_succ field_origin).f1 = zero1 ∧
    (field_succ (field_succ field_origin)).f1 = zero1 ∧
    (field_succ (field_succ (field_succ (field_succ (field_succ (field_succ
      field_origin)))))).f2 = zero2 ∧
    (field_succ (field_succ (field_succ (field_succ (field_succ (field_succ
      field_origin)))))).f3 = zero3 :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev is_origin (p : FieldPos) : Prop := p.f1 = zero1 ∧ p.f2 = zero2 ∧ p.f3 = zero3

/-- ORACLE: number-systems/NaturalField.v : field_origin_is_origin -/
theorem field_origin_is_origin : is_origin field_origin := ⟨rfl, rfl, rfl⟩

/-- ORACLE: number-systems/NaturalField.v : origin_unique -/
theorem origin_unique (p : FieldPos) (h : is_origin p) : p = field_origin := by
  rcases p with ⟨a, b, c⟩
  obtain ⟨h1, h2, h3⟩ := h
  cases a; subst h2; subst h3; rfl

end NatField

/-! ## `div_mod_field.v` -/
namespace DivMod

/-- The fourteen numeric spot checks of `div_mod_field.v`.
ORACLE: number-systems/div_mod_field.v : check_mod_0 check_mod_1 check_mod_6 check_mod_7 check_mod_13 check_div_0 check_div_1 check_div_6 check_div_7 check_div_13 check_diag_0 check_diag_1 check_diag_7 check_diag_13 -/
theorem div_mod_checks :
    0 % 3 = (0 % 6) % 3 ∧ 1 % 3 = (1 % 6) % 3 ∧ 6 % 3 = (6 % 6) % 3 ∧
    7 % 3 = (7 % 6) % 3 ∧ 13 % 3 = (13 % 6) % 3 ∧
    (0 / 2) % 3 = (0 % 6) / 2 ∧ (1 / 2) % 3 = (1 % 6) / 2 ∧ (6 / 2) % 3 = (6 % 6) / 2 ∧
    (7 / 2) % 3 = (7 % 6) / 2 ∧ (13 / 2) % 3 = (13 % 6) / 2 ∧
    0 % 6 = 2 * (0 / 2 % 3) + 0 % 2 ∧ 1 % 6 = 2 * (1 / 2 % 3) + 1 % 2 ∧
    7 % 6 = 2 * (7 / 2 % 3) + 7 % 2 ∧ 13 % 6 = 2 * (13 / 2 % 3) + 13 % 2 := by
  decide

/-- ORACLE: number-systems/div_mod_field.v : period_check -/
theorem period_check (r : ℕ) (_hr : r < 6) :
    r % 3 = (r % 6) % 3 ∧ (r / 2) % 3 = (r % 6) / 2 := by
  constructor <;> omega

/-- Same statement as `DiagonalPrimalityConjecture.crt3`.
ORACLE: number-systems/div_mod_field.v : mod_lives_on_mod3 -/
theorem mod_lives_on_mod3 (n : ℕ) : n % 3 = (n % 6) % 3 :=
  TDLean.NumberTheory.DiagonalPrimalityConjecture.crt3 n

/-- ORACLE: number-systems/div_mod_field.v : att_stable -/
theorem att_stable (n : ℕ) : n % 3 = (n % 6) % 3 := mod_lives_on_mod3 n

/-- ORACLE: number-systems/div_mod_field.v : div_gen_finite -/
theorem div_gen_finite (r : ℕ) (hr : r < 6) : (r / 2) % 3 = r / 2 := by omega

/-- ORACLE: number-systems/div_mod_field.v : div_lives_on_mod2 -/
theorem div_lives_on_mod2 (n : ℕ) : (n / 2) % 3 = (n % 6) / 2 := by omega

/-- ORACLE: number-systems/div_mod_field.v : gen_maps_to_div -/
theorem gen_maps_to_div (n : ℕ) : (n / 2) % 3 = ((n % 6) / 2) := div_lives_on_mod2 n

/-- ORACLE: number-systems/div_mod_field.v : diagonal_encodes_div_mod -/
theorem diagonal_encodes_div_mod (n : ℕ) : n % 6 = 2 * ((n / 2) % 3) + n % 2 := by omega

/-- ORACLE: number-systems/div_mod_field.v : mod3_period6 -/
theorem mod3_period6 (n : ℕ) (_h : n % 3 = (n % 6) % 3) :
    (n + 6) % 3 = ((n + 6) % 6) % 3 :=
  mod_lives_on_mod3 (n + 6)

/-- ORACLE: number-systems/div_mod_field.v : mod_lives_on_mod9 -/
theorem mod_lives_on_mod9 (n : ℕ) : n % 9 = (n % 72) % 9 :=
  (Nat.mod_mod_of_dvd n (by decide)).symm

/-- ORACLE: number-systems/div_mod_field.v : div_lives_on_mod8 -/
theorem div_lives_on_mod8 (n : ℕ) : (n / 8) % 9 = (n % 72) / 8 := by omega

/-- ORACLE: number-systems/div_mod_field.v : diagonal72_encodes_div_mod -/
theorem diagonal72_encodes_div_mod (n : ℕ) : n % 72 = 8 * ((n / 8) % 9) + n % 8 := by omega

/-- ORACLE: number-systems/div_mod_field.v : div_mod_field_theorem -/
theorem div_mod_field_theorem :
    (∀ n : ℕ, n % 3 = (n % 6) % 3) ∧
    (∀ n : ℕ, (n / 2) % 3 = (n % 6) / 2) ∧
    (∀ n : ℕ, n % 6 = 2 * ((n / 2) % 3) + n % 2) ∧
    (∀ n : ℕ, n % 9 = (n % 72) % 9) ∧
    (∀ n : ℕ, (n / 8) % 9 = (n % 72) / 8) ∧
    (∀ n : ℕ, n % 72 = 8 * ((n / 8) % 9) + n % 8) :=
  ⟨mod_lives_on_mod3, div_lives_on_mod2, diagonal_encodes_div_mod, mod_lives_on_mod9,
    div_lives_on_mod8, diagonal72_encodes_div_mod⟩

end DivMod

/-! ## `QInterval.v`: `(0,1]` over ℚ -/
namespace QInt

abbrev q_in_interval (q : ℚ) : Prop := 0 < q ∧ q ≤ 1

/-- ORACLE: number-systems/QInterval.v : half_in_interval third_in_interval one_q_in_interval zero_q_not_in_interval three_halves_not_in_interval -/
theorem q_interval_table :
    q_in_interval (1 / 2) ∧ q_in_interval (1 / 3) ∧ q_in_interval 1 ∧
    ¬ q_in_interval 0 ∧ ¬ q_in_interval (3 / 2) := by
  norm_num [q_in_interval]

def Q_midpoint (q1 q2 : ℚ) : ℚ := (q1 + q2) / 2

/-- ORACLE: number-systems/QInterval.v : Q_midpoint_between -/
theorem Q_midpoint_between (q1 q2 : ℚ) (h : q1 < q2) :
    q1 < Q_midpoint q1 q2 ∧ Q_midpoint q1 q2 < q2 := by
  unfold Q_midpoint; constructor <;> linarith

/-- ORACLE: number-systems/QInterval.v : Q_midpoint_pos -/
theorem Q_midpoint_pos (q1 q2 : ℚ) (h1 : 0 < q1) (h2 : 0 < q2) : 0 < Q_midpoint q1 q2 := by
  unfold Q_midpoint; linarith

/-- ORACLE: number-systems/QInterval.v : Q_midpoint_le_1 -/
theorem Q_midpoint_le_1 (q1 q2 : ℚ) (h1 : q1 ≤ 1) (h2 : q2 ≤ 1) : Q_midpoint q1 q2 ≤ 1 := by
  unfold Q_midpoint; linarith

/-- ORACLE: number-systems/QInterval.v : q_density -/
theorem q_density (q1 q2 : ℚ) (h1 : q_in_interval q1) (h2 : q_in_interval q2) (h : q1 < q2) :
    q_in_interval (Q_midpoint q1 q2) ∧ q1 < Q_midpoint q1 q2 ∧ Q_midpoint q1 q2 < q2 :=
  ⟨⟨Q_midpoint_pos q1 q2 h1.1 h2.1, Q_midpoint_le_1 q1 q2 h1.2 h2.2⟩,
    Q_midpoint_between q1 q2 h⟩

/-- Lean's `funext` + `propext`.
ORACLE: number-systems/QInterval.v : q_pred_extensionality -/
theorem q_pred_extensionality (P1 P2 : ℚ → Prop) (h : ∀ q, P1 q ↔ P2 q) : P1 = P2 :=
  funext fun q => propext (h q)

/-! The predicate algebra on `ℚ → Prop` is mathlib's Boolean algebra `Set ℚ`. -/

/-- ORACLE: number-systems/QInterval.v : q_inter_idempotent -/
theorem q_inter_idempotent (P : Set ℚ) : P ∩ P = P := Set.inter_self P
/-- ORACLE: number-systems/QInterval.v : q_union_idempotent -/
theorem q_union_idempotent (P : Set ℚ) : P ∪ P = P := Set.union_self P
/-- ORACLE: number-systems/QInterval.v : q_inter_full_r -/
theorem q_inter_full_r (P : Set ℚ) : P ∩ Set.univ = P := Set.inter_univ P
/-- ORACLE: number-systems/QInterval.v : q_union_empty_r -/
theorem q_union_empty_r (P : Set ℚ) : P ∪ ∅ = P := Set.union_empty P
/-- ORACLE: number-systems/QInterval.v : q_inter_empty_r -/
theorem q_inter_empty_r (P : Set ℚ) : P ∩ ∅ = ∅ := Set.inter_empty P
/-- ORACLE: number-systems/QInterval.v : q_union_full_r -/
theorem q_union_full_r (P : Set ℚ) : P ∪ Set.univ = Set.univ := Set.union_univ P
/-- Rocq uses `Axiom classic_q` (excluded middle) here; mathlib's lemma is classical too.
ORACLE: number-systems/QInterval.v : q_union_complement -/
theorem q_union_complement (P : Set ℚ) : P ∪ Pᶜ = Set.univ := Set.union_compl_self P
/-- ORACLE: number-systems/QInterval.v : q_inter_complement -/
theorem q_inter_complement (P : Set ℚ) : P ∩ Pᶜ = ∅ :=
  Set.ext fun _ => ⟨fun h => h.2 h.1, False.elim⟩
/-- ORACLE: number-systems/QInterval.v : q_inter_comm -/
theorem q_inter_comm (P R : Set ℚ) : P ∩ R = R ∩ P := Set.inter_comm P R
/-- ORACLE: number-systems/QInterval.v : q_union_comm -/
theorem q_union_comm (P R : Set ℚ) : P ∪ R = R ∪ P := Set.union_comm P R

abbrev q_interval_neg (q : ℚ) : Prop := ¬ (q ≤ 0) ∧ q ≤ 1

/-- ORACLE: number-systems/QInterval.v : q_interval_equiv -/
theorem q_interval_equiv (q : ℚ) : q_in_interval q ↔ q_interval_neg q :=
  ⟨fun h => ⟨not_le.2 h.1, h.2⟩, fun h => ⟨not_le.1 h.1, h.2⟩⟩

/-- ORACLE: number-systems/QInterval.v : q_interval_eq -/
theorem q_interval_eq : q_in_interval = q_interval_neg :=
  q_pred_extensionality _ _ q_interval_equiv

/-- ORACLE: number-systems/QInterval.v : Q2R_0 Q2R_1 -/
theorem Q2R_01 : ((0 : ℚ) : ℝ) = 0 ∧ ((1 : ℚ) : ℝ) = 1 := ⟨Rat.cast_zero, Rat.cast_one⟩

/-- ORACLE: number-systems/QInterval.v : q_real_interval_agree -/
theorem q_real_interval_agree (q : ℚ) :
    q_in_interval q ↔ (0 < (q : ℝ) ∧ (q : ℝ) ≤ 1) := by
  constructor
  · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

end QInt

/-! ## `RInterval.v` and `LinAlgInterval.v`: `(0,1]` over ℝ

Coq's `Reals` notions are mirrored literally (`is_upper_bound`, `bound`, `is_lub`)
on predicates `ℝ → Prop`. -/
namespace RInt

abbrev in_interval_conj (x : ℝ) : Prop := 0 < x ∧ x ≤ 1
abbrev in_interval_alt (x : ℝ) : Prop := ¬ (x ≤ 0) ∧ x ≤ 1

def is_upper_bound (S : ℝ → Prop) (m : ℝ) : Prop := ∀ x, S x → x ≤ m
def bound (S : ℝ → Prop) : Prop := ∃ m, is_upper_bound S m
def is_lub (S : ℝ → Prop) (m : ℝ) : Prop :=
  is_upper_bound S m ∧ ∀ b, is_upper_bound S b → m ≤ b

/-- Helper (the content of `IntervalEquiv.v : interval_predicates_equiv`). -/
theorem in_interval_conj_iff_alt (x : ℝ) : in_interval_conj x ↔ in_interval_alt x :=
  ⟨fun h => ⟨not_le.2 h.1, h.2⟩, fun h => ⟨not_le.1 h.1, h.2⟩⟩

/-- Lean's `funext` + `propext`: the axiom of `IntervalEquiv.v` is not needed.
ORACLE: number-systems/RInterval.v : r_pred_extensionality -/
theorem r_pred_extensionality (P Q : ℝ → Prop) (h : ∀ x, P x ↔ Q x) : P = Q :=
  funext fun x => propext (h x)

/-- ORACLE: number-systems/RInterval.v : interval_predicates_eq_derived -/
theorem interval_predicates_eq_derived : in_interval_conj = in_interval_alt :=
  r_pred_extensionality _ _ in_interval_conj_iff_alt

abbrev subset_of_interval (S : ℝ → Prop) : Prop := ∀ x, S x → in_interval_conj x

/-- ORACLE: number-systems/RInterval.v : interval_bounded_by_1 -/
theorem interval_bounded_by_1 (S : ℝ → Prop) (h : subset_of_interval S) :
    is_upper_bound S 1 :=
  fun x hx => (h x hx).2

/-- ORACLE: number-systems/RInterval.v : interval_subset_bound -/
theorem interval_subset_bound (S : ℝ → Prop) (h : subset_of_interval S) : bound S :=
  ⟨1, interval_bounded_by_1 S h⟩

/-- Completeness of `ℝ` restricted to `(0,1]` (mathlib `Real.exists_isLUB`).
ORACLE: number-systems/RInterval.v : interval_completeness -/
theorem interval_completeness (S : ℝ → Prop) (hsub : subset_of_interval S)
    (hne : ∃ x, S x) : ∃ m, is_lub S m ∧ m ≤ 1 := by
  obtain ⟨x0, hx0⟩ := hne
  have hbdd : BddAbove (setOf S) := ⟨1, fun x hx => (hsub x hx).2⟩
  obtain ⟨m, hm⟩ := Real.exists_isLUB (s := setOf S) ⟨x0, hx0⟩ hbdd
  refine ⟨m, ⟨fun x hx => hm.1 hx, fun b hb => hm.2 (fun x hx => hb x hx)⟩, ?_⟩
  exact hm.2 (fun x hx => (hsub x hx).2)

/-- ORACLE: number-systems/RInterval.v : interval_sup_positive -/
theorem interval_sup_positive (S : ℝ → Prop) (hsub : subset_of_interval S)
    (hne : ∃ x, S x) (m : ℝ) (hm : is_lub S m) : 0 < m := by
  obtain ⟨x, hx⟩ := hne
  exact lt_of_lt_of_le (hsub x hx).1 (hm.1 x hx)

/-- ORACLE: number-systems/RInterval.v : interval_sup_in_interval -/
theorem interval_sup_in_interval (S : ℝ → Prop) (hsub : subset_of_interval S)
    (hne : ∃ x, S x) (m : ℝ) (hm : is_lub S m) : in_interval_conj m :=
  ⟨interval_sup_positive S hsub hne m hm, hm.2 1 (interval_bounded_by_1 S hsub)⟩

/-- ORACLE: number-systems/RInterval.v : interval_dense_R -/
theorem interval_dense_R (r1 r2 : ℝ) (h1 : in_interval_conj r1) (h2 : in_interval_conj r2)
    (h : r1 < r2) : ∃ r, in_interval_conj r ∧ r1 < r ∧ r < r2 :=
  ⟨(r1 + r2) / 2, ⟨by linarith [h1.1], by linarith [h2.2]⟩, by linarith, by linarith⟩

/-- Rocq proves this from `Axiom Q_dense_in_R` (true: mathlib's `exists_rat_btwn`).
ORACLE: number-systems/RInterval.v : Q_dense_in_interval -/
theorem Q_dense_in_interval (r : ℝ) (hr : in_interval_conj r) (eps : ℝ) (he : eps > 0) :
    ∃ q : ℚ, QInt.q_in_interval q ∧ (q : ℝ) < r ∧ r - q < eps := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (r - eps) < r from
    max_lt hr.1 (by linarith))
  have h0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have h1 : (q : ℝ) ≤ 1 := le_trans hq2.le hr.2
  refine ⟨q, ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩, hq2, ?_⟩
  linarith [le_max_right 0 (r - eps)]

/-- ORACLE: number-systems/RInterval.v : r_inter_idempotent -/
theorem r_inter_idempotent (P : Set ℝ) : P ∩ P = P := Set.inter_self P
/-- ORACLE: number-systems/RInterval.v : r_union_idempotent -/
theorem r_union_idempotent (P : Set ℝ) : P ∪ P = P := Set.union_self P
/-- ORACLE: number-systems/RInterval.v : r_inter_full -/
theorem r_inter_full (P : Set ℝ) : P ∩ Set.univ = P := Set.inter_univ P
/-- ORACLE: number-systems/RInterval.v : r_union_empty -/
theorem r_union_empty (P : Set ℝ) : P ∪ ∅ = P := Set.union_empty P
/-- ORACLE: number-systems/RInterval.v : r_inter_empty -/
theorem r_inter_empty (P : Set ℝ) : P ∩ ∅ = ∅ := Set.inter_empty P
/-- ORACLE: number-systems/RInterval.v : r_union_full -/
theorem r_union_full (P : Set ℝ) : P ∪ Set.univ = Set.univ := Set.union_univ P
/-- Rocq uses `Axiom classic_r` (excluded middle) here.
ORACLE: number-systems/RInterval.v : r_union_complement -/
theorem r_union_complement (P : Set ℝ) : P ∪ Pᶜ = Set.univ := Set.union_compl_self P
/-- ORACLE: number-systems/RInterval.v : r_inter_complement -/
theorem r_inter_complement (P : Set ℝ) : P ∩ Pᶜ = ∅ := Set.inter_compl_self P
/-- ORACLE: number-systems/RInterval.v : r_inter_comm -/
theorem r_inter_comm (P Q : Set ℝ) : P ∩ Q = Q ∩ P := Set.inter_comm P Q
/-- ORACLE: number-systems/RInterval.v : r_union_comm -/
theorem r_union_comm (P Q : Set ℝ) : P ∪ Q = Q ∪ P := Set.union_comm P Q

/-- ORACLE: number-systems/RInterval.v : nat_R_interval -/
theorem nat_R_interval (n : ℕ) : (0 < (n : ℝ) ∧ (n : ℝ) ≤ 1) ↔ n = 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    have a : 0 < n := by exact_mod_cast h0
    have b : n ≤ 1 := by exact_mod_cast h1
    omega
  · rintro rfl; norm_num

abbrev inv_naturals (x : ℝ) : Prop := ∃ n : ℕ, n ≥ 1 ∧ x = (n : ℝ)⁻¹
abbrev inv_naturals_in_interval (x : ℝ) : Prop := inv_naturals x ∧ in_interval_conj x

/-- ORACLE: number-systems/RInterval.v : inv_nat_in_interval -/
theorem inv_nat_in_interval (n : ℕ) (hn : n ≥ 1) : in_interval_conj ((n : ℝ)⁻¹) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨inv_pos.2 (lt_of_lt_of_le one_pos h1), inv_le_one_of_one_le₀ h1⟩

/-- ORACLE: number-systems/RInterval.v : inv_naturals_upper_bound -/
theorem inv_naturals_upper_bound : is_upper_bound inv_naturals_in_interval 1 :=
  fun _ h => h.2.2

/-- ORACLE: number-systems/RInterval.v : inv_naturals_lub -/
theorem inv_naturals_lub : is_lub inv_naturals_in_interval 1 :=
  ⟨inv_naturals_upper_bound, fun b hb =>
    hb 1 ⟨⟨1, le_rfl, by norm_num⟩, one_pos, le_rfl⟩⟩

/-- ORACLE: number-systems/RInterval.v : axiom_is_theorem -/
theorem axiom_is_theorem (hext : ∀ P Q : ℝ → Prop, (∀ x, P x ↔ Q x) → P = Q) :
    in_interval_conj = in_interval_alt :=
  hext _ _ in_interval_conj_iff_alt

/-! ### `LinAlgInterval.v` -/

/-- The vector-space axioms of `ℝ` over itself, as Rocq lists them (mathlib's ring laws).
ORACLE: number-systems/LinAlgInterval.v : vs_add_comm vs_add_assoc vs_add_zero vs_add_inv vs_scale_assoc vs_scale_one vs_scale_dist_add vs_scale_dist_scalar -/
theorem vs_axioms :
    (∀ x y : ℝ, x + y = y + x) ∧ (∀ x y z : ℝ, x + (y + z) = (x + y) + z) ∧
    (∀ x : ℝ, x + 0 = x) ∧ (∀ x : ℝ, x + -x = 0) ∧
    (∀ a b x : ℝ, a * (b * x) = (a * b) * x) ∧ (∀ x : ℝ, 1 * x = x) ∧
    (∀ a x y : ℝ, a * (x + y) = a * x + a * y) ∧ (∀ a b x : ℝ, (a + b) * x = a * x + b * x) :=
  ⟨add_comm, fun x y z => (add_assoc x y z).symm, add_zero, add_neg_cancel,
    fun a b x => (mul_assoc a b x).symm, one_mul, mul_add, add_mul⟩

def bounded_above (S : ℝ → Prop) : Prop := ∃ M, ∀ x, S x → x ≤ M
def bounded_below (S : ℝ → Prop) : Prop := ∃ m, ∀ x, S x → m ≤ x
def bounded (S : ℝ → Prop) : Prop := bounded_above S ∧ bounded_below S

/-- ORACLE: number-systems/LinAlgInterval.v : interval_bounded_above -/
theorem interval_bounded_above : bounded_above in_interval_conj := ⟨1, fun _ h => h.2⟩

/-- ORACLE: number-systems/LinAlgInterval.v : interval_sup_is_1 -/
theorem interval_sup_is_1 : is_lub in_interval_conj 1 :=
  ⟨fun _ h => h.2, fun _ hb => hb 1 ⟨one_pos, le_rfl⟩⟩

/-- ORACLE: number-systems/LinAlgInterval.v : interval_bounded_below -/
theorem interval_bounded_below : bounded_below in_interval_conj := ⟨0, fun _ h => h.1.le⟩

/-- ORACLE: number-systems/LinAlgInterval.v : interval_bounded -/
theorem interval_bounded : bounded in_interval_conj :=
  ⟨interval_bounded_above, interval_bounded_below⟩

/-- ORACLE: number-systems/LinAlgInterval.v : witness_above -/
theorem witness_above : in_interval_conj 1 := ⟨one_pos, le_rfl⟩

/-- ORACLE: number-systems/LinAlgInterval.v : witness_below -/
theorem witness_below (x : ℝ) (hx : in_interval_conj x) :
    in_interval_conj (x / 2) ∧ x / 2 < x :=
  ⟨⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, by linarith [hx.1]⟩

/-- ORACLE: number-systems/LinAlgInterval.v : inf_witness -/
theorem inf_witness (lb : ℝ) (hlb : lb > 0) : ∃ x, in_interval_conj x ∧ x < lb := by
  refine ⟨min (lb / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), ?_⟩, ?_⟩
  · exact le_trans (min_le_right _ _) (by norm_num)
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- ORACLE: number-systems/LinAlgInterval.v : interval_inf_is_0 -/
theorem interval_inf_is_0 :
    (∀ x, in_interval_conj x → 0 ≤ x) ∧
    (∀ lb, (∀ x, in_interval_conj x → lb ≤ x) → lb ≤ 0) := by
  refine ⟨fun _ h => h.1.le, fun lb hlb => ?_⟩
  by_contra hc
  obtain ⟨x, hx, hlt⟩ := inf_witness lb (lt_of_not_ge hc)
  linarith [hlb x hx]

/-- ORACLE: number-systems/LinAlgInterval.v : inf_not_attained -/
theorem inf_not_attained : ¬ in_interval_conj 0 := fun h => lt_irrefl 0 h.1

abbrev scaled_interval (c x : ℝ) : Prop := ∃ y, in_interval_conj y ∧ x = c * y

/-- ORACLE: number-systems/LinAlgInterval.v : scaled_bounded_above -/
theorem scaled_bounded_above (c : ℝ) (hc : c > 0) : bounded_above (scaled_interval c) := by
  refine ⟨c, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  have := mul_le_mul_of_nonneg_left hy.2 hc.le
  linarith

/-- ORACLE: number-systems/LinAlgInterval.v : scaled_sup -/
theorem scaled_sup (c : ℝ) (hc : c > 0) : is_lub (scaled_interval c) c := by
  refine ⟨?_, fun b hb => hb c ⟨1, ⟨one_pos, le_rfl⟩, (mul_one c).symm⟩⟩
  rintro x ⟨y, hy, rfl⟩
  have := mul_le_mul_of_nonneg_left hy.2 hc.le
  linarith

/-- ORACLE: number-systems/LinAlgInterval.v : scaled_bounded -/
theorem scaled_bounded (c : ℝ) (hc : c > 0) : bounded (scaled_interval c) := by
  refine ⟨scaled_bounded_above c hc, 0, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  exact (mul_pos hc hy.1).le

/-- ORACLE: number-systems/LinAlgInterval.v : scaled_zero -/
theorem scaled_zero (x : ℝ) (h : scaled_interval 0 x) : x = 0 := by
  obtain ⟨y, _, rfl⟩ := h
  exact zero_mul y

/-- ORACLE: number-systems/LinAlgInterval.v : scaled_neg_bounded_above -/
theorem scaled_neg_bounded_above (c : ℝ) (hc : c < 0) : bounded_above (scaled_interval c) := by
  refine ⟨0, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  exact (mul_neg_of_neg_of_pos hc hy.1).le

abbrev translated_interval (t x : ℝ) : Prop := ∃ y, in_interval_conj y ∧ x = y + t

/-- ORACLE: number-systems/LinAlgInterval.v : translated_bounded_above -/
theorem translated_bounded_above (t : ℝ) : bounded_above (translated_interval t) := by
  refine ⟨1 + t, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  linarith [hy.2]

/-- ORACLE: number-systems/LinAlgInterval.v : translated_sup -/
theorem translated_sup (t : ℝ) : is_lub (translated_interval t) (1 + t) := by
  refine ⟨?_, fun b hb => hb (1 + t) ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩⟩
  rintro x ⟨y, hy, rfl⟩
  linarith [hy.2]

abbrev affine_image (a b x : ℝ) : Prop := ∃ y, in_interval_conj y ∧ x = a * y + b

/-- ORACLE: number-systems/LinAlgInterval.v : affine_bounded_above -/
theorem affine_bounded_above (a b : ℝ) : bounded_above (affine_image a b) := by
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨a + b, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    have := mul_le_mul_of_nonneg_left hy.2 ha
    linarith
  · refine ⟨b, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    have := mul_neg_of_neg_of_pos ha hy.1
    linarith

/-- ORACLE: number-systems/LinAlgInterval.v : affine_sup_positive -/
theorem affine_sup_positive (a b : ℝ) (ha : a > 0) : is_lub (affine_image a b) (a + b) := by
  refine ⟨?_, fun m hm => ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    have := mul_le_mul_of_nonneg_left hy.2 ha.le
    linarith
  · have := hm (a * 1 + b) ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
    linarith

/-- ORACLE: number-systems/LinAlgInterval.v : interval_convex -/
theorem interval_convex (x y t : ℝ) (hx : in_interval_conj x) (hy : in_interval_conj y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : in_interval_conj (t * x + (1 - t) * y) := by
  have h1 := mul_le_mul_of_nonneg_left hx.2 ht0
  have h2 := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 ht1)
  have h3 : 0 ≤ (1 - t) * y := mul_nonneg (sub_nonneg.2 ht1) hy.1.le
  refine ⟨?_, by linarith⟩
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h; linarith [hy.1]
  · linarith [mul_pos h hx.1]

/-- ORACLE: number-systems/LinAlgInterval.v : convex_subset_bounded -/
theorem convex_subset_bounded (S : ℝ → Prop) (h : ∀ x, S x → in_interval_conj x) :
    bounded_above S :=
  ⟨1, fun x hx => (h x hx).2⟩

/-- ORACLE: number-systems/LinAlgInterval.v : bounded_above_ext -/
theorem bounded_above_ext (P Q : ℝ → Prop) (h : ∀ x, P x ↔ Q x) (hP : bounded_above P) :
    bounded_above Q := by
  obtain ⟨M, hM⟩ := hP
  exact ⟨M, fun x hx => hM x ((h x).2 hx)⟩

/-- ORACLE: number-systems/LinAlgInterval.v : both_intervals_bounded -/
theorem both_intervals_bounded :
    bounded_above in_interval_conj ∧ bounded_above in_interval_alt :=
  ⟨interval_bounded_above,
    bounded_above_ext _ _ in_interval_conj_iff_alt interval_bounded_above⟩

/-- ORACLE: number-systems/LinAlgInterval.v : boundedness_invariant -/
theorem boundedness_invariant (P Q : ℝ → Prop) (h : P = Q) (hP : bounded_above P) :
    bounded_above Q :=
  h ▸ hP

/-- ORACLE: number-systems/LinAlgInterval.v : interval_alt_bounded_via_extensionality -/
theorem interval_alt_bounded_via_extensionality : bounded_above in_interval_alt :=
  boundedness_invariant _ _ interval_predicates_eq_derived interval_bounded_above

end RInt

end TDLean.NumberTheory.CoqCover2
