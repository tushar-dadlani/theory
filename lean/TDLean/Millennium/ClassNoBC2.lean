import TDLean.Millennium.ClassNoBC1

/-!
# Barrucand–Cohn for `p < 20000`: the checker and its soundness (choice-free)

Barrucand–Cohn: for a prime `p ≡ 1 (mod 8)`, `8 ∣ h(−4p) ⟺ p = x² + 32y²` (and `4 ∣ h(−4p)`
always). The direction used for `v₂(S_p) = 4` (`docs/patterns.md`, Round 5) is

  `p ≡ 1 (8)` prime, `p ≠ x² + 32y²`  ⟹  `h(−4p) ≡ 4 (mod 8)`.

This file defines a Boolean checker `chk p` and proves it sound:

* `hasDiv p` searches a divisor `2 ≤ d`, `d² ≤ p` (**`hasDiv_sound`**: `true` ⟹ `p` not prime);
* `is32B p` searches `y` with `32y² ≤ p` and `p − 32y²` a square, using any square-root guess
  `isq` (**`is32B_sound`**: `true` ⟹ `p = x² + 32y²`; correctness of `isq` is not needed);
* `chk p = (p % 8 ≠ 1) ∨ hasDiv p ∨ (4 ∣ h(−4p) ∧ (is32B p ∨ h(−4p) % 8 = 4))`;
* `rangeOk lo k`: `chk` holds on `[lo, lo + k)` (**`rangeOk_spec`**, **`rangeOk_cons`**).

**`bc_of_chk`**: `chk p = true`, `p` prime, `p ≡ 1 (8)`, `p ≠ x² + 32y²` ⟹ `h(−4p) % 8 = 4`;
**`four_dvd_of_chk`**: `chk p = true`, `p` prime, `p ≡ 1 (8)` ⟹ `h(−4p) % 4 = 0`.

The kernel checks `rangeOk` in blocks of 1000 in `ClassNoBC3a`–`ClassNoBC3e`; the assembled
statement for all `p < 20000` is in `ClassNoBC4`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.ClassNo

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Small divisor search -/

def divLoop (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else divLoop p f (d + 1)

/-- `true` iff `p` has a divisor `2 ≤ d` with `d² ≤ p`. -/
def hasDiv (p : Nat) : Bool := divLoop p p 2

theorem divLoop_sound (p : Nat) (f : Nat) : ∀ d, 2 ≤ d → divLoop p f d = true → ¬ IsPrime p := by
  induction f with
  | zero => intro d _ h; change false = true at h; exact Bool.noConfusion h
  | succ f ih =>
    intro d hd h hp
    change (if p < d * d then false else if p % d = 0 then true else divLoop p f (d + 1)) = true
      at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        have h3 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        cases hp.2 d hdv with
        | inl e => exact (show False by omega)
        | inr e =>
          generalize d * d = D at h1 h3
          exact (show False by omega)
      · rw [if_neg h2] at h
        exact ih (d + 1) (Nat.le_succ_of_le hd) h hp

theorem hasDiv_sound {p : Nat} (h : hasDiv p = true) : ¬ IsPrime p :=
  divLoop_sound p p 2 (Nat.le_refl 2) h

/-! ## 2. Search for `p = x² + 32y²` -/

/-- Binary-search square-root guess (only used as a witness; its correctness is not needed). -/
def isqG (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
    if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n then isqG n f ((lo + hi) / 2) hi
    else isqG n f lo ((lo + hi) / 2)

def isq (n : Nat) : Nat := isqG n 64 0 (n + 1)

def y32Loop (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, y => if p < 32 * (y * y) then false
      else if isq (p - 32 * (y * y)) * isq (p - 32 * (y * y)) = p - 32 * (y * y) then true
      else y32Loop p f (y + 1)

/-- `true` only if `p = x² + 32y²` (a search over `y` with `32y² ≤ p`). -/
def is32B (p : Nat) : Bool := y32Loop p p 0

theorem y32Loop_sound (p : Nat) (f : Nat) :
    ∀ y, y32Loop p f y = true → ∃ x y : Nat, p = x ^ 2 + 32 * y ^ 2 := by
  induction f with
  | zero => intro y h; change false = true at h; exact Bool.noConfusion h
  | succ f ih =>
    intro y h
    change (if p < 32 * (y * y) then false
      else if isq (p - 32 * (y * y)) * isq (p - 32 * (y * y)) = p - 32 * (y * y) then true
      else y32Loop p f (y + 1)) = true at h
    by_cases h1 : p < 32 * (y * y)
    · rw [if_pos h1] at h; exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : isq (p - 32 * (y * y)) * isq (p - 32 * (y * y)) = p - 32 * (y * y)
      · refine ⟨isq (p - 32 * (y * y)), y, ?_⟩
        rw [Nat.pow_two, Nat.pow_two]
        generalize isq (p - 32 * (y * y)) * isq (p - 32 * (y * y)) = S at h2
        generalize y * y = Y at h1 h2
        omega
      · rw [if_neg h2] at h
        exact ih (y + 1) h

theorem is32B_sound {p : Nat} (h : is32B p = true) : ∃ x y : Nat, p = x ^ 2 + 32 * y ^ 2 :=
  y32Loop_sound p p 0 h

/-! ## 3. The checker -/

/-- The Barrucand–Cohn check at `p`. -/
def chk (p : Nat) : Bool :=
  p % 8 != 1 || hasDiv p || decide (p < 2) ||
    (classNo (4 * p) % 4 == 0 && (is32B p || classNo (4 * p) % 8 == 4))

/-- `chk` holds on `[lo, lo + k)`. -/
def rangeOk (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => chk lo && rangeOk (lo + 1) k

theorem rangeOk_spec (k : Nat) : ∀ lo, rangeOk lo k = true → ∀ i, lo ≤ i → i < lo + k →
    chk i = true := by
  induction k with
  | zero => intro lo _ i h1 h2; exact (show False by omega).elim
  | succ k ih =>
    intro lo h i h1 h2
    change (chk lo && rangeOk (lo + 1) k) = true at h
    rw [Bool.and_eq_true] at h
    cases Nat.lt_or_ge lo i with
    | inl hlt => exact ih (lo + 1) h.2 i hlt (by omega)
    | inr hge =>
      have e : i = lo := Nat.le_antisymm hge h1
      rw [e]; exact h.1

theorem rangeOk_cons {lo m n : Nat} (h1 : rangeOk lo m = true) (h2 : rangeOk (lo + m) n = true) :
    rangeOk lo (m + n) = true := by
  induction m generalizing lo with
  | zero => rw [Nat.zero_add]; rw [Nat.add_zero] at h2; exact h2
  | succ m ih =>
    rw [Nat.add_right_comm]
    change (chk lo && rangeOk (lo + 1) (m + n)) = true
    change (chk lo && rangeOk (lo + 1) m) = true at h1
    rw [Bool.and_eq_true] at h1
    rw [Bool.and_eq_true]
    refine ⟨h1.1, ih h1.2 ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 m]; exact h2

/-! ## 4. Soundness of the checker -/

theorem chk_main {p : Nat} (h : chk p = true) (hp : IsPrime p) (h8 : p % 8 = 1) :
    classNo (4 * p) % 4 = 0 ∧ (is32B p = true ∨ classNo (4 * p) % 8 = 4) := by
  unfold chk at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  cases h with
  | inl h =>
    cases h with
    | inl h =>
      cases h with
      | inl h => rw [h8] at h; exact absurd h (by decide)
      | inr h => exact absurd hp (hasDiv_sound h)
    | inr h => exact absurd hp.1 (by have := of_decide_eq_true h; omega)
  | inr h =>
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨eq_of_beq h1, ?_⟩
    cases h2 with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (eq_of_beq h)

/-- `4 ∣ h(−4p)` wherever the check passes. -/
theorem four_dvd_of_chk {p : Nat} (h : chk p = true) (hp : IsPrime p) (h8 : p % 8 = 1) :
    classNo (4 * p) % 4 = 0 :=
  (chk_main h hp h8).1

/-- Barrucand–Cohn (the direction `p ≠ x² + 32y² ⟹ h(−4p) ≡ 4 (mod 8)`) wherever the check
passes. -/
theorem bc_of_chk {p : Nat} (h : chk p = true) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) : classNo (4 * p) % 8 = 4 := by
  cases (chk_main h hp h8).2 with
  | inl h32 =>
    obtain ⟨x, y, e⟩ := is32B_sound h32
    exact absurd e (hne x y)
  | inr h => exact h

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.hasDiv_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.hasDiv_sound

/-- info: 'TDLean.Millennium.ClassNo.is32B_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.is32B_sound

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_spec

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_cons

/-- info: 'TDLean.Millennium.ClassNo.four_dvd_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.four_dvd_of_chk

/-- info: 'TDLean.Millennium.ClassNo.bc_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.bc_of_chk
