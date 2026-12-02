import TDLean.Factor.EuclidLoop
import Mathlib.Tactic.Ring

/-!
# Class numbers `h(−N)` by counting reduced forms, and `h(−4p)` is even (choice-free)

A positive definite binary quadratic form `(a, b, c)` of discriminant `b² − 4ac = −N` (`N > 0`) is
**reduced** when `|b| ≤ a ≤ c`, with `b ≥ 0` if `|b| = a` or `a = c`. The class number `h(−N)` is
the number of reduced *primitive* (`gcd(a, b, c) = 1`) forms. This file computes it on `Nat` only:

* `wt N a b` (`b ≥ 0`): the number of reduced primitive forms `(a, ±b, c)` with
  `c = (b² + N)/(4a)`. It is `2` for an interior pair (`0 < b < a < c`, both signs are reduced),
  `1` on the boundary (`b = 0`, `b = a` or `a = c`, only `+b` is reduced), `0` if `(a, b)` gives no
  reduced primitive form;
* `rowS N a a` sums over `0 ≤ b ≤ a`; `colS` sums over `a = 1, 2, …` while `3a² ≤ N`
  (a reduced form has `N = 4ac − b² ≥ 3a²`);
* **`classNo N`** `= h(−N)`. Sanity values (`decide +kernel`): `h(−20) = 2`, `h(−23) = 3`,
  `h(−68) = 4`, `h(−164) = 8`, `h(−356) = 12`.

## Main theorem

**`classNo_four_p_even`**: for a prime `p ≡ 1 (mod 4)`, `h(−4p)` is even.

Proof (the involution `(a, b, c) ↦ (a, −b, c)`, Zagier-style, no class group): `wt` is even off the
boundary, so `h(−4p) ≡ #(boundary forms) (mod 2)` (`classNo_mod_two`). A boundary form of
discriminant `−4p` is `(1, 0, p)` or `(2, 2, (p+1)/2)` (`bwt_supp`):
- `b = 0`: `ac = p`, so `a = 1`;
- `b = a`: `a = 2t`, `t(2c − t) = p`, so `t = 1`;
- `a = c`: `b = 2s`, `(a − s)(a + s) = p`, so `a = s + 1`, and `2s ≤ a` forces `p ≤ 3`.

(Barrucand–Cohn, `h(−4p) ≡ 4 (mod 8)` for `p ≡ 1 (8)`, `p ≠ x² + 32y²`, is verified for
`p < 20000` in `ClassNoBC2`.)

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.ClassNo

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Definitions -/

/-- Number of reduced primitive forms `(a, ±b, (b² + N)/(4a))` of discriminant `−N`, for `b ≥ 0`. -/
def wt (N a b : Nat) : Nat :=
  if b ≤ a ∧ (b * b + N) % (4 * a) = 0 ∧ a ≤ (b * b + N) / (4 * a) ∧
      Nat.gcd a (Nat.gcd b ((b * b + N) / (4 * a))) = 1 then
    (if 0 < b ∧ b < a ∧ a < (b * b + N) / (4 * a) then 2 else 1)
  else 0

/-- `Σ_{b=0}^{k} wt N a b`. -/
def rowS (N a : Nat) : Nat → Nat
  | 0 => wt N a 0
  | k + 1 => rowS N a k + wt N a (k + 1)

/-- `Σ_{a' ≥ a, 3a'² ≤ N} rowS N a' a'` (with fuel `f`). -/
def colS (N : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, a => if N < 3 * (a * a) then 0 else rowS N a a + colS N f (a + 1)

/-- **The class number `h(−N)`**: the number of reduced primitive positive definite forms of
discriminant `−N`. -/
def classNo (N : Nat) : Nat := colS N N 1

example : classNo 20 = 2 := by decide +kernel
example : classNo 23 = 3 := by decide +kernel
example : classNo 68 = 4 := by decide +kernel
example : classNo 164 = 8 := by decide +kernel
example : classNo 356 = 12 := by decide +kernel

/-! ## 2. Reduction mod 2 to the boundary forms -/

/-- `1` iff `(a, b, (b² + N)/(4a))` is a reduced primitive boundary form
(`b = 0`, `b = a` or `a = c`). -/
def bwt (N a b : Nat) : Nat :=
  if (b ≤ a ∧ (b * b + N) % (4 * a) = 0 ∧ a ≤ (b * b + N) / (4 * a) ∧
      Nat.gcd a (Nat.gcd b ((b * b + N) / (4 * a))) = 1) ∧
      (b = 0 ∨ b = a ∨ a = (b * b + N) / (4 * a)) then 1 else 0

def rowB (N a : Nat) : Nat → Nat
  | 0 => bwt N a 0
  | k + 1 => rowB N a k + bwt N a (k + 1)

def colB (N : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, a => if N < 3 * (a * a) then 0 else rowB N a a + colB N f (a + 1)

theorem bwt_le_one (N a b : Nat) : bwt N a b ≤ 1 := by
  unfold bwt
  split
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

/-- Off the boundary both signs are reduced, so `wt ≡ bwt (mod 2)`. -/
theorem wt_mod_two (N a b : Nat) : wt N a b % 2 = bwt N a b := by
  unfold wt bwt
  generalize (b * b + N) / (4 * a) = c
  by_cases h : b ≤ a ∧ (b * b + N) % (4 * a) = 0 ∧ a ≤ c ∧ Nat.gcd a (Nat.gcd b c) = 1
  · rw [if_pos h]
    have ⟨hb, _, hac, _⟩ := h
    by_cases h2 : 0 < b ∧ b < a ∧ a < c
    · rw [if_pos h2, if_neg]
      intro hh
      obtain ⟨-, hd⟩ := hh
      obtain ⟨h21, h22, h23⟩ := h2
      cases hd with
      | inl e => exact (show False by omega)
      | inr hd =>
        cases hd with
        | inl e => exact (show False by omega)
        | inr e => exact (show False by omega)
    · rw [if_neg h2, if_pos]
      refine ⟨h, ?_⟩
      cases Nat.eq_zero_or_pos b with
      | inl e => exact Or.inl e
      | inr hb0 =>
        cases Nat.lt_or_ge b a with
        | inl hba =>
          cases Nat.lt_or_ge a c with
          | inl hlt => exact absurd ⟨hb0, hba, hlt⟩ h2
          | inr hge => exact Or.inr (Or.inr (Nat.le_antisymm hac hge))
        | inr hge => exact Or.inr (Or.inl (Nat.le_antisymm hb hge))
  · rw [if_neg h, if_neg]
    intro hh
    exact h hh.1

theorem rowS_mod_two (N a k : Nat) : rowS N a k % 2 = rowB N a k % 2 := by
  induction k with
  | zero =>
    change wt N a 0 % 2 = bwt N a 0 % 2
    rw [wt_mod_two, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bwt_le_one N a 0))]
  | succ k ih =>
    change (rowS N a k + wt N a (k + 1)) % 2 = (rowB N a k + bwt N a (k + 1)) % 2
    rw [Nat.add_mod, ih, wt_mod_two, Nat.add_mod (rowB N a k) (bwt N a (k + 1)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bwt_le_one N a (k + 1)))]

theorem colS_mod_two (N f a : Nat) : colS N f a % 2 = colB N f a % 2 := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih =>
    change (if N < 3 * (a * a) then 0 else rowS N a a + colS N f (a + 1)) % 2 =
      (if N < 3 * (a * a) then 0 else rowB N a a + colB N f (a + 1)) % 2
    by_cases h : N < 3 * (a * a)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Nat.add_mod, rowS_mod_two, ih, ← Nat.add_mod]

/-- `h(−N) ≡ #(reduced primitive boundary forms) (mod 2)`. -/
theorem classNo_mod_two (N : Nat) : classNo N % 2 = colB N N 1 % 2 := colS_mod_two N N 1

/-! ## 3. The boundary forms of discriminant `−4p` -/

theorem sq_even_of {a : Nat} (h : (a * a) % 2 = 0) : a % 2 = 0 := by
  cases Nat.mod_two_eq_zero_or_one a with
  | inl e => exact e
  | inr e =>
    have : (a * a) % 2 = 1 := by rw [Nat.mul_mod, e]
    rw [h] at this
    exact absurd this (by decide)

/-- The only reduced primitive boundary forms of discriminant `−4p` are `(1, 0, p)` and
`(2, 2, (p+1)/2)`. -/
theorem bwt_supp {p a b : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) (hne : bwt (4 * p) a b ≠ 0) :
    (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 2) := by
  unfold bwt at hne
  by_cases h : (b ≤ a ∧ (b * b + 4 * p) % (4 * a) = 0 ∧ a ≤ (b * b + 4 * p) / (4 * a) ∧
      Nat.gcd a (Nat.gcd b ((b * b + 4 * p) / (4 * a))) = 1) ∧
      (b = 0 ∨ b = a ∨ a = (b * b + 4 * p) / (4 * a))
  · obtain ⟨⟨hb, hm, hac, -⟩, hbd⟩ := h
    have hE0 := Nat.div_add_mod (b * b + 4 * p) (4 * a)
    rw [hm, Nat.add_zero] at hE0
    generalize (b * b + 4 * p) / (4 * a) = c at hE0 hac hbd
    have hE := hE0
    clear hE0
    -- hE : 4 * a * c = b * b + 4 * p
    cases hbd with
    | inl hb0 =>
      subst hb0
      have E' : p = a * c := by
        have h4 : 4 * (a * c) = 4 * p := by rw [← Nat.mul_assoc, hE, Nat.zero_mul, Nat.zero_add]
        exact (Nat.eq_of_mul_eq_mul_left (by decide) h4).symm
      cases hp.2 a ⟨c, E'⟩ with
      | inl ha1 => exact Or.inl ⟨ha1, rfl⟩
      | inr hap =>
        subst hap
        have hc : c = 1 := by
          have h1 : a * 1 = a * c := by rw [Nat.mul_one]; exact E'
          exact (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm
        exact (show False by omega).elim
    | inr hbd =>
      cases hbd with
      | inl hba =>
        subst hba
        -- hE : 4 * b * c = b * b + 4 * p
        have hev : b % 2 = 0 := by
          apply sq_even_of
          have h4 : 4 * (b * c) = b * b + 4 * p := by rw [← Nat.mul_assoc]; exact hE
          generalize b * c = T at h4
          generalize b * b = S at h4
          omega
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
        have hE2 : t * t + p = 2 * t * c := by
          have h1 : 4 * (t * t + p) = 4 * (2 * t * c) := by
            have r1 : 4 * (2 * t) * c = 4 * (2 * t * c) := by ring
            have r2 : 2 * t * (2 * t) + 4 * p = 4 * (t * t + p) := by ring
            rw [← r1, ← r2]; exact hE.symm
          exact Nat.eq_of_mul_eq_mul_left (by decide) h1
        have hpt : p = 2 * t * c - t * t := by
          generalize t * t = S at hE2
          generalize 2 * t * c = T at hE2
          omega
        have hdv : t ∣ p := by
          rw [hpt]
          exact Nat.dvd_sub ⟨2 * c, by ring⟩ ⟨t, rfl⟩
        cases hp.2 t hdv with
        | inl ht1 => subst ht1; exact Or.inr ⟨rfl, rfl⟩
        | inr htp =>
          subst htp
          have h1 : t * (t + 1) = t * (2 * c) := by
            have r1 : t * (t + 1) = t * t + t := by ring
            have r2 : t * (2 * c) = 2 * t * c := by ring
            rw [r1, r2]; exact hE2
          have h2 : t + 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega) h1
          exact (show False by omega).elim
      | inr hac' =>
        subst hac'
        -- hE : 4 * a * a = b * b + 4 * p
        have hev : b % 2 = 0 := by
          apply sq_even_of
          have h4 : 4 * (a * a) = b * b + 4 * p := by rw [← Nat.mul_assoc]; exact hE
          generalize a * a = T at h4
          generalize b * b = S at h4
          omega
        obtain ⟨s, rfl⟩ : ∃ s, b = 2 * s := ⟨b / 2, by omega⟩
        obtain ⟨d, rfl⟩ : ∃ d, a = s + d := ⟨a - s, by omega⟩
        have hpd : p = d * (2 * s + d) := by
          have h1 : 4 * (s * s + d * (2 * s + d)) = 4 * (s * s + p) := by
            have r1 : 4 * (s + d) * (s + d) = 4 * (s * s + d * (2 * s + d)) := by ring
            have r2 : 2 * s * (2 * s) + 4 * p = 4 * (s * s + p) := by ring
            rw [← r1, ← r2]; exact hE
          have h2 := Nat.eq_of_mul_eq_mul_left (by decide) h1
          exact (Nat.add_left_cancel h2).symm
        cases hp.2 d ⟨2 * s + d, hpd⟩ with
        | inl hd1 =>
          subst hd1
          have : p = 2 * s + 1 := by rw [hpd, Nat.one_mul]
          exact (show False by omega).elim
        | inr hdp =>
          subst hdp
          have h1 : d * 1 = d * (2 * s + d) := by rw [Nat.mul_one]; exact hpd
          have h2 : 1 = 2 * s + d := Nat.eq_of_mul_eq_mul_left (by omega) h1
          exact (show False by omega).elim
  · rw [if_neg h] at hne
    exact absurd rfl hne

theorem bwt_zero {p a b : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) (h1 : ¬ (a = 1 ∧ b = 0))
    (h2 : ¬ (a = 2 ∧ b = 2)) : bwt (4 * p) a b = 0 := by
  cases Nat.eq_zero_or_pos (bwt (4 * p) a b) with
  | inl e => exact e
  | inr hpos =>
    cases bwt_supp hp h5 (Nat.pos_iff_ne_zero.mp hpos) with
    | inl x => exact absurd x h1
    | inr x => exact absurd x h2

theorem bwt_one_zero {p : Nat} (h1 : 1 ≤ p) : bwt (4 * p) 1 0 = 1 := by
  unfold bwt
  rw [if_pos]
  have e1 : (0 * 0 + 4 * p) / (4 * 1) = p := by omega
  rw [e1]
  refine ⟨⟨Nat.zero_le 1, by omega, h1, Nat.gcd_one_left _⟩, Or.inl rfl⟩

theorem bwt_two_two {p : Nat} (h4 : p % 4 = 1) (h5 : 5 ≤ p) : bwt (4 * p) 2 2 = 1 := by
  unfold bwt
  rw [if_pos]
  have e1 : (2 * 2 + 4 * p) / (4 * 2) = (p + 1) / 2 := by omega
  rw [e1]
  have hodd : ((p + 1) / 2) % 2 = 1 := by omega
  have hg : Nat.gcd 2 ((p + 1) / 2) = 1 := by
    rw [Nat.gcd_rec, hodd]
    rfl
  refine ⟨⟨Nat.le_refl 2, by omega, by omega, ?_⟩, Or.inr (Or.inl rfl)⟩
  rw [hg]
  rfl

theorem rowB_ge_three {p a : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) (ha : 3 ≤ a) (k : Nat) :
    rowB (4 * p) a k = 0 := by
  have hz : ∀ b, bwt (4 * p) a b = 0 := fun b =>
    bwt_zero hp h5 (fun x => (show False by have := x.1; omega).elim)
      (fun x => (show False by have := x.1; omega).elim)
  induction k with
  | zero => exact hz 0
  | succ k ih =>
    change rowB (4 * p) a k + bwt (4 * p) a (k + 1) = 0
    rw [ih, hz]

theorem colB_ge_three {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) (f : Nat) :
    ∀ a, 3 ≤ a → colB (4 * p) f a = 0 := by
  induction f with
  | zero => intro a _; rfl
  | succ f ih =>
    intro a ha
    change (if 4 * p < 3 * (a * a) then 0 else rowB (4 * p) a a + colB (4 * p) f (a + 1)) = 0
    by_cases h : 4 * p < 3 * (a * a)
    · rw [if_pos h]
    · rw [if_neg h, rowB_ge_three hp h5 ha, ih (a + 1) (Nat.le_succ_of_le ha)]

/-- Exactly two reduced primitive boundary forms of discriminant `−4p`. -/
theorem colB_four_p {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) :
    colB (4 * p) (4 * p) 1 = 2 := by
  have h5 : 5 ≤ p := by have := hp.1; omega
  obtain ⟨f, hf⟩ : ∃ f, 4 * p = f + 2 := ⟨4 * p - 2, by omega⟩
  rw [hf]
  change (if f + 2 < 3 * (1 * 1) then 0 else rowB (f + 2) 1 1 +
    (if f + 2 < 3 * (2 * 2) then 0 else rowB (f + 2) 2 2 + colB (f + 2) f 3)) = 2
  rw [if_neg (by omega), if_neg (by omega), ← hf, colB_ge_three hp h5 f 3 (Nat.le_refl 3)]
  change (bwt (4 * p) 1 0 + bwt (4 * p) 1 1) +
    ((bwt (4 * p) 2 0 + bwt (4 * p) 2 1) + bwt (4 * p) 2 2 + 0) = 2
  rw [bwt_one_zero (by omega), bwt_two_two h4 h5,
    bwt_zero hp h5 (by decide) (by decide), bwt_zero hp h5 (by decide) (by decide),
    bwt_zero hp h5 (by decide) (by decide)]

/-! ## 4. Main theorem -/

/-- **`h(−4p)` is even** for every prime `p ≡ 1 (mod 4)`. -/
theorem classNo_four_p_even {p : Nat} (hp : IsPrime p) (h4 : p % 4 = 1) :
    classNo (4 * p) % 2 = 0 := by
  rw [classNo_mod_two, colB_four_p hp h4]

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.classNo_mod_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.classNo_mod_two

/-- info: 'TDLean.Millennium.ClassNo.bwt_supp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.bwt_supp

/-- info: 'TDLean.Millennium.ClassNo.colB_four_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.colB_four_p

/-- info: 'TDLean.Millennium.ClassNo.classNo_four_p_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.classNo_four_p_even
