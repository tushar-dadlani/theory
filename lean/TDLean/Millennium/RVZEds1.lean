import Mathlib.Tactic.Ring

/-!
# Route T, M3, T4b: the elliptic divisibility sequence at the 3-torsion point of `Y² = X³ − 432`, choice-free

On `E₁ : Y² = X³ − 432` the point `P = (12, −36)` has order 3, and `W_n = ψ_n(P)` is the normalised EDS with
`W₁ = 1`, `W₂ = ψ₂(P) = 2·(−36) = −72`, `W₃ = Ψ₃(12) = 0`, `W₄ = preΨ₄(12)·ψ₂(P) = (−72⁴)(−72) = 72⁵`
(`rvzlib.eds_at_3torsion`). Closed form (checked numerically for `n ≤ 60`, proved here for all `n`):

  `W_n = χ₃(n) · 72^{(n² − 1)/3}`,  `χ₃(n) = 1, −1, 0` for `n ≡ 1, 2, 0 (mod 3)`.

* `edsF n := χ₃(n) · 72^{(n·n − 1)/3}`;
* `edsF_odd`, `edsF_even`: `edsF` satisfies the two EDS recurrences of Mathlib's `normEDS`
  (`normEDS_odd`, `normEDS_even` with `b = −72`), in ℕ-indexed form;
* `eds_unique`: any `g : ℕ → ℤ` with the initial values `0, 1, −72, 0, 72⁵` and these two recurrences is `edsF`;
* `edsF_one_mod_three`: `n ≡ 1 (mod 3) ⇒ W_n = 72^{(n² − 1)/3}`; `edsF_two_mod_three`: `n ≡ 2 ⇒ −72^{…}`;
* `edsF_p19` … `edsF_p433`: the eight route-T primes (all `≡ 1 mod 9`): `W_p = +72^{(p² − 1)/3}`.

The bridge to Mathlib's `W.ψ n` / `W.preΨ n` at `(12, −36)` is `TDLean.Audit.RVZEdsBridge`.
-/

namespace TDLean.Millennium.RVZEds

/-- `χ₃(n) = 1, −1, 0` for `n ≡ 1, 2, 0 (mod 3)`. -/
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The closed form `W_n = χ₃(n)·72^{(n² − 1)/3}`. -/
def edsF (n : ℕ) : ℤ := chi3 n * 72 ^ ((n * n - 1) / 3)

theorem edsF_zero3 (k : ℕ) : edsF (3 * k) = 0 := by
  have h : 3 * k % 3 = 0 := by omega
  unfold edsF chi3
  rw [if_neg (by omega), if_neg (by omega), Int.zero_mul]

theorem edsF_one3 (k : ℕ) : edsF (3 * k + 1) = 72 ^ (3 * k * k + 2 * k) := by
  have h : (3 * k + 1) % 3 = 1 := by omega
  have he : (3 * k + 1) * (3 * k + 1) = 3 * (3 * k * k + 2 * k) + 1 := by ring
  unfold edsF chi3
  rw [if_pos h, Int.one_mul, he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

theorem edsF_two3 (k : ℕ) : edsF (3 * k + 2) = -72 ^ (3 * k * k + 4 * k + 1) := by
  have h : (3 * k + 2) % 3 = 2 := by omega
  have he : (3 * k + 2) * (3 * k + 2) = 3 * (3 * k * k + 4 * k + 1) + 1 := by ring
  unfold edsF chi3
  rw [if_neg (by omega), if_pos h, he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
  ring

/-- Every `n` is `3k`, `3k + 1` or `3k + 2` (choice-free trichotomy). -/
theorem mod3_cases (n : ℕ) : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by
  have h := Nat.div_add_mod n 3
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  match hm : n % 3, hlt with
  | 0, _ => exact Or.inl (by omega)
  | 1, _ => exact Or.inr (Or.inl (by omega))
  | 2, _ => exact Or.inr (Or.inr (by omega))

/-- The odd recurrence `W(2m+3) = W(m+3) W(m+1)³ − W(m) W(m+2)³` (Mathlib's `normEDS_odd` at `m + 1`). -/
theorem edsF_odd (m : ℕ) :
    edsF (2 * m + 3) = edsF (m + 3) * edsF (m + 1) ^ 3 - edsF m * edsF (m + 2) ^ 3 := by
  rcases mod3_cases m with h | h | h <;> generalize m / 3 = k at h <;> subst h
  · rw [show 2 * (3 * k) + 3 = 3 * (2 * k + 1) by ring, show 3 * k + 3 = 3 * (k + 1) by ring,
      edsF_zero3, edsF_zero3, edsF_zero3]
    ring
  · rw [show 2 * (3 * k + 1) + 3 = 3 * (2 * k + 1) + 2 by ring,
      show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, show 3 * k + 1 + 1 = 3 * k + 2 by ring,
      show 3 * k + 1 + 2 = 3 * (k + 1) by ring, edsF_two3, edsF_one3, edsF_two3, edsF_one3,
      edsF_zero3]
    ring
  · rw [show 2 * (3 * k + 2) + 3 = 3 * (2 * k + 2) + 1 by ring,
      show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, show 3 * k + 2 + 1 = 3 * (k + 1) by ring,
      show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring, edsF_one3, edsF_two3, edsF_zero3, edsF_two3,
      edsF_one3]
    ring

/-- The even recurrence `W(2m+4)·(−72) = W(m+1)² W(m+2) W(m+4) − W(m) W(m+2) W(m+3)²`
(Mathlib's `normEDS_even` at `m + 2`, `b = −72`). -/
theorem edsF_even (m : ℕ) :
    edsF (2 * m + 4) * (-72) =
      edsF (m + 1) ^ 2 * edsF (m + 2) * edsF (m + 4) - edsF m * edsF (m + 2) * edsF (m + 3) ^ 2 := by
  rcases mod3_cases m with h | h | h <;> generalize m / 3 = k at h <;> subst h
  · rw [show 2 * (3 * k) + 4 = 3 * (2 * k + 1) + 1 by ring, show 3 * k + 4 = 3 * (k + 1) + 1 by ring,
      show 3 * k + 3 = 3 * (k + 1) by ring, edsF_one3, edsF_one3, edsF_two3, edsF_one3, edsF_zero3,
      edsF_zero3]
    ring
  · rw [show 2 * (3 * k + 1) + 4 = 3 * (2 * k + 2) by ring,
      show 3 * k + 1 + 1 = 3 * k + 2 by ring, show 3 * k + 1 + 2 = 3 * (k + 1) by ring,
      show 3 * k + 1 + 4 = 3 * (k + 1) + 2 by ring, show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring,
      edsF_zero3, edsF_zero3]
    ring
  · rw [show 2 * (3 * k + 2) + 4 = 3 * (2 * k + 2) + 2 by ring,
      show 3 * k + 2 + 1 = 3 * (k + 1) by ring, show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring,
      show 3 * k + 2 + 4 = 3 * (k + 2) by ring, show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring,
      edsF_two3, edsF_zero3, edsF_one3, edsF_zero3, edsF_two3, edsF_two3]
    ring

theorem edsF_0 : edsF 0 = 0 := by decide +kernel
theorem edsF_1 : edsF 1 = 1 := by decide +kernel
theorem edsF_2 : edsF 2 = -72 := by decide +kernel
theorem edsF_3 : edsF 3 = 0 := by decide +kernel
theorem edsF_4 : edsF 4 = 72 ^ 5 := by decide +kernel

/-- Every `n` is `2k` or `2k + 1` (choice-free). -/
theorem mod2_cases (n : ℕ) : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
  have h := Nat.div_add_mod n 2
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  match hm : n % 2, hlt with
  | 0, _ => exact Or.inl (by omega)
  | 1, _ => exact Or.inr (by omega)

/-- **Uniqueness.** A sequence with the initial values of `W` and the two EDS recurrences is `edsF`. -/
theorem eds_unique (g : ℕ → ℤ) (h0 : g 0 = 0) (h1 : g 1 = 1) (h2 : g 2 = -72) (h3 : g 3 = 0)
    (h4 : g 4 = 72 ^ 5)
    (hodd : ∀ m : ℕ, g (2 * m + 3) = g (m + 3) * g (m + 1) ^ 3 - g m * g (m + 2) ^ 3)
    (heven : ∀ m : ℕ, g (2 * m + 4) * (-72) =
      g (m + 1) ^ 2 * g (m + 2) * g (m + 4) - g m * g (m + 2) * g (m + 3) ^ 2) :
    ∀ n, g n = edsF n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [h0, edsF_0]
    | 1, _ => rw [h1, edsF_1]
    | 2, _ => rw [h2, edsF_2]
    | 3, _ => rw [h3, edsF_3]
    | 4, _ => rw [h4, edsF_4]
    | n + 5, ih =>
      rcases mod2_cases n with h | h <;> generalize n / 2 = j at h <;> subst h
      · -- n + 5 = 2 * (j + 1) + 3
        rw [show 2 * j + 5 = 2 * (j + 1) + 3 by ring, hodd, edsF_odd,
          ih (j + 1 + 3) (by omega), ih (j + 1 + 1) (by omega), ih (j + 1) (by omega),
          ih (j + 1 + 2) (by omega)]
      · -- n + 5 = 2 * (j + 1) + 4
        have hg := heven (j + 1)
        rw [ih (j + 1 + 1) (by omega), ih (j + 1 + 2) (by omega), ih (j + 1 + 4) (by omega),
          ih (j + 1) (by omega), ih (j + 1 + 3) (by omega), ← edsF_even] at hg
        rw [show 2 * j + 1 + 5 = 2 * (j + 1) + 4 by ring]
        exact Int.eq_of_mul_eq_mul_right (by decide) hg

/-- `n ≡ 1 (mod 3) ⇒ W_n = 72^{(n² − 1)/3}`. -/
theorem edsF_one_mod_three {n : ℕ} (h : n % 3 = 1) : edsF n = 72 ^ ((n * n - 1) / 3) := by
  unfold edsF chi3
  rw [if_pos h, Int.one_mul]

/-- `n ≡ 2 (mod 3) ⇒ W_n = −72^{(n² − 1)/3}`. -/
theorem edsF_two_mod_three {n : ℕ} (h : n % 3 = 2) : edsF n = -72 ^ ((n * n - 1) / 3) := by
  unfold edsF chi3
  rw [if_neg (by omega), if_pos h]
  ring

/-- `3 ∤ n ⇒ W_n = ±72^{(n² − 1)/3}`. -/
theorem edsF_pm {n : ℕ} (h : n % 3 ≠ 0) :
    edsF n = 72 ^ ((n * n - 1) / 3) ∨ edsF n = -72 ^ ((n * n - 1) / 3) := by
  rcases mod3_cases n with h' | h' | h'
  · exact absurd (by omega) h
  · exact Or.inl (edsF_one_mod_three (by omega))
  · exact Or.inr (edsF_two_mod_three (by omega))

/-! The eight route-T primes (all `≡ 1 mod 9`, so `W_p = +72^{(p² − 1)/3}`). -/
theorem edsF_p19 : edsF 19 = 72 ^ 120 := edsF_one_mod_three (by decide)
theorem edsF_p37 : edsF 37 = 72 ^ 456 := edsF_one_mod_three (by decide)
theorem edsF_p127 : edsF 127 = 72 ^ 5376 := edsF_one_mod_three (by decide)
theorem edsF_p163 : edsF 163 = 72 ^ 8856 := edsF_one_mod_three (by decide)
theorem edsF_p271 : edsF 271 = 72 ^ 24480 := edsF_one_mod_three (by decide)
theorem edsF_p379 : edsF 379 = 72 ^ 47880 := edsF_one_mod_three (by decide)
theorem edsF_p397 : edsF 397 = 72 ^ 52536 := edsF_one_mod_three (by decide)
theorem edsF_p433 : edsF 433 = 72 ^ 62496 := edsF_one_mod_three (by decide)

end TDLean.Millennium.RVZEds

-- guards --

open TDLean.Millennium.RVZEds in
/-- info: 'TDLean.Millennium.RVZEds.eds_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eds_unique

open TDLean.Millennium.RVZEds in
/-- info: 'TDLean.Millennium.RVZEds.edsF_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edsF_odd

open TDLean.Millennium.RVZEds in
/-- info: 'TDLean.Millennium.RVZEds.edsF_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edsF_even

open TDLean.Millennium.RVZEds in
/-- info: 'TDLean.Millennium.RVZEds.edsF_pm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edsF_pm

open TDLean.Millennium.RVZEds in
/-- info: 'TDLean.Millennium.RVZEds.edsF_p433' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms edsF_p433
