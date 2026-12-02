import TDLean.Millennium.ClassNoBC3a
import TDLean.Millennium.ClassNoBC3b
import TDLean.Millennium.ClassNoBC3c
import TDLean.Millennium.ClassNoBC3d
import TDLean.Millennium.ClassNoBC3e
import TDLean.Millennium.ClassNoBC3f

/-!
# Barrucand–Cohn for all primes `p < 20000` (choice-free, kernel-checked)

`h(−4p)` is `classNo (4 * p)`, the number of reduced primitive forms of discriminant `−4p`
(`ClassNoBC1`).

* **`bc_lt_20000`**: for a prime `p ≡ 1 (mod 8)` with `p < 20000` and `p ≠ x² + 32y²`,
  `h(−4p) ≡ 4 (mod 8)`;
* **`four_dvd_lt_20000`**: for a prime `p ≡ 1 (mod 8)` with `p < 20000`, `4 ∣ h(−4p)`.

Together with `classNo_four_p_even` (`2 ∣ h(−4p)` for every prime `p ≡ 1 (4)`, a uniform proof)
these are the class-number inputs for `v₂(S_p) = 4` (`docs/patterns.md`, Round 5) in the range
`p < 20000`, which contains the D14 data range (`p < 12000`).

## What a uniform proof still needs

Involutions on reduced forms give only the parity: the one natural involution on reduced forms
is inversion `(a, b, c) ↦ (a, −b, c)`, and its two fixed points give `classNo_four_p_even`.
For all `p`, the missing steps are:
1. Reduction theory: each form is equivalent to exactly one reduced form, and the classes form a
   group under composition. Then `h` is the order of that group, and inversion fixes exactly
   `1` and `J = [(2, 2, (p+1)/2)]`.
2. Genus theory: `χ₋₄` of an odd value represented by the form is a nontrivial character on
   classes. Then `4 ∣ h` for `p ≡ 1 (8)`, because `J` is in the principal genus.
3. The level above that: `8 ∣ h` iff `J` is a fourth power, iff the classes `X` with `X² = J` lie
   in the principal genus. Showing that this happens exactly when `p = x² + 32y²` is the
   quartic-symbol computation of Barrucand–Cohn and Hasse.

Dirichlet's formula `h(−4p) = 2 Σ_{0<k<p/4} (k/p)` (for `p ≡ 1 (4)`) does not give a shortcut,
because it has no known elementary proof.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.ClassNo

open TDLean.Factor.EuclidLoop (IsPrime)

/-- `rangeOk_cons` with the boundary arithmetic as separate equations (keeps elaboration shallow). -/
theorem rcons {lo m mid n k : Nat} (h1 : rangeOk lo m = true) (h2 : rangeOk mid n = true)
    (e1 : lo + m = mid) (e2 : m + n = k) : rangeOk lo k = true := by
  subst e1; subst e2; exact rangeOk_cons h1 h2

/-- The check passes on `[0, 20000)`. -/
theorem rangeOk_20000 : rangeOk 0 20000 = true := by
  have a1 : rangeOk 0 1000 = true := rangeOk_blk0
  have a2 : rangeOk 0 2000 = true := rcons a1 rangeOk_blk1 rfl rfl
  have a3 : rangeOk 0 3000 = true := rcons a2 rangeOk_blk2 rfl rfl
  have a4 : rangeOk 0 4000 = true := rcons a3 rangeOk_blk3 rfl rfl
  have a5 : rangeOk 0 5000 = true := rcons a4 rangeOk_blk4 rfl rfl
  have a6 : rangeOk 0 6000 = true := rcons a5 rangeOk_blk5 rfl rfl
  have a7 : rangeOk 0 7000 = true := rcons a6 rangeOk_blk6 rfl rfl
  have a8 : rangeOk 0 8000 = true := rcons a7 rangeOk_blk7 rfl rfl
  have a9 : rangeOk 0 9000 = true := rcons a8 rangeOk_blk8 rfl rfl
  have a10 : rangeOk 0 10000 = true := rcons a9 rangeOk_blk9 rfl rfl
  have a11 : rangeOk 0 11000 = true := rcons a10 rangeOk_blk10 rfl rfl
  have a12 : rangeOk 0 12000 = true := rcons a11 rangeOk_blk11 rfl rfl
  have a13 : rangeOk 0 13000 = true := rcons a12 rangeOk_blk12 rfl rfl
  have a14 : rangeOk 0 14000 = true := rcons a13 rangeOk_blk13 rfl rfl
  have a15 : rangeOk 0 15000 = true := rcons a14 rangeOk_blk14 rfl rfl
  have a16 : rangeOk 0 16000 = true := rcons a15 rangeOk_blk15 rfl rfl
  have a17 : rangeOk 0 17000 = true := rcons a16 rangeOk_blk16 rfl rfl
  have a18 : rangeOk 0 18000 = true := rcons a17 rangeOk_blk17 rfl rfl
  have a19 : rangeOk 0 19000 = true := rcons a18 rangeOk_blk18 rfl rfl
  have a20 : rangeOk 0 20000 = true := rcons a19 rangeOk_blk19 rfl rfl
  exact a20

theorem chk_lt_20000 {p : Nat} (hlt : p < 20000) : chk p = true :=
  rangeOk_spec 20000 0 rangeOk_20000 p (Nat.zero_le p) hlt

/-- **Barrucand–Cohn, `p < 20000`**: a prime `p ≡ 1 (mod 8)` that is not `x² + 32y²` has
`h(−4p) ≡ 4 (mod 8)`. -/
theorem bc_lt_20000 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) : classNo (4 * p) % 8 = 4 :=
  bc_of_chk (chk_lt_20000 hlt) hp h8 hne

/-- **`4 ∣ h(−4p)`** for primes `p ≡ 1 (mod 8)`, `p < 20000`. -/
theorem four_dvd_lt_20000 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000) :
    classNo (4 * p) % 4 = 0 :=
  four_dvd_of_chk (chk_lt_20000 hlt) hp h8

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_20000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_20000

/-- info: 'TDLean.Millennium.ClassNo.bc_lt_20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.bc_lt_20000

/-- info: 'TDLean.Millennium.ClassNo.four_dvd_lt_20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.four_dvd_lt_20000
