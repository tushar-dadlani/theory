import TDLean.Millennium.BSDp1Leg
import TDLean.Millennium.ClassNoBC2

/-!
# `Zhao p ⟺ p ≠ x² + 32y²`: a sound and complete Boolean checker (choice-free)

For a prime `p ≡ 1 (mod 8)` the quartic condition `P1.Zhao p` (`(−4)^{(p−1)/8} ≢ 1 mod p`,
`BSDp1Leg`) is equivalent to `p ≠ x² + 32y²` by Barrucand–Cohn. This file gives a checker
`chkZ p` whose truth implies that equivalence at `p`; the kernel evaluates it on `[0, 20000)` in
`BSDp1ZhaoCheckA`/`BSDp1ZhaoCheckB`, assembled in `BSDp1ZhaoIff`.

* `zv p = ((p − 4)^{(p−1)/8} % p == 1)` (kernel `Nat.pow`/`Nat.mod`):
  **`zv_sound`** / **`zv_complete`**: for `p ≥ 5`, `zv p = true ⟺ (p : ℤ) ∣ (−4)^{(p−1)/8} − 1`.
* `is32B p` (`ClassNoBC2`) searches `y` with `32y² ≤ p` and tests `p − 32y²` for a square with
  the guess `isq`; it is sound (`ClassNo.is32B_sound`). Completeness needs the guess to be the
  true root wherever it is used: `rOk p` checks `s² ≤ n < (s + 1)²` for `s = isq n`,
  `n = p − 32y²`, at every `y` with `32y² ≤ p`. **`is32B_complete`**: `rOk p p 0 = true` and
  `p = x² + 32y²` ⟹ `is32B p = true`.
* `chkZ p = (p % 8 ≠ 1) ∨ hasDiv p ∨ p < 2 ∨ (rOk p p 0 ∧ zv p = is32B p)`.
* **`zhao_iff_of_chk`**: `chkZ p = true`, `p` prime, `p ≡ 1 (8)` ⟹
  `(Zhao p ↔ ∀ x y : ℕ, p ≠ x² + 32y²)`.

Tier `[propext, Quot.sound]` or less.
-/

namespace TDLean.Millennium.BSD.ZC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.ClassNo (hasDiv hasDiv_sound isq is32B is32B_sound y32Loop)
open TDLean.Millennium.BSD.P1 (Zhao dvd_pow_subP1)

/-! ## 1. The power test -/

/-- `(−4)^{(p−1)/8} ≡ 1 (mod p)`, computed as `(p − 4)^{(p−1)/8} % p = 1`. -/
def zv (p : Nat) : Bool := decide ((p - 4) ^ ((p - 1) / 8) % p = 1)

/-- `p ∣ (p − 4)^k − (−4)^k` in `ℤ`. -/
theorem dvd_cast_sub {p : Nat} (h4 : 4 ≤ p) (k : Nat) :
    (p : ℤ) ∣ (((p - 4) ^ k : Nat) : ℤ) - (-4) ^ k := by
  have e : (((p - 4) ^ k : Nat) : ℤ) = ((p : ℤ) - 4) ^ k := by
    rw [Nat.cast_pow, Nat.cast_sub h4]; rfl
  rw [e]
  exact dvd_pow_subP1 ⟨1, by ring⟩ k

/-- `N % p = 1 ⟹ p ∣ N − 1` in `ℤ`. -/
theorem dvd_of_mod_one {N p : Nat} (h : N % p = 1) : (p : ℤ) ∣ (N : ℤ) - 1 := by
  have e := Nat.div_add_mod N p
  generalize N / p = q at e
  rw [h] at e
  have e' := congrArg (Nat.cast : Nat → ℤ) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at e'
  exact ⟨(q : ℤ), by rw [← e']; ring⟩

/-- `p ∣ r − 1` with `0 ≤ r < p`, `2 ≤ p` ⟹ `r = 1`. -/
theorem eq_one_of_dvd {r p : Int} (h0 : 0 ≤ r) (h1 : r < p) (h2 : 2 ≤ p) (d : Int)
    (hd : r - 1 = p * d) : r = 1 := by
  rcases Int.lt_trichotomy d 0 with hn | hz | hpos
  · have : p * d ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    generalize p * d = M at hd this
    omega
  · rw [hz, Int.mul_zero] at hd; omega
  · have : p * 1 ≤ p * d := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    generalize p * d = M at hd this
    omega

/-- `p ∣ N − 1` in `ℤ`, `2 ≤ p` ⟹ `N % p = 1`. -/
theorem mod_one_of_dvd {N p : Nat} (hp : 2 ≤ p) (h : (p : ℤ) ∣ (N : ℤ) - 1) : N % p = 1 := by
  obtain ⟨c, hc⟩ := h
  have e := Nat.div_add_mod N p
  have hlt : N % p < p := Nat.mod_lt N (by omega)
  generalize N / p = q at e
  generalize N % p = r at e hlt ⊢
  have e' := congrArg (Nat.cast : Nat → ℤ) e
  simp only [Nat.cast_add, Nat.cast_mul] at e'
  have hd : (r : ℤ) - 1 = (p : ℤ) * (c - q) := by rw [Int.mul_sub, ← hc, ← e']; ring
  have := eq_one_of_dvd (Int.natCast_nonneg r) (by omega) (by omega) _ hd
  omega

theorem zv_sound {p : Nat} (h5 : 5 ≤ p) (h : zv p = true) :
    (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - 1 := by
  have h1 : (p - 4) ^ ((p - 1) / 8) % p = 1 := of_decide_eq_true h
  obtain ⟨a, ha⟩ := dvd_of_mod_one h1
  obtain ⟨b, hb⟩ := dvd_cast_sub (show 4 ≤ p by omega) ((p - 1) / 8)
  exact ⟨a - b, by rw [Int.mul_sub, ← ha, ← hb]; ring⟩

theorem zv_complete {p : Nat} (h5 : 5 ≤ p) (h : (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - 1) :
    zv p = true := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := dvd_cast_sub (show 4 ≤ p by omega) ((p - 1) / 8)
  have := mod_one_of_dvd (show 2 ≤ p by omega) ⟨a + b, by rw [Int.mul_add, ← ha, ← hb]; ring⟩
  exact decide_eq_true this

/-! ## 2. Completeness of the `x² + 32y²` search -/

/-- `isq n` is the integer square root of `n`: `s² ≤ n < (s + 1)²`. -/
def sqOk (n : Nat) : Bool := decide (isq n * isq n ≤ n) && decide (n < (isq n + 1) * (isq n + 1))

theorem sq_of_sqOk {n x : Nat} (h : sqOk n = true) (hx : x * x = n) : isq n * isq n = n := by
  simp only [sqOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  generalize isq n = s at h1 h2 ⊢
  cases Nat.lt_or_ge s x with
  | inl hlt =>
    have : (s + 1) * (s + 1) ≤ x * x := Nat.mul_le_mul hlt hlt
    generalize (s + 1) * (s + 1) = A at h2 this
    generalize x * x = X at hx this
    exact (show False by omega).elim
  | inr hge =>
    have : x * x ≤ s * s := Nat.mul_le_mul hge hge
    generalize s * s = S at h1 this ⊢
    generalize x * x = X at hx this
    omega

/-- `sqOk (p − 32y²)` at every `y ≥ y₀` with `32y² ≤ p` (fuel `f`). -/
def rOk (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, y => if p < 32 * (y * y) then true else sqOk (p - 32 * (y * y)) && rOk p f (y + 1)

theorem sq_mono {a b : Nat} (h : a ≤ b) : 32 * (a * a) ≤ 32 * (b * b) :=
  Nat.mul_le_mul_left 32 (Nat.mul_le_mul h h)

theorem y32Loop_complete (p : Nat) (f : Nat) : ∀ y₀, rOk p f y₀ = true → ∀ x y, y₀ ≤ y →
    y < y₀ + f → p = x * x + 32 * (y * y) → y32Loop p f y₀ = true := by
  induction f with
  | zero => intro y₀ _ x y h1 h2 _; exact (show False by omega).elim
  | succ f ih =>
    intro y₀ hr x y h1 h2 he
    change (if p < 32 * (y₀ * y₀) then true
      else sqOk (p - 32 * (y₀ * y₀)) && rOk p f (y₀ + 1)) = true at hr
    change (if p < 32 * (y₀ * y₀) then false
      else if isq (p - 32 * (y₀ * y₀)) * isq (p - 32 * (y₀ * y₀)) = p - 32 * (y₀ * y₀) then true
      else y32Loop p f (y₀ + 1)) = true
    by_cases c1 : p < 32 * (y₀ * y₀)
    · have := sq_mono h1
      generalize 32 * (y₀ * y₀) = A at c1 this
      generalize 32 * (y * y) = B at he this
      exact (show False by omega).elim
    · rw [if_neg c1] at hr ⊢
      rw [Bool.and_eq_true] at hr
      by_cases c2 : isq (p - 32 * (y₀ * y₀)) * isq (p - 32 * (y₀ * y₀)) = p - 32 * (y₀ * y₀)
      · rw [if_pos c2]
      · rw [if_neg c2]
        cases Nat.lt_or_ge y₀ y with
        | inl hlt => exact ih (y₀ + 1) hr.2 x y hlt (by omega) he
        | inr hge =>
          have hy : y = y₀ := Nat.le_antisymm hge h1
          subst hy
          exact absurd (sq_of_sqOk (x := x) hr.1 (by omega)) c2

theorem is32B_complete {p : Nat} (hp : 1 ≤ p) (hr : rOk p p 0 = true) {x y : Nat}
    (he : p = x ^ 2 + 32 * y ^ 2) : is32B p = true := by
  rw [Nat.pow_two, Nat.pow_two] at he
  have hy : y ≤ y * y := Nat.le_mul_self y
  have hyp : y < 0 + p := by
    generalize y * y = Y at he hy
    generalize x * x = X at he
    omega
  exact y32Loop_complete p p 0 hr x y (Nat.zero_le y) hyp he

/-! ## 3. The checker -/

/-- The check at `p`: `Zhao p` agrees with `p ≠ x² + 32y²` (when `p` is a prime `≡ 1 mod 8`). -/
def chkZ (p : Nat) : Bool :=
  p % 8 != 1 || hasDiv p || decide (p < 2) || (rOk p p 0 && (zv p == is32B p))

theorem chkZ_main {p : Nat} (h : chkZ p = true) (hp : IsPrime p) (h8 : p % 8 = 1) :
    rOk p p 0 = true ∧ zv p = is32B p := by
  simp only [chkZ, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact absurd h8 h
  · exact absurd hp (hasDiv_sound h)
  · exact absurd hp.1 (by omega)
  · exact h

/-- **`Zhao p ⟺ p ≠ x² + 32y²`** at a prime `p ≡ 1 (mod 8)` passing the check. -/
theorem zhao_iff_of_chk {p : Nat} (h : chkZ p = true) (hp : IsPrime p) (h8 : p % 8 = 1) :
    Zhao p ↔ ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2 := by
  obtain ⟨hr, he⟩ := chkZ_main h hp h8
  have h5 : 5 ≤ p := by have := hp.1; omega
  constructor
  · intro hz x y hxy
    have h32 := is32B_complete (by omega) hr hxy
    rw [← he] at h32
    exact hz (zv_sound h5 h32)
  · intro hne hd
    have hzv := zv_complete h5 hd
    rw [he] at hzv
    obtain ⟨x, y, e⟩ := is32B_sound hzv
    exact hne x y e

/-! ## 4. Ranges -/

/-- `chkZ` holds on `[lo, lo + k)`. -/
def zRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => chkZ lo && zRange (lo + 1) k

theorem zRange_spec (k : Nat) : ∀ lo, zRange lo k = true → ∀ i, lo ≤ i → i < lo + k →
    chkZ i = true := by
  induction k with
  | zero => intro lo _ i h1 h2; exact (show False by omega).elim
  | succ k ih =>
    intro lo h i h1 h2
    change (chkZ lo && zRange (lo + 1) k) = true at h
    rw [Bool.and_eq_true] at h
    cases Nat.lt_or_ge lo i with
    | inl hlt => exact ih (lo + 1) h.2 i hlt (by omega)
    | inr hge =>
      have : i = lo := Nat.le_antisymm hge h1
      rw [this]; exact h.1

theorem zRange_cons {lo m n : Nat} (h1 : zRange lo m = true) (h2 : zRange (lo + m) n = true) :
    zRange lo (m + n) = true := by
  induction m generalizing lo with
  | zero => rw [Nat.zero_add]; rw [Nat.add_zero] at h2; exact h2
  | succ m ih =>
    rw [Nat.add_right_comm]
    change (chkZ lo && zRange (lo + 1) (m + n)) = true
    change (chkZ lo && zRange (lo + 1) m) = true at h1
    rw [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 (by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact h2)⟩

/-- `zRange_cons` with the boundary arithmetic as separate equations. -/
theorem zcons {lo m mid n k : Nat} (h1 : zRange lo m = true) (h2 : zRange mid n = true)
    (e1 : lo + m = mid) (e2 : m + n = k) : zRange lo k = true := by
  subst e1; subst e2; exact zRange_cons h1 h2

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.zhao_iff_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zhao_iff_of_chk

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_spec

/-- info: 'TDLean.Millennium.BSD.ZC.zcons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zcons
