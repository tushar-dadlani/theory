import Mathlib.Data.Nat.GCD.Basic

/-!
# BSD rank 1 for `y² = x³ − 25x`: the small points, choice-free

The congruent-number curve `E : y² = x³ − 25x` (Cremona 800, `n = 5`). A rational point has
`x = p/d²` in lowest terms and `p (p² − 25d⁴) = k²` for an integer `k`. The height descent of
`BSD800RankBridge.lean` stops at naive height `max(|p|, d²) ≤ 157`; this file lists those points
by a kernel computation over `0 ≤ |p| ≤ 157`, `1 ≤ d ≤ 12`:

* **`small_pos`**: `p ≥ 0` gives `(p, d) ∈ {(0, 1), (5, 1), (45, 1), (25, 2)}`;
* **`small_neg`**: `p = −a < 0` gives `(a, d) ∈ {(0, 1), (5, 1), (4, 1), (5, 3)}`.

These are `x ∈ {0, ±5}` (2-torsion), `x = −4` (`±P`, `P = (−4, 6)`), and `x = 25/4, 45, −5/9`
(`±(P + T)` for the three 2-torsion points `T`).

A non-square certificate is `s² < n < (s + 1)²` for the binary-search root `s`; no correctness of
the root is needed. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-- Binary search for `⌊√n⌋` with fuel (only used as a certificate candidate). -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
      if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n then isqrtAux n f ((lo + hi) / 2) hi
      else isqrtAux n f lo ((lo + hi) / 2)

def isqrt (n : ℕ) : ℕ := isqrtAux n 64 0 (n + 1)

/-- `n` lies strictly between two consecutive squares. -/
def notSq (n : ℕ) : Bool :=
  decide (isqrt n * isqrt n < n) && decide (n < (isqrt n + 1) * (isqrt n + 1))

theorem notSq_spec {n : ℕ} (h : notSq n = true) (k : ℕ) : k * k ≠ n := by
  intro hk
  simp only [notSq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  generalize isqrt n = s at h1 h2
  rw [← hk] at h1 h2
  have a1 : s < k := Nat.mul_self_lt_mul_self_iff.mp h1
  have a2 : k < s + 1 := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

/-- The points with `p ≥ 0`. -/
def goodP (a d : ℕ) : Bool :=
  (a == 0 && d == 1) || (a == 5 && d == 1) || (a == 45 && d == 1) || (a == 25 && d == 2)

/-- The points with `p = −a ≤ 0`. -/
def goodN (a d : ℕ) : Bool :=
  (a == 0 && d == 1) || (a == 5 && d == 1) || (a == 4 && d == 1) || (a == 5 && d == 3)

def okP (a d : ℕ) : Bool :=
  !(Nat.gcd a d == 1) || decide (a * a < 25 * d ^ 4) || notSq (a * (a * a - 25 * d ^ 4)) ||
    goodP a d

def okN (a d : ℕ) : Bool :=
  !(Nat.gcd a d == 1) || decide (25 * d ^ 4 < a * a) || notSq (a * (25 * d ^ 4 - a * a)) ||
    goodN a d

def chkRow (a : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => okP a (i + 1) && okN a (i + 1) && chkRow a i

def chkAll : ℕ → Bool
  | 0 => true
  | a + 1 => chkRow a 12 && chkAll a

theorem chkAll_true : chkAll 158 = true := by decide +kernel

theorem chkRow_spec {a : ℕ} : ∀ {n : ℕ}, chkRow a n = true → ∀ d, 1 ≤ d → d ≤ n →
    okP a d = true ∧ okN a d = true
  | 0, _, d, h1, h2 => absurd (Nat.le_trans h1 h2) (by decide)
  | n + 1, h, d, h1, h2 => by
    simp only [chkRow, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hn⟩, hr⟩ := h
    rcases Nat.lt_or_ge d (n + 1) with hd | hd
    · exact chkRow_spec hr d h1 (Nat.le_of_lt_succ hd)
    · have : d = n + 1 := Nat.le_antisymm h2 hd
      subst this
      exact ⟨hp, hn⟩

theorem chkAll_spec : ∀ {m : ℕ}, chkAll m = true → ∀ a, a < m → chkRow a 12 = true
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | m + 1, h, a, ha => by
    simp only [chkAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a m with h' | h'
    · exact chkAll_spec h.2 a h'
    · have : a = m := Nat.le_antisymm (Nat.le_of_lt_succ ha) h'
      subst this
      exact h.1

theorem ok_of_small {a d : ℕ} (ha : a ≤ 157) (hd1 : 1 ≤ d) (hd : d ≤ 12) :
    okP a d = true ∧ okN a d = true :=
  chkRow_spec (chkAll_spec chkAll_true a (Nat.lt_succ_of_le ha)) d hd1 hd

/-- **Small points with `p ≥ 0`.** -/
theorem small_pos {a d k : ℕ} (ha : a ≤ 157) (hd1 : 1 ≤ d) (hd : d ≤ 12) (hg : Nat.gcd a d = 1)
    (hle : 25 * d ^ 4 ≤ a * a) (hk : a * (a * a - 25 * d ^ 4) = k * k) : goodP a d = true := by
  have h := (ok_of_small ha hd1 hd).1
  simp only [okP, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · rw [hg] at h; exact absurd h (by decide)
  · exact absurd hle (Nat.not_le_of_lt h)
  · exact absurd hk.symm (notSq_spec h k)
  · exact h

/-- **Small points with `p = −a ≤ 0`.** -/
theorem small_neg {a d k : ℕ} (ha : a ≤ 157) (hd1 : 1 ≤ d) (hd : d ≤ 12) (hg : Nat.gcd a d = 1)
    (hle : a * a ≤ 25 * d ^ 4) (hk : a * (25 * d ^ 4 - a * a) = k * k) : goodN a d = true := by
  have h := (ok_of_small ha hd1 hd).2
  simp only [okN, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · rw [hg] at h; exact absurd h (by decide)
  · exact absurd hle (Nat.not_le_of_lt h)
  · exact absurd hk.symm (notSq_spec h k)
  · exact h

end TDLean.Millennium.BSD.CF800

