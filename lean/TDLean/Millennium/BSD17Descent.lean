import Mathlib.Data.Nat.GCD.Basic

/-!
# BSD rank 2 for `y² = x³ − 17x`: the small points, choice-free

A rational point of `E : y² = x³ − 17x` has `x = p/d²` in lowest terms and
`p (p² − 17d⁴) = k²` for an integer `k`. The height descent of `BSD17RankBridge.lean` stops at
naive height `max(|p|, d²) ≤ 184`; this file lists those points by a kernel computation over
`0 ≤ |p| ≤ 184`, `1 ≤ d ≤ 13`:

* **`small_pos`**: `p ≥ 0` gives `(p, d) ∈ {(0, 1), (9, 1), (17, 1), (17, 2), (49, 3), (81, 4)}`;
* **`small_neg`**: `p = −a < 0` gives `(a, d) ∈ {(0, 1), (4, 1), (1, 1), (17, 3), (4, 5), (153, 7)}`.

These are `x = 0` (`T`), `x = −1, −4` (`±P₁`, `±P₂`), `x = 9, 17, 17/4, −17/9` (`±(P₂ − P₁)`,
`±P₁ + T`, `±P₂ + T`, `±(P₂ − P₁) + T`), `x = 49/9, −153/49` (`±(P₁ + P₂)`, `+ T`) and
`x = 81/16, −4/25` (`±2P₁`, `±(2P₁ − P₂)`).

A non-square certificate is `s² < n < (s + 1)²` for the binary-search root `s`; no correctness of
the root is needed. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF17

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
  (a == 0 && d == 1) || (a == 9 && d == 1) || (a == 17 && d == 1) || (a == 17 && d == 2) ||
    (a == 49 && d == 3) || (a == 81 && d == 4)

/-- The points with `p = −a ≤ 0`. -/
def goodN (a d : ℕ) : Bool :=
  (a == 0 && d == 1) || (a == 4 && d == 1) || (a == 1 && d == 1) || (a == 17 && d == 3) ||
    (a == 4 && d == 5) || (a == 153 && d == 7)

def okP (a d : ℕ) : Bool :=
  !(Nat.gcd a d == 1) || decide (a * a < 17 * d ^ 4) || notSq (a * (a * a - 17 * d ^ 4)) ||
    goodP a d

def okN (a d : ℕ) : Bool :=
  !(Nat.gcd a d == 1) || decide (17 * d ^ 4 < a * a) || notSq (a * (17 * d ^ 4 - a * a)) ||
    goodN a d

def chkRow (a : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => okP a (i + 1) && okN a (i + 1) && chkRow a i

def chkAll : ℕ → Bool
  | 0 => true
  | a + 1 => chkRow a 13 && chkAll a

theorem chkAll_true : chkAll 185 = true := by decide +kernel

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

theorem chkAll_spec : ∀ {m : ℕ}, chkAll m = true → ∀ a, a < m → chkRow a 13 = true
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | m + 1, h, a, ha => by
    simp only [chkAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a m with h' | h'
    · exact chkAll_spec h.2 a h'
    · have : a = m := Nat.le_antisymm (Nat.le_of_lt_succ ha) h'
      subst this
      exact h.1

theorem ok_of_small {a d : ℕ} (ha : a ≤ 184) (hd1 : 1 ≤ d) (hd : d ≤ 13) :
    okP a d = true ∧ okN a d = true :=
  chkRow_spec (chkAll_spec chkAll_true a (Nat.lt_succ_of_le ha)) d hd1 hd

/-- **Small points with `p ≥ 0`.** -/
theorem small_pos {a d k : ℕ} (ha : a ≤ 184) (hd1 : 1 ≤ d) (hd : d ≤ 13) (hg : Nat.gcd a d = 1)
    (hle : 17 * d ^ 4 ≤ a * a) (hk : a * (a * a - 17 * d ^ 4) = k * k) : goodP a d = true := by
  have h := (ok_of_small ha hd1 hd).1
  simp only [okP, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · rw [hg] at h; exact absurd h (by decide)
  · exact absurd hle (Nat.not_le_of_lt h)
  · exact absurd hk.symm (notSq_spec h k)
  · exact h

/-- **Small points with `p = −a ≤ 0`.** -/
theorem small_neg {a d k : ℕ} (ha : a ≤ 184) (hd1 : 1 ≤ d) (hd : d ≤ 13) (hg : Nat.gcd a d = 1)
    (hle : a * a ≤ 17 * d ^ 4) (hk : a * (17 * d ^ 4 - a * a) = k * k) : goodN a d = true := by
  have h := (ok_of_small ha hd1 hd).2
  simp only [okN, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · rw [hg] at h; exact absurd h (by decide)
  · exact absurd hle (Nat.not_le_of_lt h)
  · exact absurd hk.symm (notSq_spec h k)
  · exact h

end TDLean.Millennium.BSD.CF17

