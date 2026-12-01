import TDLean.Millennium.BSD800Descent

/-!
# `y² = x³ − 1681x`: the small points, choice-free

A rational point of `E : y² = x³ − 1681x` has `x = a/d²` in lowest terms with
`a ∈ {±1, ±41} · ℤ²` (`CF41.uclass41`) and `|a| (|a|² − 1681d⁴) = ±k²`. The descent of
`BSD41DescentCF5` stops at weighted height `max(|a|, 41d²) ≤ 29540`; this file lists those points
by a kernel computation over `|a| ∈ {u² : u ≤ 171} ∪ {41u² : u ≤ 26}`, `1 ≤ d ≤ 26`:

* **`small_pos41`**: `a > 0` gives `(a, d) ∈ {(841, 1), (1681, 3), (1025, 4), (18081, 20)}`;
* **`small_neg41`**: `a = −A < 0` gives `(A, d) ∈ {(9, 1), (656, 5), (64, 5), (16400, 21)}`.

These are the eight points `±(Tₖ + S_c)` of small height (`P₁ = (−9, 120)`, `P₂ = (841, 24360)`,
...). The non-square certificate is `CF800.notSq`. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (notSq notSq_spec)

def goodP41 (A d : ℕ) : Bool :=
  (A == 841 && d == 1) || (A == 1681 && d == 3) || (A == 1025 && d == 4) || (A == 18081 && d == 20)

def goodN41 (A d : ℕ) : Bool :=
  (A == 9 && d == 1) || (A == 656 && d == 5) || (A == 64 && d == 5) || (A == 16400 && d == 21)

def okP41 (A d : ℕ) : Bool :=
  A == 0 || decide (A * A = 1681 * d ^ 4) || !(Nat.gcd A d == 1) || decide (A * A < 1681 * d ^ 4) ||
    notSq (A * (A * A - 1681 * d ^ 4)) || goodP41 A d

def okN41 (A d : ℕ) : Bool :=
  A == 0 || decide (A * A = 1681 * d ^ 4) || !(Nat.gcd A d == 1) || decide (1681 * d ^ 4 < A * A) ||
    notSq (A * (1681 * d ^ 4 - A * A)) || goodN41 A d

def chkRow41 (A : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => okP41 A (i + 1) && okN41 A (i + 1) && chkRow41 A i

/-- `A = u²` for `m ≤ u < m + n`. -/
def chkB41 (m : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chkRow41 ((m + n) * (m + n)) 26 && chkB41 m n

/-- `A = 41u²` for `u < m`. -/
def chkF41 : ℕ → Bool
  | 0 => true
  | u + 1 => chkRow41 (41 * (u * u)) 26 && chkF41 u

theorem chkB41_0 : chkB41 0 43 = true := by decide +kernel
theorem chkB41_1 : chkB41 43 43 = true := by decide +kernel
theorem chkB41_2 : chkB41 86 43 = true := by decide +kernel
theorem chkB41_3 : chkB41 129 43 = true := by decide +kernel
theorem chkF41_true : chkF41 27 = true := by decide +kernel

theorem chkRow_spec41 {A : ℕ} : ∀ {n : ℕ}, chkRow41 A n = true → ∀ d, 1 ≤ d → d ≤ n →
    okP41 A d = true ∧ okN41 A d = true
  | 0, _, d, h1, h2 => absurd (Nat.le_trans h1 h2) (by decide)
  | n + 1, h, d, h1, h2 => by
    simp only [chkRow41, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hn⟩, hr⟩ := h
    rcases Nat.lt_or_ge d (n + 1) with hd | hd
    · exact chkRow_spec41 hr d h1 (Nat.le_of_lt_succ hd)
    · have : d = n + 1 := Nat.le_antisymm h2 hd
      subst this
      exact ⟨hp, hn⟩

theorem chkB_spec41 {m : ℕ} : ∀ {n : ℕ}, chkB41 m n = true → ∀ u, m ≤ u → u < m + n →
    chkRow41 (u * u) 26 = true
  | 0, _, u, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega)
  | n + 1, h, u, h1, h2 => by
    simp only [chkB41, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge u (m + n) with h' | h'
    · exact chkB_spec41 h.2 u h1 h'
    · have : u = m + n := by omega
      subst this
      exact h.1

theorem chkSq_spec41 {u : ℕ} (hu : u ≤ 171) : chkRow41 (u * u) 26 = true := by
  rcases Nat.lt_or_ge u 43 with h | h
  · exact chkB_spec41 chkB41_0 u (Nat.zero_le _) h
  rcases Nat.lt_or_ge u 86 with h' | h'
  · exact chkB_spec41 chkB41_1 u h h'
  rcases Nat.lt_or_ge u 129 with h'' | h''
  · exact chkB_spec41 chkB41_2 u h' h''
  · exact chkB_spec41 chkB41_3 u h'' (by omega)

theorem chkF_spec41 : ∀ {m : ℕ}, chkF41 m = true → ∀ u, u < m →
    chkRow41 (41 * (u * u)) 26 = true
  | 0, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | m + 1, h, u, hu => by
    simp only [chkF41, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge u m with h' | h'
    · exact chkF_spec41 h.2 u h'
    · have : u = m := Nat.le_antisymm (Nat.le_of_lt_succ hu) h'
      subst this
      exact h.1

/-- The two shapes of `|a|`. -/
def Shape41 (A : ℕ) : Prop := ∃ u : ℕ, (A = u * u ∧ u ≤ 171) ∨ (A = 41 * (u * u) ∧ u ≤ 26)

theorem ok_of_small41 {A d : ℕ} (hA : Shape41 A) (hd1 : 1 ≤ d) (hd : d ≤ 26) :
    okP41 A d = true ∧ okN41 A d = true := by
  obtain ⟨u, ⟨rfl, hu⟩ | ⟨rfl, hu⟩⟩ := hA
  · exact chkRow_spec41 (chkSq_spec41 hu) d hd1 hd
  · exact chkRow_spec41 (chkF_spec41 chkF41_true u (Nat.lt_succ_of_le hu)) d hd1 hd

/-- **Small points with `a > 0`.** -/
theorem small_pos41 {A d k : ℕ} (hA : Shape41 A) (hd1 : 1 ≤ d) (hd : d ≤ 26)
    (hA0 : A ≠ 0) (hA1 : A * A ≠ 1681 * d ^ 4) (hg : Nat.gcd A d = 1) (hle : 1681 * d ^ 4 ≤ A * A)
    (hk : A * (A * A - 1681 * d ^ 4) = k * k) : goodP41 A d = true := by
  have h := (ok_of_small41 hA hd1 hd).1
  simp only [okP41, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact absurd h hA0
  · exact absurd h hA1
  · rw [hg] at h; exact absurd h (by decide)
  · exact absurd hle (Nat.not_le_of_lt h)
  · exact absurd hk.symm (notSq_spec h k)
  · exact h

/-- **Small points with `a = −A < 0`.** -/
theorem small_neg41 {A d k : ℕ} (hA : Shape41 A) (hd1 : 1 ≤ d) (hd : d ≤ 26)
    (hA0 : A ≠ 0) (hA1 : A * A ≠ 1681 * d ^ 4) (hg : Nat.gcd A d = 1) (hle : A * A ≤ 1681 * d ^ 4)
    (hk : A * (1681 * d ^ 4 - A * A) = k * k) : goodN41 A d = true := by
  have h := (ok_of_small41 hA hd1 hd).2
  simp only [okN41, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact absurd h hA0
  · exact absurd h hA1
  · rw [hg] at h; exact absurd h (by decide)
  · exact absurd hle (Nat.not_le_of_lt h)
  · exact absurd hk.symm (notSq_spec h k)
  · exact h

end TDLean.Millennium.BSD.CF41
