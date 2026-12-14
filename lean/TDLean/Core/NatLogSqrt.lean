import Mathlib.Data.Nat.Log
import Batteries.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Choice-free facts about mathlib's `Nat.log` and `Nat.sqrt`

Every lemma mathlib proves about `Nat.log` (`Mathlib/Data/Nat/Log.lean`) and `Nat.sqrt`
(`Mathlib/Data/Nat/Sqrt.lean`) depends on `Classical.choice`, through `grind`, `simp`, `lia`
and the ordered-semiring lemmas they use. This file proves the basic facts again, about the
same functions, using only core `Nat` lemmas and structural reasoning. The guards in
`TDLean/Audit/ConstructiveNatLogSqrt.lean` show that none of them uses `Classical.choice`.

* `Nat.sqrt`: `sqrt_le`, `lt_succ_sqrt` (`√n² ≤ n < (√n + 1)²`), the characterisation
  `sqrt_eq_iff`/`eq_sqrt_of`, `le_sqrt`, `sqrt_lt`, `sqrt_eq` (`√(n·n) = n`), `sqrt_eq'`,
  monotonicity `sqrt_le_sqrt`, `sqrt_le_self`.
* `Nat.log`: `pow_log_le`, `lt_pow_succ_log` (`b^(log b n) ≤ n < b^(log b n + 1)`), the
  characterisation `log_eq_iff`/`log_eq_of`, `log_of_lt`, `log_of_left_le_one`,
  `log_of_one_lt_of_le` (`log b n = log b (n / b) + 1`), `log_one_right`, `log_pow`,
  `pow_le_iff_le_log`, `log_lt_iff_lt_pow`, monotonicity `log_mono_right`.

Small values (`Nat.log 2 1000 = 9`, `Nat.sqrt 27 = 5`) follow from the characterisations
and `decide` on the bounds.
-/

namespace TDLean.Core.NatLogSqrt

/-! ## Auxiliary `Nat` arithmetic -/

theorem mul_self_le_mul_self {a b : ℕ} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

theorem mul_self_lt_mul_self {a b : ℕ} (h : a < b) : a * a < b * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h)) (Nat.mul_lt_mul_of_pos_right h
    (Nat.lt_of_le_of_lt (Nat.zero_le a) h))

theorem lt_of_mul_self_lt_mul_self {a b : ℕ} (h : a * a < b * b) : a < b :=
  Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h (mul_self_le_mul_self h')

theorem le_of_mul_self_le_mul_self {a b : ℕ} (h : a * a ≤ b * b) : a ≤ b :=
  Nat.le_of_not_lt fun h' => Nat.not_le_of_lt (mul_self_lt_mul_self h') h

theorem pow_pos' {b : ℕ} (n : ℕ) (hb : 0 < b) : 0 < b ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

theorem pow_le_pow_right' {b : ℕ} (hb : 0 < b) : ∀ {m n : ℕ}, m ≤ n → b ^ m ≤ b ^ n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hb)

theorem pow_lt_pow_succ' {b : ℕ} (hb : 1 < b) (n : ℕ) : b ^ n < b ^ (n + 1) := by
  rw [Nat.pow_succ]
  have h0 : 0 < b ^ n := pow_pos' n (Nat.lt_trans Nat.zero_lt_one hb)
  calc b ^ n = b ^ n * 1 := (Nat.mul_one _).symm
    _ < b ^ n * b := Nat.mul_lt_mul_of_pos_left hb h0

theorem pow_lt_pow_right' {b : ℕ} (hb : 1 < b) {m n : ℕ} (h : m < n) : b ^ m < b ^ n :=
  Nat.lt_of_lt_of_le (pow_lt_pow_succ' hb m)
    (pow_le_pow_right' (Nat.lt_trans Nat.zero_lt_one hb) h)

theorem pow_le_pow_iff_right' {b : ℕ} (hb : 1 < b) {m n : ℕ} : b ^ m ≤ b ^ n ↔ m ≤ n :=
  ⟨fun h => Nat.le_of_not_lt fun h' => Nat.not_le_of_lt (pow_lt_pow_right' hb h') h,
    pow_le_pow_right' (Nat.lt_trans Nat.zero_lt_one hb)⟩

theorem pow_lt_pow_iff_right' {b : ℕ} (hb : 1 < b) {m n : ℕ} : b ^ m < b ^ n ↔ m < n :=
  ⟨fun h => Nat.lt_of_not_le fun h' =>
      Nat.not_le_of_lt h (pow_le_pow_right' (Nat.lt_trans Nat.zero_lt_one hb) h'),
    pow_lt_pow_right' hb⟩

theorem lt_pow_self' {b : ℕ} (hb : 1 < b) : ∀ n : ℕ, n < b ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    rw [Nat.pow_succ]
    have ih := lt_pow_self' hb n
    have h2 : b ^ n * 2 ≤ b ^ n * b := Nat.mul_le_mul_left _ hb
    omega

/-! ## `Nat.sqrt` -/

/-- AM–GM over `ℕ`: `4ab ≤ (a + b)²`. -/
theorem am_gm (a b : ℕ) : 4 * a * b ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : (a + (a + d)) * (a + (a + d)) = 4 * a * (a + d) + d * d := by
      ring
    rw [e1]; exact Nat.le_add_right _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : (b + d + b) * (b + d + b) = 4 * (b + d) * b + d * d := by
      ring
    rw [e1]; exact Nat.le_add_right _ _

theorem iter_sq_le (n guess : ℕ) : Nat.sqrt.iter n guess * Nat.sqrt.iter n guess ≤ n := by
  induction guess using Nat.strongRecOn with
  | ind guess ih =>
    rw [Nat.sqrt.iter.eq_1]
    by_cases h : (guess + n / guess) / 2 < guess
    · rw [dif_pos h]; exact ih _ h
    · rw [dif_neg h]
      -- `guess ≤ (guess + n / guess) / 2` gives `guess ≤ n / guess`
      have h1 : guess ≤ n / guess := by
        have := Nat.le_of_not_lt h
        have h2 : guess * 2 ≤ guess + n / guess := (Nat.le_div_iff_mul_le (by decide)).1 this
        omega
      rcases Nat.eq_zero_or_pos guess with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      · exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.mul_div_le n guess)

theorem lt_iter_succ_sq (n guess : ℕ) (hn : n < (guess + 1) * (guess + 1)) :
    n < (Nat.sqrt.iter n guess + 1) * (Nat.sqrt.iter n guess + 1) := by
  induction guess using Nat.strongRecOn with
  | ind guess ih =>
    rw [Nat.sqrt.iter.eq_1]
    by_cases h : (guess + n / guess) / 2 < guess
    · rw [dif_pos h]
      apply ih _ h
      -- with `m = (g + n / g) / 2`: `4 g² (m + 1)² ≥ (2g (m + 1))² > ... > 4 g² n`
      have hg : 0 < guess := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      generalize hq : n / guess = q at h
      have hqd : n < guess * (q + 1) := by
        have h1 := Nat.div_add_mod n guess
        rw [hq] at h1
        have := Nat.mod_lt n hg
        rw [Nat.mul_succ]; omega
      generalize hm : (guess + q) / 2 = m at h
      have hm2 : guess + q < 2 * (m + 1) := by omega
      -- `4 g n < 4 g g (q + 1) ≤ ... `; use AM–GM: `4 g (q+1) ≤ (g + q + 1)² ≤ (2 (m+1))²`
      have h1 : 4 * guess * (q + 1) ≤ (guess + (q + 1)) * (guess + (q + 1)) := am_gm _ _
      have h2 : guess + (q + 1) ≤ 2 * (m + 1) := by omega
      have h3 : (guess + (q + 1)) * (guess + (q + 1)) ≤ (2 * (m + 1)) * (2 * (m + 1)) :=
        mul_self_le_mul_self h2
      have h4 : 4 * guess * n < 4 * guess * (guess * (q + 1)) :=
        Nat.mul_lt_mul_of_pos_left hqd (Nat.mul_pos (by decide) hg)
      have h5 : 4 * guess * (guess * (q + 1)) = guess * (4 * guess * (q + 1)) := by
        ring
      have h6 : guess * (4 * guess * (q + 1)) ≤ guess * ((2 * (m + 1)) * (2 * (m + 1))) :=
        Nat.mul_le_mul_left _ (Nat.le_trans h1 h3)
      have h7 : guess * ((2 * (m + 1)) * (2 * (m + 1))) = 4 * guess * ((m + 1) * (m + 1)) := by
        ring
      have h8 : 4 * guess * n < 4 * guess * ((m + 1) * (m + 1)) := by
        rw [← h7]; rw [h5] at h4; exact Nat.lt_of_lt_of_le h4 h6
      exact Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h8 (Nat.mul_le_mul_left _ h')
    · rw [dif_neg h]; exact hn

/-- The initial guess of `Nat.sqrt` is large enough. -/
theorem lt_init_sq (n : ℕ) :
    n < (1 <<< (n.log2 / 2 + 1) + 1) * (1 <<< (n.log2 / 2 + 1) + 1) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (n.log2 / 2 + 1) * 2 ^ (n.log2 / 2 + 1) := by
    rw [← Nat.pow_add]; exact pow_le_pow_right' (by decide) (by omega)
  have h3 := mul_self_le_mul_self (Nat.le_add_right (2 ^ (n.log2 / 2 + 1)) 1)
  omega

theorem sqrt_le (n : ℕ) : Nat.sqrt n * Nat.sqrt n ≤ n := by
  unfold Nat.sqrt
  by_cases h : n ≤ 1
  · rw [if_pos h]
    rcases n with _ | _ | n
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact absurd h (by omega)
  · rw [if_neg h]; exact iter_sq_le _ _

theorem lt_succ_sqrt (n : ℕ) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
  unfold Nat.sqrt
  by_cases h : n ≤ 1
  · rw [if_pos h]
    rcases n with _ | _ | n
    · decide
    · decide
    · exact absurd h (by omega)
  · rw [if_neg h]; exact lt_iter_succ_sq _ _ (lt_init_sq n)

theorem sqrt_le' (n : ℕ) : Nat.sqrt n ^ 2 ≤ n := by
  rw [Nat.pow_two]; exact sqrt_le n

theorem lt_succ_sqrt' (n : ℕ) : n < (Nat.sqrt n + 1) ^ 2 := by
  rw [Nat.pow_two]; exact lt_succ_sqrt n

theorem le_sqrt {m n : ℕ} : m ≤ Nat.sqrt n ↔ m * m ≤ n :=
  ⟨fun h => Nat.le_trans (mul_self_le_mul_self h) (sqrt_le n),
    fun h => Nat.le_of_lt_succ (lt_of_mul_self_lt_mul_self (Nat.lt_of_le_of_lt h (lt_succ_sqrt n)))⟩

theorem sqrt_lt {m n : ℕ} : Nat.sqrt m < n ↔ m < n * n :=
  ⟨fun h => Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h (le_sqrt.2 h'),
    fun h => Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h (le_sqrt.1 h')⟩

/-- Characterisation: `q = √n` iff `q² ≤ n < (q + 1)²`. -/
theorem eq_sqrt_of {n q : ℕ} (h1 : q * q ≤ n) (h2 : n < (q + 1) * (q + 1)) : Nat.sqrt n = q :=
  Nat.le_antisymm (Nat.le_of_lt_succ (sqrt_lt.2 h2)) (le_sqrt.2 h1)

theorem sqrt_eq_iff {n q : ℕ} : Nat.sqrt n = q ↔ q * q ≤ n ∧ n < (q + 1) * (q + 1) :=
  ⟨fun h => h ▸ ⟨sqrt_le n, lt_succ_sqrt n⟩, fun h => eq_sqrt_of h.1 h.2⟩

theorem sqrt_eq (n : ℕ) : Nat.sqrt (n * n) = n :=
  eq_sqrt_of (Nat.le_refl _) (mul_self_lt_mul_self (Nat.lt_succ_self n))

theorem sqrt_eq' (n : ℕ) : Nat.sqrt (n ^ 2) = n := by
  rw [Nat.pow_two]; exact sqrt_eq n

theorem sqrt_le_sqrt {m n : ℕ} (h : m ≤ n) : Nat.sqrt m ≤ Nat.sqrt n :=
  le_sqrt.2 (Nat.le_trans (sqrt_le m) h)

theorem sqrt_le_self (n : ℕ) : Nat.sqrt n ≤ n :=
  Nat.le_trans (Nat.le_mul_self _) (sqrt_le n)

theorem sqrt_zero : Nat.sqrt 0 = 0 := rfl
theorem sqrt_one : Nat.sqrt 1 = 1 := rfl

/-! ## `Nat.log` -/

theorem log_of_left_le_one {b : ℕ} (hb : b ≤ 1) (n : ℕ) : Nat.log b n = 0 := by
  rw [Nat.log, if_pos hb]

theorem log_eq_go {b : ℕ} (hb : 1 < b) (n : ℕ) : Nat.log b n = (Nat.log.go n b n).2 := by
  rw [Nat.log, if_neg (Nat.not_le_of_lt hb)]

theorem go_spec {n : ℕ} (hn : n ≠ 0) : ∀ (fuel b : ℕ), 1 < b → n < b ^ fuel →
    (Nat.log.go n b fuel).1 = n / b ^ (Nat.log.go n b fuel).2 ∧
      b ^ (Nat.log.go n b fuel).2 ≤ n ∧ n < b ^ ((Nat.log.go n b fuel).2 + 1)
  | 0, b, _, hf => by
    rw [Nat.pow_zero] at hf
    exact absurd hf (by omega)
  | fuel + 1, b, hb, hf => by
    rw [Nat.log.go]
    by_cases hnb : n < b
    · rw [if_pos hnb]
      refine ⟨by rw [Nat.pow_zero, Nat.div_one], ?_, ?_⟩
      · rw [Nat.pow_zero]; omega
      · rw [Nat.zero_add, Nat.pow_one]; exact hnb
    · rw [if_neg hnb]
      have hbb : 1 < b * b := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ (by omega))
      have hf' : n < (b * b) ^ fuel := by
        rcases fuel with _ | fuel
        · rw [Nat.zero_add, Nat.pow_one] at hf; exact absurd hf hnb
        · rw [← Nat.pow_two, ← Nat.pow_mul]
          exact Nat.lt_of_lt_of_le hf (pow_le_pow_right' (by omega) (by omega))
      obtain ⟨ih1, ih2, ih3⟩ := go_spec hn fuel (b * b) hbb hf'
      generalize Nat.log.go n (b * b) fuel = r at ih1 ih2 ih3
      obtain ⟨q, e⟩ := r
      simp only at ih1 ih2 ih3 ⊢
      have hb0 : 0 < b := by omega
      have hpe : (b * b) ^ e = b ^ (2 * e) := by rw [← Nat.pow_two, ← Nat.pow_mul]
      have hpe1 : (b * b) ^ (e + 1) = b ^ (2 * e) * b * b := by
        rw [Nat.pow_succ, hpe, Nat.mul_assoc]
      rw [hpe] at ih1 ih2
      rw [hpe1] at ih3
      by_cases hqb : q < b
      · rw [if_pos hqb]
        refine ⟨ih1, ih2, ?_⟩
        rw [ih1] at hqb
        show n < b ^ (2 * e + 1)
        rw [Nat.pow_succ, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul (pow_pos' _ hb0)).1 hqb
      · rw [if_neg hqb]
        have hqb' : b ≤ q := Nat.le_of_not_lt hqb
        rw [ih1] at hqb'
        have hle : b ^ (2 * e) * b ≤ n := by
          have := (Nat.le_div_iff_mul_le (pow_pos' _ hb0)).1 hqb'
          rw [Nat.mul_comm]; exact this
        refine ⟨?_, ?_, ?_⟩
        · rw [ih1, Nat.div_div_eq_div_mul, Nat.pow_succ]
        · rw [Nat.pow_succ]; exact hle
        · rw [Nat.pow_succ, Nat.pow_succ]
          exact ih3

theorem pow_log_le_and_lt {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) :
    b ^ Nat.log b n ≤ n ∧ n < b ^ (Nat.log b n + 1) := by
  rw [log_eq_go hb]
  exact (go_spec hn n b hb (lt_pow_self' hb n)).2

theorem pow_log_le_self {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) : b ^ Nat.log b n ≤ n :=
  (pow_log_le_and_lt hb hn).1

theorem lt_pow_succ_log_self {b n : ℕ} (hb : 1 < b) (n' : n ≠ 0) :
    n < b ^ (Nat.log b n + 1) :=
  (pow_log_le_and_lt hb n').2

/-- Characterisation: for `1 < b`, `log b n = k` iff `b^k ≤ n < b^(k+1)`. -/
theorem log_eq_of {b n k : ℕ} (hb : 1 < b) (h1 : b ^ k ≤ n) (h2 : n < b ^ (k + 1)) :
    Nat.log b n = k := by
  have hn : n ≠ 0 := fun h => by
    rw [h] at h1; exact absurd h1 (Nat.not_le_of_lt (pow_pos' _ (by omega)))
  obtain ⟨l1, l2⟩ := pow_log_le_and_lt hb hn
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right' hb).1 (Nat.lt_of_le_of_lt l1 h2))
  · exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right' hb).1 (Nat.lt_of_le_of_lt h1 l2))

theorem log_eq_iff {b n k : ℕ} (hb : 1 < b) (hn : n ≠ 0) :
    Nat.log b n = k ↔ b ^ k ≤ n ∧ n < b ^ (k + 1) :=
  ⟨fun h => h ▸ pow_log_le_and_lt hb hn, fun h => log_eq_of hb h.1 h.2⟩

theorem log_zero_right (b : ℕ) : Nat.log b 0 = 0 := by
  by_cases hb : b ≤ 1
  · exact log_of_left_le_one hb 0
  · rw [log_eq_go (Nat.lt_of_not_le hb)]; rfl

theorem log_of_lt {b n : ℕ} (h : n < b) : Nat.log b n = 0 := by
  by_cases hb : b ≤ 1
  · exact log_of_left_le_one hb n
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; exact log_zero_right b
    · exact log_eq_of (Nat.lt_of_not_le hb) (by rw [Nat.pow_zero]; exact h0)
        (by rw [Nat.zero_add, Nat.pow_one]; exact h)

theorem log_one_right (b : ℕ) : Nat.log b 1 = 0 := by
  by_cases hb : b ≤ 1
  · exact log_of_left_le_one hb 1
  · exact log_of_lt (Nat.lt_of_not_le hb)

theorem log_of_one_lt_of_le {b n : ℕ} (hb : 1 < b) (hn : b ≤ n) :
    Nat.log b n = Nat.log b (n / b) + 1 := by
  have hb0 : 0 < b := by omega
  have hq : n / b ≠ 0 := by
    have : 1 ≤ n / b := (Nat.le_div_iff_mul_le hb0).2 (by rw [Nat.one_mul]; exact hn)
    omega
  obtain ⟨l1, l2⟩ := pow_log_le_and_lt hb hq
  apply log_eq_of hb
  · rw [Nat.pow_succ]; exact (Nat.le_div_iff_mul_le hb0).1 l1
  · rw [Nat.pow_succ]; exact (Nat.div_lt_iff_lt_mul hb0).1 l2

theorem log_pow {b : ℕ} (hb : 1 < b) (k : ℕ) : Nat.log b (b ^ k) = k :=
  log_eq_of hb (Nat.le_refl _) (pow_lt_pow_succ' hb k)

theorem pow_le_iff_le_log {b n k : ℕ} (hb : 1 < b) (hn : n ≠ 0) :
    b ^ k ≤ n ↔ k ≤ Nat.log b n := by
  obtain ⟨l1, l2⟩ := pow_log_le_and_lt hb hn
  exact ⟨fun h => Nat.le_of_lt_succ ((pow_lt_pow_iff_right' hb).1 (Nat.lt_of_le_of_lt h l2)),
    fun h => Nat.le_trans (pow_le_pow_right' (by omega) h) l1⟩

theorem log_lt_iff_lt_pow {b n k : ℕ} (hb : 1 < b) (hn : n ≠ 0) :
    Nat.log b n < k ↔ n < b ^ k :=
  ⟨fun h => Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h ((pow_le_iff_le_log hb hn).1 h'),
    fun h => Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h ((pow_le_iff_le_log hb hn).2 h')⟩

theorem log_mono_right {b m n : ℕ} (h : m ≤ n) : Nat.log b m ≤ Nat.log b n := by
  by_cases hb : b ≤ 1
  · rw [log_of_left_le_one hb]; exact Nat.zero_le _
  · have hb' : 1 < b := Nat.lt_of_not_le hb
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, log_zero_right]; exact Nat.zero_le _
    · exact (pow_le_iff_le_log hb' (by omega)).1
        (Nat.le_trans (pow_log_le_self hb' (by omega)) h)

/-! ## Values on small inputs -/

theorem sqrt_values : Nat.sqrt 2 = 1 ∧ Nat.sqrt 4 = 2 ∧ Nat.sqrt 27 = 5 ∧ Nat.sqrt 100 = 10 :=
  ⟨eq_sqrt_of (by decide) (by decide), eq_sqrt_of (by decide) (by decide),
    eq_sqrt_of (by decide) (by decide), eq_sqrt_of (by decide) (by decide)⟩

theorem log_values : Nat.log 2 1 = 0 ∧ Nat.log 2 8 = 3 ∧ Nat.log 2 1000 = 9 ∧
    Nat.log 10 1000 = 3 ∧ Nat.log 3 80 = 3 :=
  ⟨log_one_right 2, log_eq_of (by decide) (by decide) (by decide),
    log_eq_of (by decide) (by decide) (by decide), log_eq_of (by decide) (by decide) (by decide),
    log_eq_of (by decide) (by decide) (by decide)⟩

end TDLean.Core.NatLogSqrt
