import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import TDLean.Millennium.BSDCount

/-!
# BSD-2: `y² = x³ − x` has rank `0`, choice-free

The CM curve `E : y² = x³ − x` (Cremona 32a2) is the target of BSD-3 (BSD for one curve). Its
rational points, projectively `Y²Z = X³ − XZ²` with `Z ≠ 0`, are only the 2-torsion points
(`curve_points`), by Fermat's descent. Tier `[propext, Quot.sound]`, on integers only.

* `sq_of_coprime`: a coprime factor of a square is a square (`gcd(u, w)² = gcd(u², uv) = u`);
* `pyth_param`: primitive Pythagorean triples are `(m² − n², 2mn, m² + n²)` (mathlib's
  classification uses `Classical.choice`);
* **`fermat_quartic`**: `x⁴ = y⁴ + z²` has no solutions with `y, z > 0` (strong induction on
  `x`, through the parametrisation twice in the even case);
* `sqrt2_irr`; **`no_square_triangle`** (Fermat's right-triangle theorem: `a² + b² = c²`,
  `ab = 2d²` forces `d = 0`);
* **`curve_Y_zero`**, `curve_points`: a point `(X : Y : Z)` with `Y ≠ 0` gives the right triangle
  `(X² − Z², 2XZ, X² + Z²)` of area `(ZY)²`.

`BSDRankBridge.lean` turns this into `Module.rank ℤ E(ℚ) = 0` for mathlib's points (classical).
-/

namespace TDLean.Millennium.BSD.CF

/-! ## 1. Squares and Pythagorean triples, choice-free -/

theorem split2 (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩

/-- **A coprime factor of a square is a square**: `uv = w²`, `gcd(u, v) = 1` ⇒ `u = gcd(u, w)²`. -/
theorem sq_of_coprime {u v w : ℕ} (h : Nat.Coprime u v) (huv : u * v = w ^ 2) :
    u = (Nat.gcd u w) ^ 2 := by
  rw [← Nat.pow_gcd_pow, ← huv, sq, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one h, Nat.mul_one]

theorem sq_of_coprime' {u v w : ℕ} (h : Nat.Coprime u v) (huv : u * v = w ^ 2) :
    v = (Nat.gcd v w) ^ 2 :=
  sq_of_coprime (Nat.Coprime.symm h) (by rw [Nat.mul_comm]; exact huv)

theorem dvd_of_sq_dvd_sq {g w : ℕ} (h : g ^ 2 ∣ w ^ 2) : g ∣ w :=
  (Nat.pow_dvd_pow_iff (by decide)).mp h

theorem sq_inj {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := Nat.pow_left_injective (by decide) h

theorem sq_lt_sq' {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  rcases Nat.lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (Nat.pow_le_pow_left h' 2) (Nat.not_le_of_lt h)

/-- In `a² + b² = c²` the legs are not both odd. -/
theorem legs_not_both_odd {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) (ha : a % 2 = 1)
    (hb : b % 2 = 1) :
    False := by
  obtain ⟨a1, rfl⟩ : ∃ a1, a = 2 * a1 + 1 := ⟨a / 2, by omega⟩
  obtain ⟨b1, rfl⟩ : ∃ b1, b = 2 * b1 + 1 := ⟨b / 2, by omega⟩
  obtain ⟨c1, hc | hc⟩ := split2 c <;> subst hc <;> ring_nf at h <;> omega

/-- **Pythagorean triples**: a primitive `a² + (2w)² = c²` is `(m² − n², 2mn, m² + n²)`. -/
theorem pyth_param {a c w : ℕ} (h : a ^ 2 + (2 * w) ^ 2 = c ^ 2) (hab : Nat.Coprime a (2 * w))
    (hw : 0 < w) : ∃ m n : ℕ, Nat.Coprime m n ∧ a + n ^ 2 = m ^ 2 ∧ w = m * n ∧
      c = m ^ 2 + n ^ 2 := by
  -- `a` is odd
  obtain ⟨a1, rfl⟩ : ∃ a1, a = 2 * a1 + 1 := by
    obtain ⟨a1, h1 | h1⟩ := split2 a
    · exfalso; subst h1
      have : 2 ∣ Nat.gcd (2 * a1) (2 * w) := Nat.dvd_gcd ⟨a1, rfl⟩ ⟨w, rfl⟩
      rw [Nat.Coprime.gcd_eq_one hab] at this; omega
    · exact ⟨a1, h1⟩
  -- `c` is odd and `c > a`
  obtain ⟨c1, rfl⟩ : ∃ c1, c = 2 * c1 + 1 := by
    obtain ⟨c1, h1 | h1⟩ := split2 c
    · exfalso; subst h1
      have e1 : (2 * a1 + 1) ^ 2 = 4 * (a1 * a1 + a1) + 1 := by ring
      have e2 : (2 * w) ^ 2 = 4 * (w * w) := by ring
      have e3 : (2 * c1) ^ 2 = 4 * (c1 * c1) := by ring
      omega
    · exact ⟨c1, h1⟩
  obtain ⟨u, rfl⟩ : ∃ u, c1 = a1 + u := ⟨c1 - a1, by
    have : (2 * a1 + 1) ^ 2 < (2 * c1 + 1) ^ 2 := by
      have : 0 < (2 * w) ^ 2 := Nat.pow_pos (by omega)
      omega
    have := sq_lt_sq' this; omega⟩
  set v := 2 * a1 + u + 1 with hv
  have hwuv : u * v = w ^ 2 := by
    have e : (2 * w) ^ 2 = 4 * (u * v) := by
      have : (2 * a1 + 1) ^ 2 + (2 * w) ^ 2 = (2 * a1 + 1) ^ 2 + 4 * (u * v) := by
        rw [h, hv]; ring
      omega
    have : 4 * (u * v) = 4 * w ^ 2 := by rw [← e]; ring
    omega
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0
      have : 0 < w ^ 2 := Nat.pow_pos hw
      rw [Nat.zero_mul] at hwuv; omega
    · exact h0
  -- `u, v` coprime
  have hcop : Nat.Coprime u v := by
    change Nat.gcd u v = 1
    set g := Nat.gcd u v
    have hgu : g ∣ u := Nat.gcd_dvd_left u v
    have hgv : g ∣ v := Nat.gcd_dvd_right u v
    have hga : g ∣ 2 * a1 + 1 := by
      have := Nat.dvd_sub hgv hgu
      rwa [show v - u = 2 * a1 + 1 by omega] at this
    have hgw : g ∣ w := dvd_of_sq_dvd_sq (by rw [sq, ← hwuv]; exact Nat.mul_dvd_mul hgu hgv)
    have := Nat.dvd_gcd hga (Dvd.dvd.mul_left hgw 2)
    rw [Nat.Coprime.gcd_eq_one hab] at this
    exact Nat.eq_one_of_dvd_one this
  have hn := sq_of_coprime hcop hwuv
  have hm := sq_of_coprime' hcop hwuv
  set n := Nat.gcd u w
  set m := Nat.gcd v w
  have hw' : w = m * n := sq_inj (by rw [mul_pow, ← hm, ← hn, Nat.mul_comm, hwuv])
  refine ⟨m, n, ?_, ?_, hw', ?_⟩
  · have hc : Nat.Coprime (m ^ 2) (n ^ 2) := by
      rw [← hm, ← hn]; exact Nat.Coprime.symm hcop
    exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ (sq m).symm)
      (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ (sq n).symm) hc)
  · rw [← hm, ← hn]; omega
  · rw [← hm, ← hn]; omega

/-! ## 2. Fermat: `x⁴ = y⁴ + z²` has no solutions with `y, z > 0` -/

/-- In a solution with `gcd(x, y) = 1`, the leg `y²` is coprime to `z`. -/
theorem cop_leg {x y z : ℕ} (hxy : Nat.Coprime x y) (h : x ^ 4 = y ^ 4 + z ^ 2) :
    Nat.Coprime (y ^ 2) z := by
  change Nat.gcd (y ^ 2) z = 1
  set d := Nat.gcd (y ^ 2) z
  have h1 : d ∣ y ^ 2 := Nat.gcd_dvd_left _ _
  have h2 : d ∣ z := Nat.gcd_dvd_right _ _
  have h4 : d ∣ x ^ 4 := by
    rw [h, show y ^ 4 = y ^ 2 * y ^ 2 by ring, sq z]
    exact Nat.dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right h2 _)
  have := Nat.dvd_gcd h4 h1
  rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow 4 2 hxy)] at this
  exact Nat.eq_one_of_dvd_one this

theorem le_sq_self (a : ℕ) : a ≤ a ^ 2 := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; exact Nat.zero_le _
  · rw [sq]; exact Nat.le_mul_of_pos_right a h

/-- **Fermat's descent**: no `x⁴ = y⁴ + z²` with `y, z > 0`. -/
theorem fermat_quartic : ∀ x y z : ℕ, 0 < y → 0 < z → x ^ 4 = y ^ 4 + z ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y z hy hz h
  have hy4 : 0 < y ^ 4 := Nat.pow_pos hy
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; rw [show (0 : ℕ) ^ 4 = 0 by rfl] at h; omega
    · exact h0
  by_cases hg : Nat.gcd x y = 1
  case neg =>
    -- divide out `g = gcd(x, y)`
    set g := Nat.gcd x y
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right x hy
    have hg2 : 2 ≤ g := by omega
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x y
    obtain ⟨y', hy'⟩ := Nat.gcd_dvd_right x y
    have hx'0 : 0 < x' := by
      rcases Nat.eq_zero_or_pos x' with h0 | h0
      · rw [h0, Nat.mul_zero] at hx'; omega
      · exact h0
    have hy'0 : 0 < y' := by
      rcases Nat.eq_zero_or_pos y' with h0 | h0
      · rw [h0, Nat.mul_zero] at hy'; omega
      · exact h0
    have hlt : x' < x := by
      have := Nat.mul_le_mul_left x' hg2
      rw [hx', Nat.mul_comm g x']; omega
    have hdz : g ^ 2 ∣ z := by
      have a1 : g ^ 4 ∣ x ^ 4 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 4
      have a2 : g ^ 4 ∣ y ^ 4 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 4
      rw [h] at a1
      have a3 := (Nat.dvd_add_right a2).mp a1
      exact dvd_of_sq_dvd_sq (by rw [← pow_mul]; exact a3)
    obtain ⟨z', hz'⟩ := hdz
    have hz'0 : 0 < z' := by
      rcases Nat.eq_zero_or_pos z' with h0 | h0
      · rw [h0, Nat.mul_zero] at hz'; omega
      · exact h0
    have hg4 : 0 < g ^ 4 := Nat.pow_pos hg0
    refine ih x' hlt y' z' hy'0 hz'0 (Nat.eq_of_mul_eq_mul_left hg4 ?_)
    calc g ^ 4 * x' ^ 4 = (g * x') ^ 4 := by ring
      _ = x ^ 4 := by rw [← hx']
      _ = y ^ 4 + z ^ 2 := h
      _ = (g * y') ^ 4 + (g ^ 2 * z') ^ 2 := by rw [← hy', ← hz']
      _ = g ^ 4 * (y' ^ 4 + z' ^ 2) := by ring
  case pos =>
  have hcop := cop_leg hg h
  have htrip : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul]; exact h.symm
  obtain ⟨y1, hy1 | hy1⟩ := split2 y
  · -- `y` even, so `x` and `z` are odd
    subst hy1
    have hy10 : 0 < y1 := by omega
    obtain ⟨x1, rfl⟩ : ∃ x1, x = 2 * x1 + 1 := by
      obtain ⟨x1, h1 | h1⟩ := split2 x
      · exfalso; subst h1
        have : 2 ∣ Nat.gcd (2 * x1) (2 * y1) := Nat.dvd_gcd ⟨x1, rfl⟩ ⟨y1, rfl⟩
        rw [hg] at this; omega
      · exact ⟨x1, h1⟩
    have hzodd : z % 2 = 1 := by
      obtain ⟨z1, h1 | h1⟩ := split2 z
      · exfalso; subst h1
        have e1 : (2 * x1 + 1) ^ 4 = 2 * (8 * x1 ^ 4 + 16 * x1 ^ 3 + 12 * x1 ^ 2 + 4 * x1) + 1 := by
          ring
        have e2 : (2 * y1) ^ 4 = 2 * (8 * y1 ^ 4) := by ring
        have e3 : (2 * z1) ^ 2 = 2 * (2 * z1 ^ 2) := by ring
        omega
      · omega
    -- the triple `z² + (2·(2y₁²))² = (x²)²`
    have ht2 : z ^ 2 + (2 * (2 * y1 ^ 2)) ^ 2 = ((2 * x1 + 1) ^ 2) ^ 2 := by
      rw [← htrip]; ring
    have hc2 : Nat.Coprime z (2 * (2 * y1 ^ 2)) := by
      have := Nat.Coprime.symm hcop
      rwa [show (2 * y1) ^ 2 = 2 * (2 * y1 ^ 2) by ring] at this
    have hy2 : 0 < 2 * y1 ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hy10)
    obtain ⟨m, n, hmn, hzn, hw, hx2⟩ := pyth_param ht2 hc2 hy2
    have hmn0 : 0 < m * n := by rw [← hw]; exact hy2
    have hm0 : 0 < m := Nat.pos_of_mul_pos_right hmn0
    have hn0 : 0 < n := Nat.pos_of_mul_pos_left hmn0
    -- one of `m, n` is even
    obtain ⟨m1, hm1 | hm1⟩ := split2 m
    · -- `m = 2m₁`: `m₁ n = y₁²`
      subst hm1
      have hmy : m1 * n = y1 ^ 2 := by
        have : 2 * (m1 * n) = 2 * y1 ^ 2 := by rw [hw]; ring
        omega
      have hcop1 : Nat.Coprime m1 n := Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hmn
      have hP := sq_of_coprime hcop1 hmy
      have hQ := sq_of_coprime' hcop1 hmy
      have hm10 : 0 < m1 := by omega
      -- the triple `n² + (2m₁)² = x²`
      have ht3 : n ^ 2 + (2 * m1) ^ 2 = (2 * x1 + 1) ^ 2 := by rw [hx2]; ring
      obtain ⟨α, β, hαβ, hnβ, hm1αβ, hxαβ⟩ := pyth_param ht3 (Nat.Coprime.symm hmn) hm10
      have hαβ' : α * β = (Nat.gcd m1 y1) ^ 2 := by rw [← hm1αβ, ← hP]
      have hA := sq_of_coprime hαβ hαβ'
      have hB := sq_of_coprime' hαβ hαβ'
      have hβ0 : 0 < β := Nat.pos_of_mul_pos_left (by rw [← hm1αβ]; exact hm10)
      have hα0 : 0 < α := Nat.pos_of_mul_pos_right (by rw [← hm1αβ]; exact hm10)
      set A := Nat.gcd α (Nat.gcd m1 y1)
      set B := Nat.gcd β (Nat.gcd m1 y1)
      set Q := Nat.gcd n y1
      have hB0 : 0 < B := by
        rcases Nat.eq_zero_or_pos B with h0 | h0
        · rw [h0] at hB; simp at hB; omega
        · exact h0
      have hQ0 : 0 < Q := by
        rcases Nat.eq_zero_or_pos Q with h0 | h0
        · rw [h0] at hQ; simp at hQ; omega
        · exact h0
      refine ih A ?_ B Q hB0 hQ0 ?_
      · have h1 : A ≤ α := by rw [hA]; exact le_sq_self A
        have h2 : α ≤ α ^ 2 := le_sq_self α
        have h3 : 0 < β ^ 2 := Nat.pow_pos hβ0
        omega
      · have e : n + β ^ 2 = α ^ 2 := hnβ
        rw [hQ, hA, hB] at e
        calc A ^ 4 = (A ^ 2) ^ 2 := by ring
          _ = Q ^ 2 + (B ^ 2) ^ 2 := e.symm
          _ = B ^ 4 + Q ^ 2 := by ring
    · obtain ⟨n1, hn1 | hn1⟩ := split2 n
      · -- `n = 2n₁`: `m n₁ = y₁²`
        subst hn1
        have hmy : m * n1 = y1 ^ 2 := by
          have : 2 * (m * n1) = 2 * y1 ^ 2 := by rw [hw]; ring
          omega
        have hcop1 : Nat.Coprime m n1 := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hmn
        have hP := sq_of_coprime hcop1 hmy
        have hQ := sq_of_coprime' hcop1 hmy
        have hn10 : 0 < n1 := by omega
        have ht3 : m ^ 2 + (2 * n1) ^ 2 = (2 * x1 + 1) ^ 2 := by rw [hx2]
        obtain ⟨α, β, hαβ, hmβ, hn1αβ, hxαβ⟩ := pyth_param ht3 hmn hn10
        have hαβ' : α * β = (Nat.gcd n1 y1) ^ 2 := by rw [← hn1αβ, ← hQ]
        have hA := sq_of_coprime hαβ hαβ'
        have hB := sq_of_coprime' hαβ hαβ'
        have hβ0 : 0 < β := Nat.pos_of_mul_pos_left (by rw [← hn1αβ]; exact hn10)
        have hα0 : 0 < α := Nat.pos_of_mul_pos_right (by rw [← hn1αβ]; exact hn10)
        set A := Nat.gcd α (Nat.gcd n1 y1)
        set B := Nat.gcd β (Nat.gcd n1 y1)
        set P := Nat.gcd m y1
        have hB0 : 0 < B := by
          rcases Nat.eq_zero_or_pos B with h0 | h0
          · rw [h0] at hB; simp at hB; omega
          · exact h0
        have hP0 : 0 < P := by
          rcases Nat.eq_zero_or_pos P with h0 | h0
          · rw [h0] at hP; simp at hP; omega
          · exact h0
        refine ih A ?_ B P hB0 hP0 ?_
        · have h1 : A ≤ α := by rw [hA]; exact le_sq_self A
          have h2 : α ≤ α ^ 2 := le_sq_self α
          have h3 : 0 < β ^ 2 := Nat.pow_pos hβ0
          omega
        · have e : m + β ^ 2 = α ^ 2 := hmβ
          rw [hP, hA, hB] at e
          calc A ^ 4 = (A ^ 2) ^ 2 := by ring
            _ = P ^ 2 + (B ^ 2) ^ 2 := e.symm
            _ = B ^ 4 + P ^ 2 := by ring
      · exfalso; subst hm1; subst hn1
        have : (2 * m1 + 1) * (2 * n1 + 1) = 2 * (2 * m1 * n1 + m1 + n1) + 1 := by ring
        omega
  · -- `y` odd, so `z` is even
    subst hy1
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := by
      obtain ⟨z1, h1 | h1⟩ := split2 z
      · exact ⟨z1, h1⟩
      · exfalso
        refine legs_not_both_odd htrip ?_ (by omega)
        have : (2 * y1 + 1) ^ 2 = 2 * (2 * y1 ^ 2 + 2 * y1) + 1 := by ring
        omega
    obtain ⟨m, n, hmn, hyn, hw, hx2⟩ := pyth_param htrip hcop (by omega)
    have hn0 : 0 < n := Nat.pos_of_mul_pos_left (by rw [← hw]; omega)
    refine ih m ?_ n (x * (2 * y1 + 1)) hn0 (Nat.mul_pos hx (by omega)) ?_
    · have : m ^ 2 < x ^ 2 := by
        have := Nat.pow_pos (n := 2) hn0
        rw [hx2]; omega
      exact sq_lt_sq' this
    · have e1 : m ^ 2 = (2 * y1 + 1) ^ 2 + n ^ 2 := hyn.symm
      have e2 : x ^ 2 = m ^ 2 + n ^ 2 := hx2
      calc m ^ 4 = (m ^ 2) ^ 2 := by ring
        _ = ((2 * y1 + 1) ^ 2 + n ^ 2) ^ 2 := by rw [e1]
        _ = n ^ 4 + ((2 * y1 + 1) ^ 2 + n ^ 2 + n ^ 2) * (2 * y1 + 1) ^ 2 := by ring
        _ = n ^ 4 + x ^ 2 * (2 * y1 + 1) ^ 2 := by rw [e2, e1]
        _ = n ^ 4 + (x * (2 * y1 + 1)) ^ 2 := by ring

/-! ## 3. Fermat's right-triangle theorem, and the curve `y² = x³ − x` -/

/-- `√2` is irrational: `c² = 2a²` forces `a = 0`. -/
theorem sqrt2_irr : ∀ a c : ℕ, c ^ 2 = 2 * a ^ 2 → a = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro c h
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · exact h0
  exfalso
  obtain ⟨c1, hc | hc⟩ := split2 c
  · subst hc
    obtain ⟨a1, ha | ha⟩ := split2 a
    · subst ha
      have e : c1 ^ 2 = 2 * a1 ^ 2 := by
        have : 4 * c1 ^ 2 = 2 * (4 * a1 ^ 2) := by
          rw [show 4 * c1 ^ 2 = (2 * c1) ^ 2 by ring, h]; ring
        omega
      have := ih a1 (by omega) c1 e
      omega
    · subst ha
      have e1 : (2 * c1) ^ 2 = 4 * c1 ^ 2 := by ring
      have e2 : (2 * a1 + 1) ^ 2 = 2 * (2 * a1 ^ 2 + 2 * a1) + 1 := by ring
      omega
  · subst hc
    have e1 : (2 * c1 + 1) ^ 2 = 2 * (2 * c1 ^ 2 + 2 * c1) + 1 := by ring
    omega

/-- **Fermat's right-triangle theorem**: no right triangle with integer sides has square area. -/
theorem no_square_triangle {a b c d : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : a * b = 2 * d ^ 2)
    (hd : 0 < d) : False := by
  set e : ℕ := ((a : ℤ) ^ 2 - (b : ℤ) ^ 2).natAbs
  have he : (e : ℤ) ^ 2 = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
  have key : c ^ 4 = (2 * d) ^ 4 + e ^ 2 := by
    have hz : ((c ^ 4 : ℕ) : ℤ) = (((2 * d) ^ 4 + e ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [he]
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      have hab' := congrArg (fun n : ℕ => (n : ℤ)) hab
      simp only at h' hab'
      push_cast at h' hab'
      linear_combination (-(c : ℤ) ^ 2 - (a : ℤ) ^ 2 - (b : ℤ) ^ 2) * h' +
        4 * ((a : ℤ) * b + 2 * (d : ℤ) ^ 2) * hab'
    exact Int.ofNat.inj hz
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · -- `a = b`, so `a² = 2d²`
    have hab2 : a ^ 2 = b ^ 2 := by
      have : ((a : ℤ) ^ 2 - (b : ℤ) ^ 2).natAbs = 0 := h0
      have := Int.natAbs_eq_zero.mp this
      have : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linear_combination this
      exact Int.ofNat.inj (by push_cast; exact this : ((a ^ 2 : ℕ) : ℤ) = ((b ^ 2 : ℕ) : ℤ))
    have hab' : a = b := sq_inj hab2
    subst hab'
    have := sqrt2_irr d a (by rw [sq a]; exact hab)
    omega
  · exact fermat_quartic c (2 * d) e (by omega) h0 key

/-- **The rational points of `y² = x³ − x`** (projectively, `Y²Z = X³ − XZ²` with `Z ≠ 0`) all
have `Y = 0`: the curve has rank `0` and `E(ℚ) = {O, (0, 0), (1, 0), (−1, 0)}`. -/
theorem curve_Y_zero {X Y Z : ℤ} (hZ : Z ≠ 0) (h : Y ^ 2 * Z = X ^ 3 - X * Z ^ 2) : Y = 0 := by
  by_cases hY : Y = 0
  · exact hY
  exfalso
  set A := X ^ 2 - Z ^ 2
  set B := 2 * X * Z
  set C := X ^ 2 + Z ^ 2
  set D := Z * Y
  have hABC : A ^ 2 + B ^ 2 = C ^ 2 := by simp only [A, B, C]; ring
  have hAB : A * B = 2 * D ^ 2 := by simp only [A, B, D]; linear_combination (-2 * Z) * h
  have hD : D ≠ 0 := Int.mul_ne_zero hZ hY
  refine no_square_triangle (a := A.natAbs) (b := B.natAbs) (c := C.natAbs) (d := D.natAbs)
    ?_ ?_ (Int.natAbs_pos.mpr hD)
  · apply Int.ofNat.inj
    change ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) = ((C.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq,
      Int.natAbs_sq, Int.natAbs_sq]; exact hABC
  · apply Int.ofNat.inj
    change ((A.natAbs * B.natAbs : ℕ) : ℤ) = ((2 * D.natAbs ^ 2 : ℕ) : ℤ)
    have : (0 : ℤ) ≤ 2 * D ^ 2 := Int.mul_nonneg (by decide) (by rw [sq]; exact sq_nonneg' D)
    rw [← Int.natAbs_mul, hAB, Int.natAbs_of_nonneg this, Int.natCast_mul, Int.natCast_pow,
      Int.natAbs_sq]; rfl

theorem curve_points {X Y Z : ℤ} (hZ : Z ≠ 0) (h : Y ^ 2 * Z = X ^ 3 - X * Z ^ 2) :
    Y = 0 ∧ (X = 0 ∨ X = Z ∨ X = -Z) := by
  have hY := curve_Y_zero hZ h
  refine ⟨hY, ?_⟩
  subst hY
  have : X * ((X - Z) * (X + Z)) = 0 := by linear_combination -h
  rcases Int.mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h2))

end TDLean.Millennium.BSD.CF
