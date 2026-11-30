import TDLean.Millennium.BSD800DescentCF1

/-!
# `y² = x³ − 25x`: the 2-descent classes, choice-free

For a reduced triple `(a, b, d)` (`b² = a(a² − 25d⁴)`, `gcd(a, d) = 1`):

* **`uclass800`**: `a ∈ {±1, ±5} · ℤ²` (the class of `x` modulo squares);
* **`vclass800`**: if `m⁴ − 25d⁴ = k² ≠ 0` (coprime `m, d`), then `m² − 5d²` is a square or five
  times a square (never `2` or `10` times one, by the 2-adic argument);
* **`five800`**: if `5 ∣ a = 5p₁`, then `5 ∣ p₁` or `5 ∣ p₁ ∓ d²` (the 5-adic valuation of `b²`
  is even);
* `odd_sq800`, `sq16_800`: odd squares are `1 mod 8`, no square is `8 mod 16`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-! ## Parity -/

theorem odd_sq800 {m : ℤ} (h : m % 2 = 1) : m ^ 2 % 8 = 1 := by
  have e := Int.mul_emod m m 8
  rw [← pow_two] at e
  have : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  generalize m ^ 2 = M at e ⊢
  rcases this with h1 | h1 | h1 | h1 <;> rw [h1] at e <;> omega

theorem even_sq800 {m : ℤ} (h : m % 2 = 0) : m ^ 2 % 4 = 0 := by
  have e := Int.mul_emod m m 4
  rw [← pow_two] at e
  have : m % 4 = 0 ∨ m % 4 = 2 := by omega
  generalize m ^ 2 = M at e ⊢
  rcases this with h1 | h1 <;> rw [h1] at e <;> omega

theorem sq16_800 (w : ℤ) : w ^ 2 % 16 ≠ 8 := by
  have e := Int.mul_emod w w 16
  rw [← pow_two] at e
  have : w % 16 = 0 ∨ w % 16 = 1 ∨ w % 16 = 2 ∨ w % 16 = 3 ∨ w % 16 = 4 ∨ w % 16 = 5 ∨
    w % 16 = 6 ∨ w % 16 = 7 ∨ w % 16 = 8 ∨ w % 16 = 9 ∨ w % 16 = 10 ∨ w % 16 = 11 ∨
    w % 16 = 12 ∨ w % 16 = 13 ∨ w % 16 = 14 ∨ w % 16 = 15 := by omega
  generalize w ^ 2 = W at e ⊢
  rcases this with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rw [h1] at e <;> omega

theorem par800 (m : ℤ) : m % 2 = 0 ∨ m % 2 = 1 := by omega

/-- Not both even. -/
theorem not_both_even800 {m d : ℤ} (h : Cop800 m d) (hm : m % 2 = 0) (hd : d % 2 = 0) : False := by
  obtain ⟨u, v, h⟩ := h
  obtain ⟨m', rfl⟩ := Int.dvd_of_emod_eq_zero hm
  obtain ⟨d', rfl⟩ := Int.dvd_of_emod_eq_zero hd
  have : 2 * (u * m' + v * d') = 1 := by linear_combination h
  omega

theorem sq_or_neg_sq800 {u v w : ℤ} (h : Cop800 u v) (huv : u * v = w ^ 2) :
    ∃ r : ℤ, u = r ^ 2 ∨ u = -r ^ 2 := by
  rcases Int.le_total 0 u with hu | hu
  · obtain ⟨r, -, hr⟩ := sq_of_cop800 h huv hu
    exact ⟨r, Or.inl hr⟩
  · obtain ⟨r, -, hr⟩ := sq_of_cop800 (cop_neg800 (cop_symm800 (cop_neg800 (cop_symm800 h))))
      (by rw [← huv]; ring) (Int.neg_nonneg_of_nonpos hu)
    exact ⟨r, Or.inr (by linear_combination -hr)⟩

theorem cop_d_of_dvd800 {a d a1 : ℤ} (h : Cop800 a d) (e : a = 5 * a1) : Cop800 a1 d :=
  cop_of_dvd800 h ⟨5, by rw [e]; ring⟩

theorem not5_d800 {a d : ℤ} (h : Cop800 a d) (h5 : (5 : ℤ) ∣ a) : ¬ (5 : ℤ) ∣ d := by
  intro hd
  obtain ⟨u, v, h⟩ := h
  obtain ⟨a1, rfl⟩ := h5
  obtain ⟨d1, rfl⟩ := hd
  have : 5 * (u * a1 + v * d1) = 1 := by linear_combination h
  omega

/-! ## The class of `x` -/

/-- **`a ∈ {±1, ±5} · ℤ²`.** -/
theorem uclass800 {t : Tr800} (h : Red800 t) :
    ∃ n : ℤ, t.a = n ^ 2 ∨ t.a = -n ^ 2 ∨ t.a = 5 * n ^ 2 ∨ t.a = -(5 * n ^ 2) := by
  obtain ⟨⟨hb, -⟩, -, hc⟩ := h
  generalize t.a = a at hb hc ⊢
  generalize t.b = b at hb
  generalize t.d = d at hb hc
  by_cases h5 : (5 : ℤ) ∣ a
  · obtain ⟨a1, rfl⟩ := h5
    have hc1 : Cop800 a1 d := cop_d_of_dvd800 hc rfl
    obtain ⟨b1, rfl⟩ : (5 : ℤ) ∣ b := five_dvd_sq800 ⟨25 * a1 * (a1 ^ 2 - d ^ 4), by rw [hb]; ring⟩
    obtain ⟨b2, rfl⟩ : (5 : ℤ) ∣ b1 := five_dvd_sq800 ⟨a1 * (a1 ^ 2 - d ^ 4), by
      apply Int.eq_of_mul_eq_mul_left (by decide : (25 : ℤ) ≠ 0); linear_combination hb⟩
    have e : a1 * (a1 ^ 2 - d ^ 4) = 5 * b2 ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (125 : ℤ) ≠ 0); linear_combination -hb
    by_cases h5' : (5 : ℤ) ∣ a1
    · obtain ⟨a2, rfl⟩ := h5'
      have hc2 : Cop800 a2 d := cop_d_of_dvd800 hc1 rfl
      have hcop : Cop800 a2 (25 * a2 ^ 2 - d ^ 4) :=
        cop_of_eq800 (cop_add_mul800 (cop_neg800 (cop_pow800 hc2 4)) (25 * a2)) (by ring)
      obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop (w := b2) (by
        apply Int.eq_of_mul_eq_mul_left (by decide : (5 : ℤ) ≠ 0); linear_combination e)
      · exact ⟨5 * r, Or.inl (by rw [hr]; ring)⟩
      · exact ⟨5 * r, Or.inr (Or.inl (by rw [hr]; ring))⟩
    · obtain ⟨c, hc'⟩ : (5 : ℤ) ∣ a1 ^ 2 - d ^ 4 := by
        rcases five_dvd_mul800 ⟨b2 ^ 2, e⟩ with h | h
        · exact absurd h h5'
        · exact h
      have hcop : Cop800 a1 c := by
        have : Cop800 a1 (a1 ^ 2 - d ^ 4) :=
          cop_of_eq800 (cop_add_mul800 (cop_neg800 (cop_pow800 hc1 4)) a1) (by ring)
        rw [hc'] at this; exact cop_right_mul800 this
      obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop (w := b2) (by
        apply Int.eq_of_mul_eq_mul_left (by decide : (5 : ℤ) ≠ 0)
        linear_combination e - a1 * hc')
      · exact ⟨r, Or.inr (Or.inr (Or.inl (by rw [hr])))⟩
      · exact ⟨r, Or.inr (Or.inr (Or.inr (by rw [hr]; ring)))⟩
  · have hcop : Cop800 a (a ^ 2 - 25 * d ^ 4) := by
      have h25 : Cop800 a 25 := cop_of_eq800 (cop_pow800 (cop_symm800 (cop5800 h5)) 2) (by ring)
      exact cop_of_eq800 (cop_add_mul800 (cop_neg800 (cop_mul800 h25 (cop_pow800 hc 4))) a)
        (by ring)
    obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop (w := b) (by rw [hb]; ring)
    · exact ⟨r, Or.inl hr⟩
    · exact ⟨r, Or.inr (Or.inl hr)⟩

/-! ## The class of `x − 5` for square `x` -/

/-- `XY = w²` with `Y = X + 2e d²`, `X` prime to `2e d`, `Y > 0` ⇒ `X` square, or `X ≡ 4 (8)`. -/
theorem vcore800 {X Y w e d : ℤ} (hXY : X * Y = w ^ 2) (hY : Y = X + 2 * e * d ^ 2)
    (hcd : Cop800 X d) (hce : Cop800 X e) (hodd : X % 2 = 1) (hX : 0 ≤ X) :
    ∃ n : ℤ, X = n ^ 2 := by
  have hc : Cop800 X Y := by
    rw [hY]
    exact cop_of_eq800 (cop_add_mul800 (cop_mul800 (cop_mul800 (cop_symm800 (cop2800 hodd)) hce)
      (cop_pow800 hcd 2)) 1) (by ring)
  obtain ⟨n, -, hn⟩ := sq_of_cop800 hc hXY hX
  exact ⟨n, hn⟩

/-- `X ≡ 4`, `Y ≡ 6 (mod 8)` cannot have `XY` a square. -/
theorem v48_800 {X Y w : ℤ} (hXY : X * Y = w ^ 2) (hX : X % 8 = 4) (hY : Y % 8 = 6) : False := by
  have e1 := Int.emod_add_mul_ediv X 8
  have e2 := Int.emod_add_mul_ediv Y 8
  rw [hX] at e1; rw [hY] at e2
  generalize X / 8 = x at e1
  generalize Y / 8 = y at e2
  have : w ^ 2 = 8 * ((2 * x + 1) * (4 * y + 3)) := by rw [← hXY, ← e1, ← e2]; ring
  have h16 := sq16_800 w
  rw [this] at h16
  have hp : ((2 * x + 1) * (4 * y + 3)) % 2 = 1 := by
    have : (2 * x + 1) * (4 * y + 3) = 2 * (4 * x * y + 3 * x + 2 * y + 1) + 1 := by ring
    rw [this]; omega
  generalize (2 * x + 1) * (4 * y + 3) = P at hp h16
  omega

/-- **`m² − 5d²` is a square or five times a square.** -/
theorem vclass800 {m d k : ℤ} (hmd : Cop800 m d) (hd : d ≠ 0) (hk : m ^ 4 - 25 * d ^ 4 = k ^ 2)
    (hk0 : k ≠ 0) : ∃ n : ℤ, m ^ 2 - 5 * d ^ 2 = n ^ 2 ∨ m ^ 2 - 5 * d ^ 2 = 5 * n ^ 2 := by
  have hd2 := sq_pos800 hd
  have hk2 := sq_pos800 hk0
  -- `X Y = w²`, `Y > 0` ⇒ `X ≥ 0`
  have nonneg : ∀ X Y w : ℤ, X * Y = w ^ 2 → 0 < Y → 0 ≤ X := by
    intro X Y w h hY
    rcases Int.lt_or_le X 0 with hX | hX
    · exfalso
      have := Int.mul_neg_of_neg_of_pos hX hY
      rw [h] at this; exact absurd (sq_nonneg800 w) (Int.not_le.mpr this)
    · exact hX
  by_cases h5 : (5 : ℤ) ∣ m
  · obtain ⟨m1, rfl⟩ := h5
    have h5d := not5_d800 hmd ⟨m1, rfl⟩
    have hc1 : Cop800 m1 d := cop_d_of_dvd800 hmd rfl
    obtain ⟨k1, rfl⟩ : (5 : ℤ) ∣ k := five_dvd_sq800 ⟨125 * m1 ^ 4 - 5 * d ^ 4, by rw [← hk]; ring⟩
    have hXY : (5 * m1 ^ 2 - d ^ 2) * (5 * m1 ^ 2 + d ^ 2) = k1 ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (25 : ℤ) ≠ 0); linear_combination hk
    have hY : 0 < 5 * m1 ^ 2 + d ^ 2 := by
      have := sq_nonneg800 m1; omega
    have hX := nonneg _ _ _ hXY hY
    have hcd : Cop800 (5 * m1 ^ 2 - d ^ 2) d := by
      have h1 : Cop800 d (5 * m1 ^ 2) :=
        cop_mul800 (cop_symm800 (cop5800 h5d)) (cop_pow800 (cop_symm800 hc1) 2)
      exact cop_symm800 (cop_of_eq800 (cop_add_mul800 h1 (-d)) (by ring))
    rcases par800 (5 * m1 ^ 2 - d ^ 2) with hp | hp
    · exfalso
      rcases par800 m1 with hm | hm <;> rcases par800 d with hd' | hd'
      · exact not_both_even800 hc1 hm hd'
      · have := even_sq800 hm; have := odd_sq800 hd'; omega
      · have := odd_sq800 hm; have := even_sq800 hd'; omega
      · have := odd_sq800 hm; have := odd_sq800 hd'
        exact v48_800 hXY (by omega) (by omega)
    · have hce : Cop800 (5 * m1 ^ 2 - d ^ 2) 1 := ⟨0, 1, by ring⟩
      obtain ⟨n, hn⟩ := vcore800 hXY (e := 1) (by ring) hcd hce hp hX
      exact ⟨n, Or.inr (by rw [← hn]; ring)⟩
  · have hXY : (m ^ 2 - 5 * d ^ 2) * (m ^ 2 + 5 * d ^ 2) = k ^ 2 := by linear_combination hk
    have hY : 0 < m ^ 2 + 5 * d ^ 2 := by
      have := sq_nonneg800 m; omega
    have hX := nonneg _ _ _ hXY hY
    have hcd : Cop800 (m ^ 2 - 5 * d ^ 2) d :=
      cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_pow800 (cop_symm800 hmd) 2) (-5 * d)) (by ring))
    have hce : Cop800 (m ^ 2 - 5 * d ^ 2) 5 := by
      apply cop_symm800; apply cop5800
      intro h
      apply h5
      apply five_dvd_sq800
      obtain ⟨c, hc⟩ := h
      exact ⟨c + d ^ 2, by linear_combination hc⟩
    rcases par800 (m ^ 2 - 5 * d ^ 2) with hp | hp
    · exfalso
      rcases par800 m with hm | hm <;> rcases par800 d with hd' | hd'
      · exact not_both_even800 hmd hm hd'
      · have := even_sq800 hm; have := odd_sq800 hd'; omega
      · have := odd_sq800 hm; have := even_sq800 hd'; omega
      · have := odd_sq800 hm; have := odd_sq800 hd'
        exact v48_800 hXY (by omega) (by omega)
    · obtain ⟨n, hn⟩ := vcore800 hXY (e := 5) (by ring) hcd hce hp hX
      exact ⟨n, Or.inl hn⟩

/-! ## The 5-adic cases -/

/-- **If `5 ∣ a = 5p₁` then `5 ∣ p₁` or `5 ∣ p₁ ∓ d²`.** -/
theorem five800 {t : Tr800} (h : Red800 t) {p1 : ℤ} (hp : t.a = 5 * p1) :
    (5 : ℤ) ∣ p1 ∨ (5 : ℤ) ∣ p1 - t.d ^ 2 ∨ (5 : ℤ) ∣ p1 + t.d ^ 2 := by
  obtain ⟨⟨hb, -⟩, -, -⟩ := h
  rw [hp] at hb
  generalize t.b = b at hb
  generalize t.d = d at hb ⊢
  by_cases h1 : (5 : ℤ) ∣ p1
  · exact Or.inl h1
  by_cases h2 : (5 : ℤ) ∣ p1 - d ^ 2
  · exact Or.inr (Or.inl h2)
  by_cases h3 : (5 : ℤ) ∣ p1 + d ^ 2
  · exact Or.inr (Or.inr h3)
  exfalso
  have hK : ¬ (5 : ℤ) ∣ p1 * ((p1 - d ^ 2) * (p1 + d ^ 2)) := by
    intro h
    rcases five_dvd_mul800 h with h | h
    · exact h1 h
    · rcases five_dvd_mul800 h with h | h
      · exact h2 h
      · exact h3 h
  generalize hKdef : p1 * ((p1 - d ^ 2) * (p1 + d ^ 2)) = K at hK
  have hb' : b ^ 2 = 125 * K := by rw [hb, ← hKdef]; ring
  obtain ⟨b1, rfl⟩ : (5 : ℤ) ∣ b := five_dvd_sq800 ⟨25 * K, by rw [hb']; ring⟩
  obtain ⟨b2, rfl⟩ : (5 : ℤ) ∣ b1 := five_dvd_sq800 ⟨K, by
    apply Int.eq_of_mul_eq_mul_left (by decide : (25 : ℤ) ≠ 0); linear_combination hb'⟩
  exact hK ⟨b2 ^ 2, by apply Int.eq_of_mul_eq_mul_left (by decide : (125 : ℤ) ≠ 0)
                       linear_combination -hb'⟩

end TDLean.Millennium.BSD.CF800
