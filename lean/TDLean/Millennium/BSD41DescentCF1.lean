import TDLean.Millennium.BSD800DescentCF2

/-!
# `y² = x³ − 1681x`: rational points as integer triples, 2-descent classes, choice-free

The congruent-number curve for `41`, `E : y² = x³ − 1681x`. A rational point `(x, y)` is an
integer triple `(a, b, d)` (`CF800.Tr800`, `x = a/d²`, `y = b/d³`) with `b² = a³ − 1681ad⁴`
(`OnC41`); it is *reduced* (`Red41`) when `d > 0` and `gcd(a, d) = 1`. The curve-independent
notions (`Eqv800`, `XE800`, `scale800`, Bézout coprimality `Cop800`) are reused from `CF800`.
The naive height is the *weighted* `max(|a|, 41d²)` (`ht41`).

* `cop41`, `dvd_mul41`: `41` is prime;
* **`norm41`**: every weighted triple is equivalent to a reduced one;
* **`sqcls41`**: if `XY = w²`, `X ≠ 0` and every common divisor of `X, Y` divides `D`, then
  `X = ±g r²` with `g ∣ D`;
* **`uclass41`**: `a ∈ {±1, ±41} · ℤ²` (the class of `x`);
* **`vclass41`**: for `m⁴ − 1681d⁴ = k² ≠ 0` (coprime `m, d`), `m² − 41d² ∈ {1, 2, 41, 82} · ℤ²`;
* **`f41`**: if `a = 41p₁` then `41 ∣ p₁` or `41 ∣ p₁ ∓ d²` (`v₄₁(b²)` is even).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF41

open CF800 (Cop800 Tr800 Eqv800 XE800 scale800 cop_symm800 cop_dvd800 cop_mul800 cop_pow800
  cop_add_mul800 cop_left_mul800 cop_right_mul800 cop_of_dvd800 cop_neg800 cop_of_eq800
  cop_of_gcd800 gcd_of_cop800 pow_ne_zero800 sq_of_cop800 dvd_of_sq_dvd800 isq800 sq_pos800
  sq_nonneg800 sq_or_neg_sq800)

/-! ## `41` is prime -/

theorem gcd41_small : ∀ r : ℕ, r < 41 → r ≠ 0 → Nat.gcd 41 r = 1 := by decide

/-- `x` is a unit modulo `41` when `41 ∤ x`. -/
theorem cop41 {x : ℤ} (h : ¬ (41 : ℤ) ∣ x) : Cop800 41 x := by
  apply cop_of_gcd800
  have hr : x.natAbs % 41 < 41 := Nat.mod_lt _ (by decide)
  have hr0 : x.natAbs % 41 ≠ 0 := by
    intro h0
    apply h
    have : (41 : ℕ) ∣ x.natAbs := Nat.dvd_of_mod_eq_zero h0
    exact Int.natAbs_dvd_natAbs.mp this
  have e : Nat.gcd 41 x.natAbs = Nat.gcd 41 (x.natAbs % 41) := by
    rw [Nat.gcd_rec, Nat.gcd_comm]
  show Nat.gcd 41 x.natAbs = 1
  rw [e]; exact gcd41_small _ hr hr0

theorem dvd_mul41 {x y : ℤ} (h : (41 : ℤ) ∣ x * y) : (41 : ℤ) ∣ x ∨ (41 : ℤ) ∣ y := by
  by_cases hx : (41 : ℤ) ∣ x
  · exact Or.inl hx
  · exact Or.inr (cop_dvd800 (cop41 hx) h)

theorem dvd_sq41 {x : ℤ} (h : (41 : ℤ) ∣ x ^ 2) : (41 : ℤ) ∣ x := by
  rw [pow_two] at h
  rcases dvd_mul41 h with h | h <;> exact h

/-! ## Triples on `y² = x³ − 1681x` -/

/-- On the curve: `b² = a³ − 1681ad⁴`, `d ≠ 0`. -/
def OnC41 (t : Tr800) : Prop := t.b ^ 2 = t.a ^ 3 - 1681 * t.a * t.d ^ 4 ∧ t.d ≠ 0

/-- Reduced: on the curve, `d > 0`, `gcd(a, d) = 1`. -/
def Red41 (t : Tr800) : Prop := OnC41 t ∧ 0 < t.d ∧ Cop800 t.a t.d

/-- The weighted naive height `max(|a|, 41d²)`. -/
def ht41 (t : Tr800) : ℕ := max t.a.natAbs (41 * t.d.natAbs ^ 2)

theorem ht_ge41 (t : Tr800) : t.a.natAbs ≤ ht41 t ∧ 41 * t.d.natAbs ^ 2 ≤ ht41 t :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- **Every weighted triple is equivalent to a reduced one.** -/
theorem norm41 {t : Tr800} (h : OnC41 t) : ∃ t', Red41 t' ∧ Eqv800 t' t := by
  obtain ⟨A, B, D⟩ := t
  obtain ⟨hB, hD⟩ := h
  simp only at hB hD
  have hD2 : 0 < D ^ 2 := sq_pos800 hD
  set g := Nat.gcd A.natAbs ((D ^ 2).natAbs) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (Int.ne_of_gt hD2))
  obtain ⟨p, hp⟩ : (g : ℤ) ∣ A := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨q, hq⟩ : (g : ℤ) ∣ D ^ 2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hcop : Cop800 p q := by
    apply cop_of_gcd800
    have hc := Nat.coprime_div_gcd_div_gcd (m := A.natAbs) (n := (D ^ 2).natAbs) hg0
    rw [← hgdef] at hc
    have e1 : A.natAbs = g * p.natAbs := by rw [hp, Int.natAbs_mul, Int.natAbs_natCast]
    have e2 : (D ^ 2).natAbs = g * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
    rw [e1, e2, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at hc
    exact hc
  have hgz : (0 : ℤ) < g := Int.ofNat_lt.mpr hg0
  have hq0 : 0 < q := by
    rcases Int.lt_trichotomy q 0 with h | h | h
    · exfalso
      have := Int.mul_neg_of_pos_of_neg hgz h
      rw [← hq] at this; exact absurd hD2 (Int.not_lt.mpr (Int.le_of_lt this))
    · exfalso; rw [h, Int.mul_zero] at hq; rw [hq] at hD2; exact Int.lt_irrefl 0 hD2
    · exact h
  have key : (B * q ^ 2) ^ 2 = (D ^ 3) ^ 2 * (q * (p ^ 3 - 1681 * p * q ^ 2)) := by
    linear_combination q ^ 4 * hB + q ^ 4 * (A ^ 2 + A * (g : ℤ) * p + (g : ℤ) ^ 2 * p ^ 2 -
      1681 * D ^ 4) * hp + (-1681 * q ^ 4 * (g : ℤ) * p * (D ^ 2 + (g : ℤ) * q) -
      q * (p ^ 3 - 1681 * p * q ^ 2) * (D ^ 4 + D ^ 2 * (g : ℤ) * q + (g : ℤ) ^ 2 * q ^ 2)) * hq
  obtain ⟨c, hc⟩ : D ^ 3 ∣ B * q ^ 2 := dvd_of_sq_dvd800 ⟨_, key⟩
  have hc2 : q * (p ^ 3 - 1681 * p * q ^ 2) = c ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 (pow_ne_zero800 hD 3) 2)
    linear_combination -key + (B * q ^ 2 + D ^ 3 * c) * hc
  have hcq : Cop800 q (p ^ 3 - 1681 * p * q ^ 2) := by
    have := cop_add_mul800 (cop_pow800 (cop_symm800 hcop) 3) (-1681 * p * q)
    exact cop_of_eq800 this (by ring)
  obtain ⟨r, hr0, hr⟩ := sq_of_cop800 hcq hc2 (Int.le_of_lt hq0)
  subst hr
  have hr : r ≠ 0 := by
    intro h0; rw [h0] at hq0; exact absurd hq0 (by decide)
  have hrpos : 0 < r := by
    rcases Int.lt_or_gt_of_ne hr with h | h
    · exact absurd hr0 (Int.not_le.mpr h)
    · exact h
  obtain ⟨b, rfl⟩ : r ∣ c := dvd_of_sq_dvd800 ⟨p ^ 3 - 1681 * p * (r ^ 2) ^ 2, by rw [← hc2]⟩
  have hb : b ^ 2 = p ^ 3 - 1681 * p * r ^ 4 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hr 2)
    linear_combination -hc2
  refine ⟨⟨p, b, r⟩, ⟨⟨hb, hr⟩, hrpos, ?_⟩, ?_, ?_⟩
  · show Cop800 p r
    exact cop_left_mul800 (cop_of_eq800 hcop (by ring : r ^ 2 = r * r))
  · simp only
    linear_combination p * hq - r ^ 2 * hp
  · simp only
    apply Int.eq_of_mul_eq_mul_left hr
    linear_combination -hc

/-! ## Reduced triples and fractions -/

theorem red_dvd41 {t : Tr800} (h : Red41 t) {M N : ℤ} (e : t.a * M = N * t.d ^ 2) :
    t.a ∣ N := by
  have hc : Cop800 t.a (t.d ^ 2) := cop_pow800 h.2.2 2
  exact cop_dvd800 hc ⟨M, by linear_combination -e⟩

/-- **If `x = N/M` then `|a| ≤ |N|` and `d² ≤ M`.** -/
theorem red_le41 {t : Tr800} (h : Red41 t) {M N : ℤ} (hM : 0 < M) (e : t.a * M = N * t.d ^ 2) :
    t.a.natAbs ≤ N.natAbs ∧ t.d.natAbs ^ 2 ≤ M.natAbs := by
  have hc : Cop800 (t.d ^ 2) t.a := cop_symm800 (cop_pow800 h.2.2 2)
  obtain ⟨k, hk⟩ : t.d ^ 2 ∣ M := cop_dvd800 hc ⟨N, by linear_combination e⟩
  have hd2 : t.d ^ 2 ≠ 0 := pow_ne_zero800 h.1.2 2
  have hk0 : k ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hk; exact Int.ne_of_gt hM hk
  have hN : N = t.a * k := by
    apply Int.eq_of_mul_eq_mul_left hd2
    linear_combination -e + t.a * hk
  have hkp : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  constructor
  · rw [hN, Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ hkp
  · rw [hk, Int.natAbs_mul, Int.natAbs_pow]; exact Nat.le_mul_of_pos_right _ hkp

/-- A reduced triple whose `x` is a square (in some representation) has `a` a square. -/
theorem red_sq41 {t s : Tr800} (hs : s.d ≠ 0) (e : XE800 t s) {r : ℤ}
    (hr : s.a = r ^ 2) : ∃ m : ℤ, t.a = m ^ 2 := by
  unfold XE800 at e
  exact isq800 hs (M := s.d) (N := r * t.d) (by rw [e, hr]; ring)

/-! ## Square classes -/

/-- **`XY = w²`, common divisors of `X, Y` divide `D` ⇒ `X = ±g r²`, `g ∣ D`.** -/
theorem sqcls41 {X Y w : ℤ} (hXY : X * Y = w ^ 2) (hX : X ≠ 0) (D : ℕ)
    (hD : ∀ g : ℤ, g ∣ X → g ∣ Y → g ∣ (D : ℤ)) :
    ∃ g : ℕ, g ∣ D ∧ ∃ r : ℤ, X = g * r ^ 2 ∨ X = -(g * r ^ 2) := by
  set G := Nat.gcd X.natAbs Y.natAbs with hGdef
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hX)
  obtain ⟨p, hp⟩ : (G : ℤ) ∣ X := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨q, hq⟩ : (G : ℤ) ∣ Y := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hcop : Cop800 p q := by
    apply cop_of_gcd800
    have hc := Nat.coprime_div_gcd_div_gcd (m := X.natAbs) (n := Y.natAbs) hG0
    rw [← hGdef] at hc
    have e1 : X.natAbs = G * p.natAbs := by rw [hp, Int.natAbs_mul, Int.natAbs_natCast]
    have e2 : Y.natAbs = G * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
    rw [e1, e2, Nat.mul_div_cancel_left _ hG0, Nat.mul_div_cancel_left _ hG0] at hc
    exact hc
  have hGz : (G : ℤ) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hG0)
  obtain ⟨w1, hw1⟩ : (G : ℤ) ∣ w := dvd_of_sq_dvd800 ⟨p * q, by rw [← hXY, hp, hq]; ring⟩
  have hpq : p * q = w1 ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hGz 2)
    rw [hp, hq, hw1] at hXY
    linear_combination hXY
  obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop hpq
  · refine ⟨G, Int.ofNat_dvd.mp (hD _ ⟨p, hp⟩ ⟨q, hq⟩), r, Or.inl ?_⟩
    rw [hp, hr]
  · refine ⟨G, Int.ofNat_dvd.mp (hD _ ⟨p, hp⟩ ⟨q, hq⟩), r, Or.inr ?_⟩
    rw [hp, hr]; ring

theorem div1681 : ∀ g : ℕ, g < 1682 → 1681 % g = 0 → g = 1 ∨ g = 41 ∨ g = 1681 := by
  decide +kernel

theorem div82 : ∀ g : ℕ, g < 83 → 82 % g = 0 → g = 1 ∨ g = 2 ∨ g = 41 ∨ g = 82 := by
  decide +kernel

theorem dvd1681 {g : ℕ} (h : g ∣ 1681) : g = 1 ∨ g = 41 ∨ g = 1681 :=
  div1681 g (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)) (Nat.mod_eq_zero_of_dvd h)

theorem dvd82 {g : ℕ} (h : g ∣ 82) : g = 1 ∨ g = 2 ∨ g = 41 ∨ g = 82 :=
  div82 g (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)) (Nat.mod_eq_zero_of_dvd h)

/-- **`a ∈ {±1, ±41} · ℤ²`.** -/
theorem uclass41 {t : Tr800} (h : Red41 t) (ha : t.a ≠ 0) :
    ∃ n : ℤ, t.a = n ^ 2 ∨ t.a = -n ^ 2 ∨ t.a = 41 * n ^ 2 ∨ t.a = -(41 * n ^ 2) := by
  obtain ⟨⟨hb, -⟩, -, hc⟩ := h
  generalize t.a = a at hb hc ha ⊢
  generalize t.b = b at hb
  generalize t.d = d at hb hc
  obtain ⟨g, hg, r, hr⟩ := sqcls41 (X := a) (Y := a ^ 2 - 1681 * d ^ 4) (w := b)
    (by rw [hb]; ring) ha 1681 (by
      intro g h1 h2
      have hgd : Cop800 g (d ^ 4) := cop_pow800 (cop_of_dvd800 hc h1) 4
      apply cop_dvd800 hgd
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      exact ⟨a * u - v, by linear_combination -hv + a * hu⟩)
  rcases dvd1681 hg with rfl | rfl | rfl <;> rcases hr with hr | hr
  · exact ⟨r, Or.inl (by rw [hr]; push_cast; ring)⟩
  · exact ⟨r, Or.inr (Or.inl (by rw [hr]; push_cast; ring))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inl (by rw [hr]; push_cast; ring)))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inr (by rw [hr]; push_cast; ring)))⟩
  · exact ⟨41 * r, Or.inl (by rw [hr]; push_cast; ring)⟩
  · exact ⟨41 * r, Or.inr (Or.inl (by rw [hr]; push_cast; ring))⟩

/-- **`m² − 41d² ∈ {1, 2, 41, 82} · ℤ²`.** -/
theorem vclass41 {m d k : ℤ} (hmd : Cop800 m d) (hk : m ^ 4 - 1681 * d ^ 4 = k ^ 2)
    (hk0 : k ≠ 0) : ∃ n : ℤ, m ^ 2 - 41 * d ^ 2 = n ^ 2 ∨ m ^ 2 - 41 * d ^ 2 = 2 * n ^ 2 ∨
      m ^ 2 - 41 * d ^ 2 = 41 * n ^ 2 ∨ m ^ 2 - 41 * d ^ 2 = 82 * n ^ 2 := by
  have hXY : (m ^ 2 - 41 * d ^ 2) * (m ^ 2 + 41 * d ^ 2) = k ^ 2 := by linear_combination hk
  have hk2 := sq_pos800 hk0
  have hX : m ^ 2 - 41 * d ^ 2 ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at hXY; rw [← hXY] at hk2; exact Int.lt_irrefl 0 hk2
  have hY : 0 ≤ m ^ 2 + 41 * d ^ 2 := by
    have := sq_nonneg800 m; have := sq_nonneg800 d; omega
  have hXpos : 0 < m ^ 2 - 41 * d ^ 2 := by
    rcases Int.lt_or_gt_of_ne hX with h | h
    · exfalso
      have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt h) hY
      rw [Int.mul_zero, hXY] at this
      omega
    · exact h
  have hcd : Cop800 (m ^ 2 - 41 * d ^ 2) d :=
    cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_pow800 (cop_symm800 hmd) 2) (-41 * d))
      (by ring))
  obtain ⟨g, hg, r, hr⟩ := sqcls41 hXY hX 82 (by
    intro g h1 h2
    have hgd : Cop800 g (d ^ 2) := cop_pow800 (cop_of_dvd800 hcd h1) 2
    apply cop_dvd800 hgd
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := h2
    exact ⟨v - u, by linear_combination hv - hu⟩)
  have hneg : ∀ G : ℤ, 0 ≤ G → m ^ 2 - 41 * d ^ 2 = -(G * r ^ 2) → False := by
    intro G hG e
    have := Int.mul_nonneg hG (sq_nonneg800 r)
    omega
  rcases dvd82 hg with rfl | rfl | rfl | rfl <;> rcases hr with hr | hr
  · exact ⟨r, Or.inl (by rw [hr]; push_cast; ring)⟩
  · exact absurd hr (hneg 1 (by decide))
  · exact ⟨r, Or.inr (Or.inl (by rw [hr]; push_cast; ring))⟩
  · exact absurd hr (hneg 2 (by decide))
  · exact ⟨r, Or.inr (Or.inr (Or.inl (by rw [hr]; push_cast; ring)))⟩
  · exact absurd hr (hneg 41 (by decide))
  · exact ⟨r, Or.inr (Or.inr (Or.inr (by rw [hr]; push_cast; ring)))⟩
  · exact absurd hr (hneg 82 (by decide))

/-! ## The 41-adic cases -/

/-- **If `41 ∣ a = 41p₁` then `41 ∣ p₁` or `41 ∣ p₁ ∓ d²`.** -/
theorem f41 {t : Tr800} (h : Red41 t) {p1 : ℤ} (hp : t.a = 41 * p1) :
    (41 : ℤ) ∣ p1 ∨ (41 : ℤ) ∣ p1 - t.d ^ 2 ∨ (41 : ℤ) ∣ p1 + t.d ^ 2 := by
  obtain ⟨⟨hb, -⟩, -, -⟩ := h
  rw [hp] at hb
  generalize t.b = b at hb
  generalize t.d = d at hb ⊢
  by_cases h1 : (41 : ℤ) ∣ p1
  · exact Or.inl h1
  by_cases h2 : (41 : ℤ) ∣ p1 - d ^ 2
  · exact Or.inr (Or.inl h2)
  by_cases h3 : (41 : ℤ) ∣ p1 + d ^ 2
  · exact Or.inr (Or.inr h3)
  exfalso
  have hK : ¬ (41 : ℤ) ∣ p1 * ((p1 - d ^ 2) * (p1 + d ^ 2)) := by
    intro h
    rcases dvd_mul41 h with h | h
    · exact h1 h
    · rcases dvd_mul41 h with h | h
      · exact h2 h
      · exact h3 h
  generalize hKdef : p1 * ((p1 - d ^ 2) * (p1 + d ^ 2)) = K at hK
  have hb' : b ^ 2 = 68921 * K := by rw [hb, ← hKdef]; ring
  obtain ⟨b1, rfl⟩ : (41 : ℤ) ∣ b := dvd_sq41 ⟨1681 * K, by rw [hb']; ring⟩
  obtain ⟨b2, rfl⟩ : (41 : ℤ) ∣ b1 := dvd_sq41 ⟨K, by
    apply Int.eq_of_mul_eq_mul_left (by decide : (1681 : ℤ) ≠ 0); linear_combination hb'⟩
  exact hK ⟨b2 ^ 2, by apply Int.eq_of_mul_eq_mul_left (by decide : (68921 : ℤ) ≠ 0)
                       linear_combination -hb'⟩

end TDLean.Millennium.BSD.CF41
