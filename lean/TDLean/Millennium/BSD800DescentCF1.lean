import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import TDLean.Millennium.BSDRank

/-!
# `y² = x³ − 25x`: rational points as integer triples, choice-free

A rational point `(x, y)` of `E : y² = x³ − 25x` is written as an integer triple `(a, b, d)` with
`x = a/d²`, `y = b/d³` and `b² = a³ − 25ad⁴` (`OnC800`, *weighted triple*, `d ≠ 0`). Two triples
are the same point when `a d'² = a' d²` and `b d'³ = b' d³` (`Eqv800`); only the `x`-coordinates
agree when the first equation holds (`XE800`). A triple is *reduced* (`Red800`) when moreover
`d > 0` and `a, d` are coprime (Bézout, `Cop800`); its naive height is `max(|a|, d²)` (`ht800`).

* `sq_of_cop800`: a nonnegative coprime factor of a square is a square;
* **`norm800`**: every weighted triple is equivalent to a reduced one (the denominator of `x` is
  a square and `y d³` is integral: the "`y q²` is integral, `q` is a square" facts);
* `red_le800`, `red_dvd800`: if `x = N/M` then `|a| ≤ |N|`, `d² ≤ M` and `a ∣ N`;
* `eqv_map800`: weighted-homogeneous formulas respect `Eqv800` (through `scale800`).

Everything is over `ℤ`/`ℕ`; tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-! ## Bézout coprimality -/

/-- `x, y` are coprime (Bézout form). -/
def Cop800 (x y : ℤ) : Prop := ∃ u v : ℤ, u * x + v * y = 1

theorem cop_symm800 {x y : ℤ} (h : Cop800 x y) : Cop800 y x := by
  obtain ⟨u, v, h⟩ := h; exact ⟨v, u, by linear_combination h⟩

theorem cop_dvd800 {x y z : ℤ} (h : Cop800 x y) (hd : x ∣ y * z) : x ∣ z := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hd
  exact ⟨u * z + v * k, by linear_combination (-z) * huv + v * hk⟩

theorem cop_mul800 {x y z : ℤ} (h1 : Cop800 x y) (h2 : Cop800 x z) : Cop800 x (y * z) := by
  obtain ⟨u, v, h1⟩ := h1
  obtain ⟨u', v', h2⟩ := h2
  exact ⟨u * u' * x + u * v' * z + v * y * u', v * v', by
    linear_combination (u' * x + v' * z) * h1 + h2⟩

theorem cop_pow800 {x y : ℤ} (h : Cop800 x y) : ∀ n : ℕ, Cop800 x (y ^ n)
  | 0 => ⟨0, 1, by ring⟩
  | n + 1 => by rw [pow_succ]; exact cop_mul800 (cop_pow800 h n) h

theorem cop_add_mul800 {x y : ℤ} (h : Cop800 x y) (k : ℤ) : Cop800 x (y + k * x) := by
  obtain ⟨u, v, h⟩ := h; exact ⟨u - v * k, v, by linear_combination h⟩

theorem cop_left_mul800 {x y z : ℤ} (h : Cop800 x (y * z)) : Cop800 x y := by
  obtain ⟨u, v, h⟩ := h; exact ⟨u, v * z, by linear_combination h⟩

theorem cop_right_mul800 {x y z : ℤ} (h : Cop800 x (y * z)) : Cop800 x z := by
  obtain ⟨u, v, h⟩ := h; exact ⟨u, v * y, by linear_combination h⟩

theorem cop_of_dvd800 {x y z : ℤ} (h : Cop800 x y) (hz : z ∣ x) : Cop800 z y := by
  obtain ⟨u, v, h⟩ := h
  obtain ⟨k, rfl⟩ := hz
  exact ⟨u * k, v, by linear_combination h⟩

theorem cop_neg800 {x y : ℤ} (h : Cop800 x y) : Cop800 x (-y) := by
  obtain ⟨u, v, h⟩ := h; exact ⟨u, -v, by linear_combination h⟩

theorem cop_of_eq800 {x y y' : ℤ} (h : Cop800 x y) (e : y = y') : Cop800 x y' := e ▸ h

/-- `x` is a unit modulo `5` when `5 ∤ x`. -/
theorem cop5800 {x : ℤ} (h : ¬ (5 : ℤ) ∣ x) : Cop800 5 x := by
  have e := Int.emod_add_mul_ediv x 5
  have h0 : x % 5 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  generalize x / 5 = q at e
  rcases this with h1 | h1 | h1 | h1 <;> rw [h1] at e
  · exact ⟨-q, 1, by linear_combination -e⟩
  · exact ⟨-(3 * q + 1), 3, by linear_combination -3 * e⟩
  · exact ⟨-(2 * q + 1), 2, by linear_combination -2 * e⟩
  · exact ⟨-(4 * q + 3), 4, by linear_combination -4 * e⟩

/-- `5` is prime. -/
theorem five_dvd_mul800 {x y : ℤ} (h : (5 : ℤ) ∣ x * y) : (5 : ℤ) ∣ x ∨ (5 : ℤ) ∣ y := by
  by_cases hx : (5 : ℤ) ∣ x
  · exact Or.inl hx
  · exact Or.inr (cop_dvd800 (cop5800 hx) h)

theorem five_dvd_sq800 {x : ℤ} (h : (5 : ℤ) ∣ x ^ 2) : (5 : ℤ) ∣ x := by
  rw [pow_two] at h
  rcases five_dvd_mul800 h with h | h <;> exact h

/-- An odd number is a unit modulo `2`. -/
theorem cop2800 {x : ℤ} (h : x % 2 = 1) : Cop800 2 x := by
  have e := Int.emod_add_mul_ediv x 2
  rw [h] at e
  generalize x / 2 = q at e
  exact ⟨-q, 1, by linear_combination -e⟩

theorem cop_of_gcd800 {x y : ℤ} (h : Nat.gcd x.natAbs y.natAbs = 1) : Cop800 x y := by
  have e := Nat.gcd_eq_gcd_ab x.natAbs y.natAbs
  rw [h] at e
  generalize Nat.gcdA x.natAbs y.natAbs = s at e
  generalize Nat.gcdB x.natAbs y.natAbs = t at e
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy
  · exact ⟨s, t, by rw [hx, hy]; linear_combination -e⟩
  · exact ⟨s, -t, by rw [hx, hy]; linear_combination -e⟩
  · exact ⟨-s, t, by rw [hx, hy]; linear_combination -e⟩
  · exact ⟨-s, -t, by rw [hx, hy]; linear_combination -e⟩

theorem gcd_of_cop800 {x y : ℤ} (h : Cop800 x y) : Nat.gcd x.natAbs y.natAbs = 1 := by
  obtain ⟨u, v, h⟩ := h
  have h1 : ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℤ) ∣ x := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have h2 : ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℤ) ∣ y := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have h3 : ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℤ) ∣ 1 := by
    rw [← h]; exact Int.dvd_add (Int.dvd_mul_of_dvd_right h1) (Int.dvd_mul_of_dvd_right h2)
  have := Int.ofNat_dvd_left.mp h3
  exact Nat.dvd_one.mp this

/-! ## Squares -/

theorem pow_ne_zero800 {x : ℤ} (h : x ≠ 0) : ∀ n : ℕ, x ^ n ≠ 0
  | 0 => by rw [pow_zero]; decide
  | n + 1 => by rw [pow_succ]; exact Int.mul_ne_zero (pow_ne_zero800 h n) h

/-- **A nonnegative coprime factor of a square is a square.** -/
theorem sq_of_cop800 {u v w : ℤ} (h : Cop800 u v) (huv : u * v = w ^ 2) (hu : 0 ≤ u) :
    ∃ r : ℤ, 0 ≤ r ∧ u = r ^ 2 := by
  have hn : u.natAbs * v.natAbs = w.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, huv, Int.natAbs_pow]
  have hs := CF.sq_of_coprime (gcd_of_cop800 h) hn
  generalize Nat.gcd u.natAbs w.natAbs = G at hs
  refine ⟨(G : ℤ), Int.natCast_nonneg _, ?_⟩
  have e : u = ((u.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg hu).symm
  rw [e, hs]
  push_cast; ring

theorem dvd_of_sq_dvd800 {x y : ℤ} (h : x ^ 2 ∣ y ^ 2) : x ∣ y :=
  (Int.pow_dvd_pow_iff (by decide)).mp h

/-- `X M² = N²`, `M ≠ 0` ⇒ `X` is a square. -/
theorem isq800 {X M N : ℤ} (hM : M ≠ 0) (h : X * M ^ 2 = N ^ 2) : ∃ r : ℤ, X = r ^ 2 := by
  obtain ⟨k, rfl⟩ : M ∣ N := dvd_of_sq_dvd800 ⟨X, by rw [← h]; ring⟩
  refine ⟨k, Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hM 2) ?_⟩
  linear_combination h

theorem sq_pos800 {x : ℤ} (h : x ≠ 0) : 0 < x ^ 2 := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · have := Int.mul_pos_of_neg_of_neg h h; rw [pow_two]; exact this
  · have := Int.mul_pos h h; rw [pow_two]; exact this

theorem sq_nonneg800 (x : ℤ) : 0 ≤ x ^ 2 := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Int.le_of_lt (sq_pos800 (Int.ne_of_lt h))
  · rw [h]; decide
  · exact Int.le_of_lt (sq_pos800 (Int.ne_of_gt h))

/-! ## Triples -/

/-- An integer triple `(a, b, d)`: the point `(a/d², b/d³)`. -/
structure Tr800 where
  a : ℤ
  b : ℤ
  d : ℤ

/-- On the curve: `b² = a³ − 25ad⁴`, `d ≠ 0`. -/
def OnC800 (t : Tr800) : Prop := t.b ^ 2 = t.a ^ 3 - 25 * t.a * t.d ^ 4 ∧ t.d ≠ 0

/-- Reduced: on the curve, `d > 0`, `gcd(a, d) = 1`. -/
def Red800 (t : Tr800) : Prop := OnC800 t ∧ 0 < t.d ∧ Cop800 t.a t.d

/-- The same point. -/
def Eqv800 (t t' : Tr800) : Prop :=
  t.a * t'.d ^ 2 = t'.a * t.d ^ 2 ∧ t.b * t'.d ^ 3 = t'.b * t.d ^ 3

/-- The same `x`-coordinate. -/
def XE800 (t t' : Tr800) : Prop := t.a * t'.d ^ 2 = t'.a * t.d ^ 2

/-- The naive height `max(|a|, d²)`. -/
def ht800 (t : Tr800) : ℕ := max t.a.natAbs (t.d.natAbs ^ 2)

/-- `(μ²a, μ³b, μd)`. -/
def scale800 (μ : ℤ) (t : Tr800) : Tr800 := ⟨μ ^ 2 * t.a, μ ^ 3 * t.b, μ * t.d⟩

theorem eqv_refl800 (t : Tr800) : Eqv800 t t := ⟨rfl, rfl⟩

theorem eqv_symm800 {t t' : Tr800} (h : Eqv800 t t') : Eqv800 t' t := ⟨h.1.symm, h.2.symm⟩

theorem xe_of_eqv800 {t t' : Tr800} (h : Eqv800 t t') : XE800 t t' := h.1

theorem xe_symm800 {t t' : Tr800} (h : XE800 t t') : XE800 t' t := h.symm

theorem eqv_trans800 {t u v : Tr800} (h1 : Eqv800 t u) (h2 : Eqv800 u v) (hu : u.d ≠ 0) :
    Eqv800 t v := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  constructor
  · apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hu 2)
    linear_combination v.d ^ 2 * h1a + t.d ^ 2 * h2a
  · apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hu 3)
    linear_combination v.d ^ 3 * h1b + t.d ^ 3 * h2b

theorem xe_trans800 {t u v : Tr800} (h1 : XE800 t u) (h2 : XE800 u v) (hu : u.d ≠ 0) :
    XE800 t v := by
  apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hu 2)
  unfold XE800 at h1 h2
  linear_combination v.d ^ 2 * h1 + t.d ^ 2 * h2

theorem eqv_scale800 (μ : ℤ) (t : Tr800) : Eqv800 t (scale800 μ t) :=
  ⟨by simp only [scale800]; ring, by simp only [scale800]; ring⟩

theorem scale_eq800 {t t' : Tr800} (h : Eqv800 t t') : scale800 t'.d t = scale800 t.d t' := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨a, b, d⟩ := t
  obtain ⟨a', b', d'⟩ := t'
  simp only [scale800, Tr800.mk.injEq]
  exact ⟨by linear_combination ha, by linear_combination hb, by ring⟩

/-- **Weighted-homogeneous formulas respect `Eqv800`.** -/
theorem eqv_map800 (F : Tr800 → Tr800) (hF : ∀ μ s, Eqv800 (F s) (F (scale800 μ s)))
    {t t' : Tr800} (h : Eqv800 t t') (h1 : (F (scale800 t'.d t)).d ≠ 0) : Eqv800 (F t) (F t') := by
  refine eqv_trans800 (hF t'.d t) ?_ h1
  rw [scale_eq800 h]
  exact eqv_symm800 (hF _ _)

/-! ## Normal form -/

theorem natAbs_sq800 (x : ℤ) : ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2 := by
  exact Int.natAbs_sq x

/-- **Every weighted triple is equivalent to a reduced one.** -/
theorem norm800 {t : Tr800} (h : OnC800 t) : ∃ t', Red800 t' ∧ Eqv800 t' t := by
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
  -- `c = B q² / D³` is an integer with `c² = q (p³ − 25 p q²)`
  have key : (B * q ^ 2) ^ 2 = (D ^ 3) ^ 2 * (q * (p ^ 3 - 25 * p * q ^ 2)) := by
    linear_combination q ^ 4 * hB + q ^ 4 * (A ^ 2 + A * (g : ℤ) * p + (g : ℤ) ^ 2 * p ^ 2 -
      25 * D ^ 4) * hp + (-25 * q ^ 4 * (g : ℤ) * p * (D ^ 2 + (g : ℤ) * q) -
      q * (p ^ 3 - 25 * p * q ^ 2) * (D ^ 4 + D ^ 2 * (g : ℤ) * q + (g : ℤ) ^ 2 * q ^ 2)) * hq
  obtain ⟨c, hc⟩ : D ^ 3 ∣ B * q ^ 2 := dvd_of_sq_dvd800 ⟨_, key⟩
  have hc2 : q * (p ^ 3 - 25 * p * q ^ 2) = c ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 (pow_ne_zero800 hD 3) 2)
    linear_combination -key + (B * q ^ 2 + D ^ 3 * c) * hc
  have hcq : Cop800 q (p ^ 3 - 25 * p * q ^ 2) := by
    have := cop_add_mul800 (cop_pow800 (cop_symm800 hcop) 3) (-25 * p * q)
    exact cop_of_eq800 this (by ring)
  obtain ⟨r, hr0, hr⟩ := sq_of_cop800 hcq hc2 (Int.le_of_lt hq0)
  subst hr
  have hr : r ≠ 0 := by
    intro h0; rw [h0] at hq0; exact absurd hq0 (by decide)
  have hrpos : 0 < r := by
    rcases Int.lt_or_gt_of_ne hr with h | h
    · exact absurd hr0 (Int.not_le.mpr h)
    · exact h
  obtain ⟨b, rfl⟩ : r ∣ c := dvd_of_sq_dvd800 ⟨p ^ 3 - 25 * p * (r ^ 2) ^ 2, by rw [← hc2]⟩
  have hb : b ^ 2 = p ^ 3 - 25 * p * r ^ 4 := by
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

theorem red_dvd800 {t : Tr800} (h : Red800 t) {M N : ℤ} (e : t.a * M = N * t.d ^ 2) :
    t.a ∣ N := by
  have hc : Cop800 t.a (t.d ^ 2) := cop_pow800 h.2.2 2
  exact cop_dvd800 hc ⟨M, by linear_combination -e⟩

/-- **If `x = N/M` then `|a| ≤ |N|` and `d² ≤ M`.** -/
theorem red_le800 {t : Tr800} (h : Red800 t) {M N : ℤ} (hM : 0 < M) (e : t.a * M = N * t.d ^ 2) :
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
theorem red_sq800 {t s : Tr800} (hs : s.d ≠ 0) (e : XE800 t s) {r : ℤ}
    (hr : s.a = r ^ 2) : ∃ m : ℤ, t.a = m ^ 2 := by
  unfold XE800 at e
  exact isq800 hs (M := s.d) (N := r * t.d) (by rw [e, hr]; ring)

theorem ht_ge800 (t : Tr800) : t.a.natAbs ≤ ht800 t ∧ t.d.natAbs ^ 2 ≤ ht800 t :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

end TDLean.Millennium.BSD.CF800
