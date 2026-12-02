import TDLean.Millennium.BSD800DescentCF2
import TDLean.Factor.PureUnique

/-!
# `E_p : y² = x³ − p²x`, `p` prime: rational points as integer triples, choice-free

The integer layer of the 2-descent for the congruent-number curves `E_p`, uniform in the prime
`p`. A rational point `(x, y)` is an integer triple `(a, b, d)` (`CF800.Tr800`) with `x = a/d²`,
`y = b/d³` and `b² = a³ − p²ad⁴` (`OnCp p`); it is *reduced* (`RedP p`) when moreover `d > 0` and
`a, d` are coprime (Bézout, `CF800.Cop800`).

* `pdvd_mul`, `pdvd_sq`, `copP`: Euclid's lemma and coprimality for the prime `p` over `ℤ`;
* **`normP`**: every triple on `E_p` is equivalent to a reduced one;
* `red_dvdP`, `red_leP`, `red_sqP`: if `x = N/M` then `a ∣ N`, `|a| ≤ |N|`, `d² ≤ M`; a reduced
  triple with square `x` has square `a`.

The generic lemmas on triples (`Eqv800`, `XE800`, `ht800`, `Cop800`, ...) are those of
`BSD800DescentCF1` (they do not depend on the curve). Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CFp5

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)
open CF800 (Tr800 Cop800 Eqv800 XE800 ht800 cop_symm800 cop_dvd800 cop_mul800 cop_pow800
  cop_add_mul800 cop_left_mul800 cop_right_mul800 cop_of_dvd800 cop_neg800 cop_of_eq800
  cop_of_gcd800 gcd_of_cop800 pow_ne_zero800 sq_of_cop800 dvd_of_sq_dvd800 isq800 sq_pos800
  sq_nonneg800)

/-! ## The prime `p` over `ℤ` -/

theorem pdvd_mul {p : ℕ} (hp : IsPrime p) {x y : ℤ} (h : (p : ℤ) ∣ x * y) :
    (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  have h' : p ∣ x.natAbs * y.natAbs := by rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp h
  rcases euclid_lemma hp _ _ h' with h1 | h1
  · exact Or.inl (Int.ofNat_dvd_left.mpr h1)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h1)

theorem pdvd_sq {p : ℕ} (hp : IsPrime p) {x : ℤ} (h : (p : ℤ) ∣ x ^ 2) : (p : ℤ) ∣ x := by
  rw [pow_two] at h
  rcases pdvd_mul hp h with h | h <;> exact h

/-- `x` is a unit modulo `p` when `p ∤ x`. -/
theorem copP {p : ℕ} (hp : IsPrime p) {x : ℤ} (h : ¬ (p : ℤ) ∣ x) : Cop800 (p : ℤ) x := by
  apply cop_of_gcd800
  rw [Int.natAbs_natCast]
  rcases hp.2 _ (Nat.gcd_dvd_left p x.natAbs) with h1 | h1
  · exact h1
  · exfalso; apply h
    apply Int.ofNat_dvd_left.mpr
    have := Nat.gcd_dvd_right p x.natAbs
    rw [h1] at this; exact this

theorem p_ne_zero {p : ℕ} (hp : IsPrime p) : (p : ℤ) ≠ 0 := by
  have := hp.1; omega

theorem not_pdvd_one {p : ℕ} (hp : IsPrime p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have h1 := Int.ofNat_dvd_left.mp h
  have h2 := Nat.le_of_dvd (by decide) h1
  have := hp.1; omega

theorem not_p_d {p : ℕ} (hp : IsPrime p) {a d : ℤ} (h : Cop800 a d) (hpa : (p : ℤ) ∣ a) :
    ¬ (p : ℤ) ∣ d := by
  intro hd
  obtain ⟨u, v, h⟩ := h
  obtain ⟨a1, rfl⟩ := hpa
  obtain ⟨d1, rfl⟩ := hd
  exact not_pdvd_one hp ⟨u * a1 + v * d1, by linear_combination -h⟩

theorem cop_d_of_dvdP {a d a1 P : ℤ} (h : Cop800 a d) (e : a = P * a1) : Cop800 a1 d :=
  cop_of_dvd800 h ⟨P, by rw [e]; ring⟩

/-! ## Triples on `E_p` -/

/-- On the curve: `b² = a³ − p²ad⁴`, `d ≠ 0`. -/
def OnCp (p : ℕ) (t : Tr800) : Prop :=
  t.b ^ 2 = t.a ^ 3 - (p : ℤ) ^ 2 * t.a * t.d ^ 4 ∧ t.d ≠ 0

/-- Reduced: on the curve, `d > 0`, `gcd(a, d) = 1`. -/
def RedP (p : ℕ) (t : Tr800) : Prop := OnCp p t ∧ 0 < t.d ∧ Cop800 t.a t.d

/-- **Every triple on `E_p` is equivalent to a reduced one.** -/
theorem normP {p : ℕ} {t : Tr800} (h : OnCp p t) : ∃ t', RedP p t' ∧ Eqv800 t' t := by
  obtain ⟨A, B, D⟩ := t
  obtain ⟨hB, hD⟩ := h
  simp only at hB hD
  generalize hN : (p : ℤ) ^ 2 = N at hB
  have hD2 : 0 < D ^ 2 := sq_pos800 hD
  set g := Nat.gcd A.natAbs ((D ^ 2).natAbs) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (Int.ne_of_gt hD2))
  obtain ⟨p', hp⟩ : (g : ℤ) ∣ A := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨q, hq⟩ : (g : ℤ) ∣ D ^ 2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hcop : Cop800 p' q := by
    apply cop_of_gcd800
    have hc := Nat.coprime_div_gcd_div_gcd (m := A.natAbs) (n := (D ^ 2).natAbs) hg0
    rw [← hgdef] at hc
    have e1 : A.natAbs = g * p'.natAbs := by rw [hp, Int.natAbs_mul, Int.natAbs_natCast]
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
  have key : (B * q ^ 2) ^ 2 = (D ^ 3) ^ 2 * (q * (p' ^ 3 - N * p' * q ^ 2)) := by
    linear_combination q ^ 4 * hB + q ^ 4 * (A ^ 2 + A * (g : ℤ) * p' + (g : ℤ) ^ 2 * p' ^ 2 -
      N * D ^ 4) * hp + (-N * q ^ 4 * (g : ℤ) * p' * (D ^ 2 + (g : ℤ) * q) -
      q * (p' ^ 3 - N * p' * q ^ 2) * (D ^ 4 + D ^ 2 * (g : ℤ) * q + (g : ℤ) ^ 2 * q ^ 2)) * hq
  obtain ⟨c, hc⟩ : D ^ 3 ∣ B * q ^ 2 := dvd_of_sq_dvd800 ⟨_, key⟩
  have hc2 : q * (p' ^ 3 - N * p' * q ^ 2) = c ^ 2 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 (pow_ne_zero800 hD 3) 2)
    linear_combination -key + (B * q ^ 2 + D ^ 3 * c) * hc
  have hcq : Cop800 q (p' ^ 3 - N * p' * q ^ 2) := by
    have := cop_add_mul800 (cop_pow800 (cop_symm800 hcop) 3) (-N * p' * q)
    exact cop_of_eq800 this (by ring)
  obtain ⟨r, hr0, hr⟩ := sq_of_cop800 hcq hc2 (Int.le_of_lt hq0)
  subst hr
  have hr : r ≠ 0 := by
    intro h0; rw [h0] at hq0; exact absurd hq0 (by decide)
  have hrpos : 0 < r := by
    rcases Int.lt_or_gt_of_ne hr with h | h
    · exact absurd hr0 (Int.not_le.mpr h)
    · exact h
  obtain ⟨b, rfl⟩ : r ∣ c := dvd_of_sq_dvd800 ⟨p' ^ 3 - N * p' * (r ^ 2) ^ 2, by rw [← hc2]⟩
  have hb : b ^ 2 = p' ^ 3 - N * p' * r ^ 4 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero800 hr 2)
    linear_combination -hc2
  refine ⟨⟨p', b, r⟩, ⟨⟨by rw [hN]; exact hb, hr⟩, hrpos, ?_⟩, ?_, ?_⟩
  · change Cop800 p' r
    exact cop_left_mul800 (cop_of_eq800 hcop (by ring : r ^ 2 = r * r))
  · simp only
    linear_combination p' * hq - r ^ 2 * hp
  · simp only
    apply Int.eq_of_mul_eq_mul_left hr
    linear_combination -hc

/-! ## Reduced triples and fractions -/

theorem red_dvdP {t : Tr800} (hc : Cop800 t.a t.d) {M N : ℤ} (e : t.a * M = N * t.d ^ 2) :
    t.a ∣ N := by
  have hc : Cop800 t.a (t.d ^ 2) := cop_pow800 hc 2
  exact cop_dvd800 hc ⟨M, by linear_combination -e⟩

/-- **If `x = N/M` then `|a| ≤ |N|` and `d² ≤ M`.** -/
theorem red_leP {t : Tr800} (hc : Cop800 t.a t.d) (hd : t.d ≠ 0) {M N : ℤ} (hM : 0 < M)
    (e : t.a * M = N * t.d ^ 2) :
    t.a.natAbs ≤ N.natAbs ∧ t.d.natAbs ^ 2 ≤ M.natAbs := by
  have hc : Cop800 (t.d ^ 2) t.a := cop_symm800 (cop_pow800 hc 2)
  obtain ⟨k, hk⟩ : t.d ^ 2 ∣ M := cop_dvd800 hc ⟨N, by linear_combination e⟩
  have hd2 : t.d ^ 2 ≠ 0 := pow_ne_zero800 hd 2
  have hk0 : k ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hk; exact Int.ne_of_gt hM hk
  have hN : N = t.a * k := by
    apply Int.eq_of_mul_eq_mul_left hd2
    linear_combination -e + t.a * hk
  have hkp : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  constructor
  · rw [hN, Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ hkp
  · rw [hk, Int.natAbs_mul, Int.natAbs_pow]; exact Nat.le_mul_of_pos_right _ hkp

/-- A reduced triple whose `x` is a square (in some representation) has `a` a square. -/
theorem red_sqP {t s : Tr800} (hs : s.d ≠ 0) (e : XE800 t s) {r : ℤ}
    (hr : s.a = r ^ 2) : ∃ m : ℤ, t.a = m ^ 2 := by
  unfold XE800 at e
  exact isq800 hs (M := s.d) (N := r * t.d) (by rw [e, hr]; ring)

/-- `b ≠ 0` gives `a ≠ 0`, `a ∓ pd² ≠ 0`. -/
theorem a_neP {p : ℕ} {t : Tr800} (h : OnCp p t) (hb : t.b ≠ 0) :
    t.a ≠ 0 ∧ t.a - (p : ℤ) * t.d ^ 2 ≠ 0 ∧ t.a + (p : ℤ) * t.d ^ 2 ≠ 0 := by
  have e : t.b ^ 2 = t.a * ((t.a - (p : ℤ) * t.d ^ 2) * (t.a + (p : ℤ) * t.d ^ 2)) := by
    rw [h.1]; ring
  have hb2 := pow_ne_zero800 hb 2
  refine ⟨fun h0 => hb2 (by rw [e, h0]; ring), fun h0 => hb2 (by rw [e, h0]; ring),
    fun h0 => hb2 (by rw [e, h0]; ring)⟩

end TDLean.Millennium.BSD.CFp5

/-- info: 'TDLean.Millennium.BSD.CFp5.normP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.normP

/-- info: 'TDLean.Millennium.BSD.CFp5.copP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.copP

/-- info: 'TDLean.Millennium.BSD.CFp5.red_leP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.red_leP

/-- info: 'TDLean.Millennium.BSD.CFp5.pdvd_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.pdvd_mul
