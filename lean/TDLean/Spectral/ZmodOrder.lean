/-
  TDLean.Spectral.ZmodOrder

  ORACLE: spectral-theory/ZmodOrder.v

  WHAT IS PROVED. With `pw p a k = a^k mod p` and `ord p a` the first `k ∈ [1, p−1]` with
  `pw p a k = 1` (Rocq's `firstsat` search, `0` if none), for a prime `p` and `1 ≤ a ≤ p − 1`:
  `ord` is a period (`ord_period`), positive, at most `p − 1`, least (`ord_least`), divides
  every period (`ord_divides`) and `p − 1` (`ord_div_pm1`, via Fermat), and the powers
  `a^0, …, a^{ord−1}` are distinct mod `p` (`pow_inj_below`). All eighteen Rocq results are
  ported with their names, including the arithmetic of `pw` and the `firstsat` lemmas.

  MATHLIB IDENTIFICATIONS.
  * `pw_eq_one_iff : pw p a k = 1 ↔ (a : ZMod p) ^ k = 1` (`p ≥ 2`).
  * `ord_eq_orderOf : ord p a = orderOf (a : ZMod p)` and, with `ZMod.unitOfCoprime`,
    `ord_eq_orderOf_unit : ord p a = orderOf u` for the unit `u = a` of `(ZMod p)ˣ`.
    So `ord_divides` is `orderOf_dvd_of_pow_eq_one`, `ord_div_pm1` is
    `ZMod.orderOf_dvd_card_sub_one` (Fermat: `ZMod.pow_card_sub_one_eq_one`), and
    `pow_inj_below` is `pow_injOn_Iio_orderOf`.

  FINDINGS. All true as stated, none vacuous. The search-based `ord` is a total function
  (`ord p 0 = 0`); every result about it is, as in Rocq, stated for units `1 ≤ a ≤ p − 1`
  only, where it is `orderOf`. Lean: `[propext, Classical.choice,
  Quot.sound]` or fewer.
-/
import TDLean.Spectral.ZmodPStar
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

namespace TDLean.Spectral.ZmodOrder

open TDLean.Spectral.ZmodPStar

/-! ## Power mod `p` -/

/-- ORACLE: spectral-theory/ZmodOrder.v : pw. -/
def pw (p a k : ℕ) : ℕ := a ^ k % p

/-- ORACLE: spectral-theory/ZmodOrder.v : pow_mod. -/
theorem pow_mod (m b n : ℕ) : b ^ n % m = (b % m) ^ n % m := Nat.pow_mod b n m

/-- ORACLE: spectral-theory/ZmodOrder.v : pw_0. -/
theorem pw_0 (p a : ℕ) (hp : 2 ≤ p) : pw p a 0 = 1 := by
  simp [pw, Nat.mod_eq_of_lt (show 1 < p by omega)]

/-- ORACLE: spectral-theory/ZmodOrder.v : pw_1. -/
theorem pw_1 (p m : ℕ) (hp : 2 ≤ p) : pw p 1 m = 1 := by
  simp [pw, Nat.mod_eq_of_lt (show 1 < p by omega)]

/-- ORACLE: spectral-theory/ZmodOrder.v : pw_add. -/
theorem pw_add (p a i j : ℕ) : pw p a (i + j) = pw p a i * pw p a j % p := by
  simp [pw, pow_add, Nat.mul_mod]

/-- ORACLE: spectral-theory/ZmodOrder.v : pw_mul_exp. -/
theorem pw_mul_exp (p a i j : ℕ) : pw p a (i * j) = pw p (pw p a i) j := by
  simp only [pw, pow_mul]; exact pow_mod p (a ^ i) j

/-- ORACLE: spectral-theory/ZmodOrder.v : not_div_pow. -/
theorem not_div_pow (p a i : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) : ¬ p ∣ a ^ i :=
  fun h => ha (hp.dvd_of_dvd_pow h)

/-- ORACLE: spectral-theory/ZmodOrder.v : pw_pow_ord_mul. -/
theorem pw_pow_ord_mul (p a d m : ℕ) (hp : 2 ≤ p) (hd : pw p a d = 1) : pw p a (d * m) = 1 := by
  rw [pw_mul_exp, hd, pw_1 p m hp]

/-- ORACLE: spectral-theory/ZmodOrder.v : pw_cancel. -/
theorem pw_cancel (p a i j : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) (hij : i ≤ j)
    (heq : pw p a i = pw p a j) : pw p a (j - i) = 1 := by
  have hai := not_div_pow p a i hp ha
  have hc : a ^ i * 1 % p = a ^ i * a ^ (j - i) % p := by
    rw [mul_one, ← pow_add, Nat.add_sub_cancel' hij]; exact heq
  have hcan := cancel_mod p (a ^ i) 1 (a ^ (j - i)) hp hai hc
  rw [Nat.mod_eq_of_lt hp.one_lt] at hcan
  exact hcan.symm

/-- `pw p a k = 1` is `a^k = 1` in `ZMod p`. -/
theorem pw_eq_one_iff (p a k : ℕ) (hp : 2 ≤ p) : pw p a k = 1 ↔ (a : ZMod p) ^ k = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', pw,
    Nat.mod_eq_of_lt (show 1 < p by omega)]

/-! ## The order -/

/-- ORACLE: spectral-theory/ZmodOrder.v : firstsat. -/
def firstsat (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: l => if f x then x else firstsat f l

/-- ORACLE: spectral-theory/ZmodOrder.v : firstsat_sat. -/
theorem firstsat_sat (f : ℕ → Bool) (l : List ℕ) (h : l.any f = true) :
    f (firstsat f l) = true ∧ firstsat f l ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [firstsat]
    cases hx : f x
    · simp only [List.any_cons, hx, Bool.false_or] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by simpa using h1, List.mem_cons_of_mem _ (by simpa using h2)⟩
    · simp [hx]

/-- ORACLE: spectral-theory/ZmodOrder.v : firstsat_min. -/
theorem firstsat_min (f : ℕ → Bool) (s n k : ℕ) (hk : f k = true) (hr : s ≤ k ∧ k < s + n) :
    firstsat f (List.range' s n) ≤ k := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, firstsat]
    split_ifs with hs
    · exact hr.1
    · have : s ≠ k := by rintro rfl; exact absurd hk (by simpa using hs)
      exact ih (s + 1) ⟨by omega, by omega⟩

/-- ORACLE: spectral-theory/ZmodOrder.v : ord. -/
def ord (p a : ℕ) : ℕ := firstsat (fun k => pw p a k == 1) (List.range' 1 (p - 1))

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_facts. -/
theorem ord_facts (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    pw p a (ord p a) = 1 ∧ ord p a ∈ List.range' 1 (p - 1) := by
  have hex : (List.range' 1 (p - 1)).any (fun k => pw p a k == 1) = true := by
    rw [List.any_eq_true]
    refine ⟨p - 1, ?_, ?_⟩
    · rw [List.mem_range'_1]; have := hp.two_le; omega
    · simpa [pw] using fermat p a hp ha.1 ha.2
  obtain ⟨hs, hin⟩ := firstsat_sat _ _ hex
  exact ⟨by simpa using hs, hin⟩

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_period. -/
theorem ord_period (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) : pw p a (ord p a) = 1 :=
  (ord_facts p a hp ha).1

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_pos. -/
theorem ord_pos (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) : 1 ≤ ord p a := by
  have := (ord_facts p a hp ha).2; rw [List.mem_range'_1] at this; omega

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_ub. -/
theorem ord_ub (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) : ord p a ≤ p - 1 := by
  have := (ord_facts p a hp ha).2; rw [List.mem_range'_1] at this; omega

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_least. -/
theorem ord_least (p a k : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) (hk1 : 1 ≤ k)
    (hpk : pw p a k = 1) : ord p a ≤ k := by
  rcases le_or_gt k (p - 1) with hle | hgt
  · exact firstsat_min _ 1 (p - 1) k (by simpa using hpk) ⟨hk1, by omega⟩
  · exact (ord_ub p a hp ha).trans hgt.le

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_divides. -/
theorem ord_divides (p a k : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1)
    (hpk : pw p a k = 1) : ord p a ∣ k := by
  have hp2 := hp.two_le
  have hd1 := ord_pos p a hp ha
  have hmod : pw p a (k % ord p a) = 1 := by
    have hstep : pw p a k = pw p a (k % ord p a) := by
      conv_lhs => rw [← Nat.div_add_mod k (ord p a)]
      rw [pw_add, pw_pow_ord_mul p a _ _ hp2 (ord_period p a hp ha), one_mul, pw,
        Nat.mod_mod]
    rw [← hstep, hpk]
  by_contra hnd
  have hne : k % ord p a ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have := ord_least p a _ hp ha (Nat.one_le_iff_ne_zero.mpr hne) hmod
  have := Nat.mod_lt k (show 0 < ord p a by omega)
  omega

/-- ORACLE: spectral-theory/ZmodOrder.v : ord_div_pm1. -/
theorem ord_div_pm1 (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) : ord p a ∣ p - 1 :=
  ord_divides p a _ hp ha (fermat p a hp ha.1 ha.2)

/-- ORACLE: spectral-theory/ZmodOrder.v : pow_inj_below. -/
theorem pow_inj_below (p a i j : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1)
    (hi : i < ord p a) (hj : j < ord p a) (heq : pw p a i = pw p a j) : i = j := by
  have ha' := unit_not_div p a ha.1 ha.2
  rcases le_total i j with hle | hle
  · have h1 := pw_cancel p a i j hp ha' hle heq
    by_contra hne
    have := ord_least p a _ hp ha (by omega) h1
    omega
  · have h1 := pw_cancel p a j i hp ha' hle heq.symm
    by_contra hne
    have := ord_least p a _ hp ha (by omega) h1
    omega

/-! ## `ord` is mathlib's `orderOf` -/

/-- `ord p a = orderOf (a : ZMod p)`. -/
theorem ord_eq_orderOf (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    ord p a = orderOf (a : ZMod p) := by
  have hp2 := hp.two_le
  have hpos := ord_pos p a hp ha
  symm
  rw [orderOf_eq_iff (by omega)]
  refine ⟨(pw_eq_one_iff p a _ hp2).mp (ord_period p a hp ha), fun m hm hm0 h => ?_⟩
  have := ord_least p a m hp ha hm0 ((pw_eq_one_iff p a m hp2).mpr h)
  omega

/-- `ord p a` is the order of `a` in the unit group `(ZMod p)ˣ`. -/
theorem ord_eq_orderOf_unit (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    ord p a = orderOf (ZMod.unitOfCoprime a
      ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (unit_not_div p a ha.1 ha.2))))) := by
  rw [ord_eq_orderOf p a hp ha, ← orderOf_units, ZMod.coe_unitOfCoprime]

/-- `ord_div_pm1` through mathlib: the order divides `p − 1 = |(ZMod p)ˣ|`. -/
theorem ord_div_pm1_via_mathlib (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    ord p a ∣ p - 1 := by
  haveI := Fact.mk hp
  rw [ord_eq_orderOf p a hp ha]
  exact ZMod.orderOf_dvd_card_sub_one (natCast_ne_zero (unit_not_div p a ha.1 ha.2))

end TDLean.Spectral.ZmodOrder
