/-
  TDLean.Spectral.Xn1Gcd

  ORACLE: spectral-theory/Xn1Gcd.v

  WHAT IS PROVED. The single Rocq result `pdiv_gcd`: a common divisor `g` of `X^a − 1` and
  `X^b − 1` (Rocq's `pdivides`, a cofactor at every integer point, on integer coefficient
  lists) divides `X^{gcd(a,b)} − 1`. Proof as in Rocq, from `Xn1Bezout.xn1_bezout`.

  MATHLIB IDENTIFICATIONS.
  * `pdiv_gcd_poly`: the same in `ℤ[X]` (`IntPoly.pdivides_iff_dvd`).
  * `dvd_pow_sub_one_gcd_iff`: in every commutative ring, `g ∣ x^a − 1 ∧ g ∣ x^b − 1 ↔
    g ∣ x^{gcd a b} − 1` (`Xn1Bezout.span_pow_sub_one`, `Ideal.span_singleton_le_iff_mem`);
    so `X^{gcd} − 1` is a greatest common divisor of `X^a − 1`, `X^b − 1` in `ℤ[X]` — the
    converse direction Rocq does not state.
  * Evaluated at integers / naturals: `Xn1Bezout.int_gcd_pow_sub_one` and mathlib's
    `Nat.pow_sub_one_gcd_pow_sub_one` (`nat_gcd_pow_sub_one`, restated).

  FINDINGS. True as stated; not vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`
  or fewer (Rocq: closed).
-/
import TDLean.Spectral.Xn1Bezout

namespace TDLean.Spectral.Xn1Gcd

open TDLean.Spectral.IntPoly TDLean.Spectral.PolyDiv TDLean.Spectral.Xn1Bezout

/-- ORACLE: spectral-theory/Xn1Gcd.v : pdiv_gcd.
    A common divisor of `X^a − 1` and `X^b − 1` divides `X^{gcd(a,b)} − 1`. -/
theorem pdiv_gcd (g : poly) (a b : ℕ) (ha : pdivides g (Xn1 a)) (hb : pdivides g (Xn1 b)) :
    pdivides g (Xn1 (Nat.gcd a b)) := by
  obtain ⟨ra, hra⟩ := ha
  obtain ⟨rb, hrb⟩ := hb
  obtain ⟨u, v, huv⟩ := xn1_bezout a b
  refine ⟨padd (pmul u ra) (pmul v rb), fun x => ?_⟩
  have h1 := hra x
  have h2 := hrb x
  rw [eval_Xn1] at h1 h2
  rw [eval_Xn1, eval_add, eval_mul, eval_mul, ← huv, h1, h2]
  ring

/-- In any commutative ring: dividing both `x^a − 1` and `x^b − 1` is dividing
    `x^{gcd a b} − 1`. -/
theorem dvd_pow_sub_one_gcd_iff {R : Type*} [CommRing R] (x g : R) (a b : ℕ) :
    (g ∣ x ^ a - 1 ∧ g ∣ x ^ b - 1) ↔ g ∣ x ^ Nat.gcd a b - 1 := by
  constructor
  · rintro ⟨ha, hb⟩
    have hmem : x ^ Nat.gcd a b - 1 ∈ Ideal.span {x ^ a - 1, x ^ b - 1} := by
      rw [span_pow_sub_one]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨u, v, huv⟩ := hmem
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  · intro h
    exact ⟨h.trans (sub_one_dvd_pow_sub_one x (Nat.gcd_dvd_left a b)),
      h.trans (sub_one_dvd_pow_sub_one x (Nat.gcd_dvd_right a b))⟩

/-- `pdiv_gcd` in `ℤ[X]`. -/
theorem pdiv_gcd_poly (g : Polynomial ℤ) (a b : ℕ) (ha : g ∣ Polynomial.X ^ a - 1)
    (hb : g ∣ Polynomial.X ^ b - 1) : g ∣ Polynomial.X ^ Nat.gcd a b - 1 :=
  (dvd_pow_sub_one_gcd_iff _ g a b).1 ⟨ha, hb⟩

/-- Rocq's `pdivides` form of the iff: `pdiv_gcd` and its converse. -/
theorem pdivides_Xn1_gcd_iff (g : poly) (a b : ℕ) :
    (pdivides g (Xn1 a) ∧ pdivides g (Xn1 b)) ↔ pdivides g (Xn1 (Nat.gcd a b)) := by
  simp only [pdivides_iff_dvd, toPoly_Xn1]
  exact dvd_pow_sub_one_gcd_iff _ _ a b

/-- mathlib's `Nat.pow_sub_one_gcd_pow_sub_one`: `gcd(x^a − 1, x^b − 1) = x^{gcd a b} − 1`. -/
theorem nat_gcd_pow_sub_one (x a b : ℕ) :
    Nat.gcd (x ^ a - 1) (x ^ b - 1) = x ^ Nat.gcd a b - 1 :=
  Nat.pow_sub_one_gcd_pow_sub_one x a b

end TDLean.Spectral.Xn1Gcd
