/-
  TDLean.Spectral.QPolyTransfer

  ORACLE: spectral-theory/QPolyTransfer.v

  WHAT IS PROVED. Transfer of integer-polynomial identities to `ℚ[X]` on the coefficient lists
  of `QPoly`/`IntPoly`. All 8 Rocq results ported:
  * `qeval_ext_Z`: two rational polynomials agreeing at every integer agree at every rational;
  * `Z2Qc_pow`, `Z2Qc_sub1`, `Z2Qc_Xn1val`: the cast `ℤ → ℚ` commutes with powers and `− 1`;
  * `pdivides_emb`: integer divisibility transfers through `emb`;
  * `qXn1_dvd`: `i ∣ j → X^i − 1 ∣ X^j − 1` in `ℚ[X]`;
  * `qxn1_bezout`: `u·(X^i − 1) + v·(X^j − 1) = X^{gcd i j} − 1` over `ℚ`;
  * `qdiv_gcd`: a common divisor of `X^i − 1`, `X^j − 1` divides `X^{gcd i j} − 1`.

  TRANSCRIPTION. Rocq `a ^ Z.of_nat i` (integer exponent) is Lean's `a ^ i` (`i : ℕ`).
  `qdivides`/`pdivides` are the evaluation-level divisibilities of `QPolyGcd`/`IntPoly`.

  MATHLIB IDENTIFICATIONS (with `QPoly.toPoly`, `IntPoly.toPoly`).
  * `qeval_ext_Z` is `Polynomial.eq_of_infinite_eval_eq` (ℤ is infinite in ℚ):
    `toPoly_eq_of_eval_int` gives `toPoly p = toPoly q`.
  * `Z2Qc_pow` is `Int.cast_pow`.
  * `pdivides_emb` is `Polynomial.map_dvd` for `Int.castRingHom ℚ` (`pdivides_emb_mathlib`).
  * `qXn1_dvd` is `pow_sub_one_dvd_pow_sub_one`-type divisibility in ℚ[X]
    (`qXn1_dvd_mathlib`, via `Xn1Bezout.sub_one_dvd_pow_sub_one`).
  * `qxn1_bezout` is `Xn1Bezout.bezout_comm` at `R = ℚ[X]`, `x = X` (`qxn1_bezout_poly`);
    `qdiv_gcd` is one direction of `Xn1Gcd.dvd_pow_sub_one_gcd_iff` (`qdiv_gcd_iff`, which
    is an `↔` in `ℚ[X]`).

  FINDINGS. All 8 true as stated, none vacuous. Rocq axiom-free; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyEmbed
import TDLean.Spectral.QPolyGcd
import TDLean.Spectral.QPolyPIT
import TDLean.Spectral.QPolyCoeffPIT
import TDLean.Spectral.Xn1Bezout
import TDLean.Spectral.Xn1Gcd

namespace TDLean.Spectral.QPolyTransfer

open Polynomial
open TDLean.Spectral.QPoly (qpoly qeval qadd qmul qXn1 qeval_eq_eval qeval_add qeval_mul
  qeval_Xn1 toPoly_qXn1)
open TDLean.Spectral.IntPoly (poly pdivides Xn1)
open TDLean.Spectral.QPolyEmbed (Z2Qc emb qeval_emb emb_Xn1 Z2Qc_mul Z2Qc_add toPoly_emb)
open TDLean.Spectral.QPolyGcd (qdivides qdivides_iff_dvd)

/-- Agreement at every integer forces equality in `ℚ[X]` (`eq_of_infinite_eval_eq`). -/
theorem toPoly_eq_of_eval_int (p q : qpoly) (H : ∀ a : ℤ, qeval p (Z2Qc a) = qeval q (Z2Qc a)) :
    QPoly.toPoly p = QPoly.toPoly q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ)))
  rintro _ ⟨a, rfl⟩
  simp only [Set.mem_setOf_eq, ← qeval_eq_eval]
  exact H a

/-- ORACLE: spectral-theory/QPolyTransfer.v : qeval_ext_Z.
Two rational polynomials agreeing at every integer agree at every rational. -/
theorem qeval_ext_Z (p q : qpoly) (H : ∀ a : ℤ, qeval p (Z2Qc a) = qeval q (Z2Qc a))
    (x : ℚ) : qeval p x = qeval q x := by
  rw [qeval_eq_eval, qeval_eq_eval, toPoly_eq_of_eval_int p q H]

/-- ORACLE: spectral-theory/QPolyTransfer.v : Z2Qc_pow. (`Int.cast_pow`.) -/
theorem Z2Qc_pow (a : ℤ) (i : ℕ) : Z2Qc (a ^ i) = Z2Qc a ^ i := Int.cast_pow a i

/-- ORACLE: spectral-theory/QPolyTransfer.v : Z2Qc_sub1. -/
theorem Z2Qc_sub1 (y : ℤ) : Z2Qc (y - 1) = Z2Qc y - 1 := by simp [Z2Qc]

/-- ORACLE: spectral-theory/QPolyTransfer.v : Z2Qc_Xn1val. -/
theorem Z2Qc_Xn1val (a : ℤ) (i : ℕ) : Z2Qc (a ^ i - 1) = Z2Qc a ^ i - 1 := by
  rw [Z2Qc_sub1, Z2Qc_pow]

/-- ORACLE: spectral-theory/QPolyTransfer.v : pdivides_emb.
Integer (evaluation-level) divisibility transfers to rational divisibility through `emb`. -/
theorem pdivides_emb (p q : poly) (h : pdivides p q) : qdivides (emb p) (emb q) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨emb r, fun x => ?_⟩
  rw [← qeval_mul]
  refine qeval_ext_Z _ _ (fun a => ?_) x
  rw [qeval_emb, qeval_mul, qeval_emb, qeval_emb, ← Z2Qc_mul, hr a]

/-- `pdivides_emb` in mathlib: `Polynomial.map_dvd` for `ℤ → ℚ`. -/
theorem pdivides_emb_mathlib (p q : poly) (h : IntPoly.toPoly p ∣ IntPoly.toPoly q) :
    QPoly.toPoly (emb p) ∣ QPoly.toPoly (emb q) := by
  rw [toPoly_emb, toPoly_emb]; exact Polynomial.map_dvd _ h

/-- ORACLE: spectral-theory/QPolyTransfer.v : qXn1_dvd.
`i ∣ j → X^i − 1 ∣ X^j − 1` in `ℚ[X]` (evaluation-level). -/
theorem qXn1_dvd (i j : ℕ) (h : i ∣ j) : qdivides (qXn1 i) (qXn1 j) := by
  rw [← emb_Xn1, ← emb_Xn1]
  exact pdivides_emb _ _ (IntPoly.Xn1_dvd i j h)

/-- `qXn1_dvd` in `ℚ[X]`. -/
theorem qXn1_dvd_mathlib (i j : ℕ) (h : i ∣ j) : (X ^ i - 1 : ℚ[X]) ∣ X ^ j - 1 :=
  Xn1Bezout.sub_one_dvd_pow_sub_one X h

/-- ORACLE: spectral-theory/QPolyTransfer.v : qxn1_bezout.
Bézout for `X^i − 1`, `X^j − 1` over `ℚ`. -/
theorem qxn1_bezout (i j : ℕ) : ∃ u v : qpoly, ∀ x : ℚ,
    qeval u x * (x ^ i - 1) + qeval v x * (x ^ j - 1) = x ^ Nat.gcd i j - 1 := by
  obtain ⟨u, v, huv⟩ := Xn1Bezout.xn1_bezout i j
  refine ⟨emb u, emb v, fun x => ?_⟩
  have key : qeval (qadd (qmul (emb u) (qXn1 i)) (qmul (emb v) (qXn1 j))) x
      = qeval (qXn1 (Nat.gcd i j)) x := by
    refine qeval_ext_Z _ _ (fun a => ?_) x
    rw [qeval_add, qeval_mul, qeval_mul, qeval_emb, qeval_emb, qeval_Xn1, qeval_Xn1,
      qeval_Xn1, ← Z2Qc_Xn1val, ← Z2Qc_Xn1val, ← Z2Qc_Xn1val, ← Z2Qc_mul, ← Z2Qc_mul,
      ← Z2Qc_add, huv a]
  rw [qeval_add, qeval_mul, qeval_mul, qeval_Xn1, qeval_Xn1, qeval_Xn1] at key
  exact key

/-- `qxn1_bezout` as a polynomial identity in `ℚ[X]` (`Xn1Bezout.bezout_comm`). -/
theorem qxn1_bezout_poly (i j : ℕ) : ∃ u v : ℚ[X],
    u * (X ^ i - 1) + v * (X ^ j - 1) = X ^ Nat.gcd i j - 1 :=
  Xn1Bezout.bezout_comm X i j

/-- ORACLE: spectral-theory/QPolyTransfer.v : qdiv_gcd.
A common divisor of `X^i − 1` and `X^j − 1` divides `X^{gcd i j} − 1`. -/
theorem qdiv_gcd (g : qpoly) (i j : ℕ) (hi : qdivides g (qXn1 i)) (hj : qdivides g (qXn1 j)) :
    qdivides g (qXn1 (Nat.gcd i j)) := by
  obtain ⟨ri, hri⟩ := hi
  obtain ⟨rj, hrj⟩ := hj
  obtain ⟨u, v, huv⟩ := qxn1_bezout i j
  refine ⟨qadd (qmul u ri) (qmul v rj), fun x => ?_⟩
  have h1 := hri x; have h2 := hrj x
  rw [qeval_Xn1] at h1 h2
  rw [qeval_Xn1, qeval_add, qeval_mul, qeval_mul, ← huv x, h1, h2]; ring

/-- `qdiv_gcd` in `ℚ[X]`, with its converse: the common divisors of `X^i − 1`, `X^j − 1` are
exactly the divisors of `X^{gcd i j} − 1` (`Xn1Gcd.dvd_pow_sub_one_gcd_iff`). -/
theorem qdiv_gcd_iff (g : qpoly) (i j : ℕ) :
    (qdivides g (qXn1 i) ∧ qdivides g (qXn1 j)) ↔ qdivides g (qXn1 (Nat.gcd i j)) := by
  simp only [qdivides_iff_dvd, toPoly_qXn1]
  exact Xn1Gcd.dvd_pow_sub_one_gcd_iff X _ i j

end TDLean.Spectral.QPolyTransfer
