/-
  TDLean.Spectral.QPolyPIT

  ORACLE: spectral-theory/QPolyPIT.v

  WHAT IS PROVED. Both Rocq results, for coefficient lists over `ℚ` (`QPoly`):
  * `factor_theorem_deg`: if `p(a) = 0` and `deg p ≤ m + 1`, then `p(x) = (x − a)·q(x)`
    for every `x`, with `deg q ≤ m`;
  * `poly_roots_eval` (the "polynomial identity theorem", functional form): a polynomial of
    degree `≤ n` vanishing at more than `n` distinct rationals vanishes at every rational.
  "PIT" is the identity theorem by root counting; nothing randomized (Schwartz–Zippel).

  MATHLIB IDENTIFICATIONS (with `QPoly.toPoly : List ℚ → ℚ[X]`). `poly_roots_eval` is
  `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'`; the honest stronger statement
  is that the polynomial itself is `0` in `ℚ[X]` (`poly_roots_toPoly_eq_zero`). The
  root-count form is `QPolyRoot.card_roots_le_qdeg` (at most `deg p` roots).
  `factor_theorem_deg` is `Polynomial.mul_divByMonic_eq_iff_isRoot` with
  `natDegree (p /ₘ (X − a)) = natDegree p − 1` (`Polynomial.natDegree_divByMonic`).

  FINDINGS. Both true as stated, not vacuous. `factor_theorem_deg` also holds for `m + 1`
  replaced by any bound `≥ 1`, and the conclusion of `poly_roots_eval` (vanishing at every
  rational) is equivalent to `toPoly p = 0`, since `ℚ` is infinite.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyRoot

namespace TDLean.Spectral.QPolyPIT

open scoped Polynomial
open Polynomial TDLean.Spectral.QPoly

/-- ORACLE: spectral-theory/QPolyPIT.v : factor_theorem_deg.
    The factor theorem with a degree bound on the quotient. -/
theorem factor_theorem_deg (p : qpoly) (a : ℚ) (m : ℕ) (Ha : qeval p a = 0)
    (Hp : qdegle p (m + 1)) :
    ∃ q : qpoly, (∀ x, qeval p x = (x - a) * qeval q x) ∧ qdegle q m := by
  rw [qdegle_iff] at Hp
  have hroot : (toPoly p).IsRoot a := by rw [IsRoot.def, ← qeval_eq_eval]; exact Ha
  obtain ⟨q, hq⟩ := TDLean.Spectral.QPoly.toPoly_surjective (toPoly p /ₘ (X - C a))
  have hmul := mul_divByMonic_eq_iff_isRoot.mpr hroot
  refine ⟨q, fun x => ?_, ?_⟩
  · rw [qeval_eq_eval, qeval_eq_eval, hq]; conv_lhs => rw [← hmul]
    simp
  · rw [qdegle_iff, hq, natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
    omega

/-- The polynomial identity theorem in `ℚ[X]`: the polynomial itself is zero. -/
theorem poly_roots_toPoly_eq_zero (n : ℕ) (p : qpoly) (H : qdegle p n) (pts : List ℚ)
    (Hnd : pts.Nodup) (Hlen : n < pts.length) (Hpts : ∀ a ∈ pts, qeval p a = 0) :
    toPoly p = 0 := by
  rw [qdegle_iff] at H
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ pts.toFinset
    (fun a ha => by rw [← qeval_eq_eval]; exact Hpts a (List.mem_toFinset.mp ha)) ?_
  rw [List.toFinset_card_of_nodup Hnd]; omega

/-- ORACLE: spectral-theory/QPolyPIT.v : poly_roots_eval.
    Degree `≤ n` and more than `n` distinct roots ⇒ zero at every rational. -/
theorem poly_roots_eval (n : ℕ) (p : qpoly) (H : qdegle p n) (pts : List ℚ)
    (Hnd : pts.Nodup) (Hlen : n < pts.length) (Hpts : ∀ a ∈ pts, qeval p a = 0) (x : ℚ) :
    qeval p x = 0 := by
  rw [qeval_eq_eval, poly_roots_toPoly_eq_zero n p H pts Hnd Hlen Hpts, eval_zero]

/-- Vanishing at every rational is the same as being the zero polynomial. -/
theorem forall_qeval_eq_zero_iff (p : qpoly) : (∀ x, qeval p x = 0) ↔ toPoly p = 0 := by
  constructor
  · intro h
    exact Polynomial.funext fun x => by rw [← qeval_eq_eval, h, eval_zero]
  · intro h x; rw [qeval_eq_eval, h, eval_zero]

end TDLean.Spectral.QPolyPIT
