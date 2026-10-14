/-
  TDLean.Spectral.QPolyRoot

  ORACLE: spectral-theory/QPolyRoot.v

  WHAT IS PROVED. All three Rocq results: `qc_one_neq_zero` (`(1 : ℚ) ≠ 0`),
  `qeval_const_of_degle0` (a coefficient list of degree bound `0` evaluates to its constant
  coefficient) and the factor theorem `factor_theorem`: `p(a) = 0 → ∃ q, p(x) = (x − a) q(x)`
  at every rational `x`.

  MATHLIB IDENTIFICATIONS (with `QPoly.toPoly : List ℚ → ℚ[X]`).
  * `qeval p a = 0 ↔ (toPoly p).IsRoot a` (`isRoot_toPoly_iff`), and the factor theorem is
    `Polynomial.dvd_iff_isRoot`: `factor_theorem_iff : qeval p a = 0 ↔ X − C a ∣ toPoly p`.
    The Lean proof of `factor_theorem` goes through it (Rocq divides by `X − a` with
    `QPolyDiv.qdivmod`, which is mathlib's `/ₘ` by `QPolyDiv.qdivmod_eq_divmod`).
  * Roots: `mem_roots_toPoly_iff`: `a ∈ (toPoly p).roots ↔ toPoly p ≠ 0 ∧ qeval p a = 0`
    (`Polynomial.mem_roots'`). The step the Rocq header announces next — a nonzero
    polynomial has finitely many roots — is mathlib's `Polynomial.card_roots'`:
    `card_roots_le_qdeg`, at most `qdeg p` of them.
  * `qeval_const_of_degle0` is `Polynomial.eq_C_of_natDegree_le_zero`.

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice,
  Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.QPolyGcd
import Mathlib.Algebra.Polynomial.Roots

namespace TDLean.Spectral.QPolyRoot

open scoped Polynomial
open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyDeg TDLean.Spectral.QPolyGcd

/-- ORACLE: spectral-theory/QPolyRoot.v : qc_one_neq_zero. -/
theorem qc_one_neq_zero : (1 : ℚ) ≠ 0 := one_ne_zero

/-- ORACLE: spectral-theory/QPolyRoot.v : qeval_const_of_degle0. -/
theorem qeval_const_of_degle0 (p : qpoly) (h : qdegle p 0) (x : ℚ) :
    qeval p x = qcoeff p 0 := by
  rw [qdegle_iff] at h
  rw [qeval_eq_eval, qcoeff_eq_coeff, eq_C_of_natDegree_le_zero h, eval_C, coeff_C_zero]

/-- A rational root of the list is a root of `toPoly p`. -/
theorem isRoot_toPoly_iff (p : qpoly) (a : ℚ) : qeval p a = 0 ↔ (toPoly p).IsRoot a := by
  rw [IsRoot.def, qeval_eq_eval]

/-- The factor theorem in `ℚ[X]` (mathlib's `Polynomial.dvd_iff_isRoot`). -/
theorem factor_theorem_iff (p : qpoly) (a : ℚ) : qeval p a = 0 ↔ X - C a ∣ toPoly p := by
  rw [isRoot_toPoly_iff, dvd_iff_isRoot]

/-- ORACLE: spectral-theory/QPolyRoot.v : factor_theorem.
    `p(a) = 0 → ∃ q, ∀ x, p(x) = (x − a) q(x)`. -/
theorem factor_theorem (p : qpoly) (a : ℚ) (ha : qeval p a = 0) :
    ∃ q : qpoly, ∀ x, qeval p x = (x - a) * qeval q x := by
  obtain ⟨s, hs⟩ := (factor_theorem_iff p a).1 ha
  obtain ⟨q, rfl⟩ := toPoly_surjective s
  exact ⟨q, fun x => by rw [qeval_eq_eval, qeval_eq_eval, hs]; simp⟩

/-- Roots of `toPoly p` (mathlib's `Polynomial.roots`) are the rational zeros of `qeval p`,
    for `toPoly p ≠ 0`. -/
theorem mem_roots_toPoly_iff (p : qpoly) (a : ℚ) :
    a ∈ (toPoly p).roots ↔ toPoly p ≠ 0 ∧ qeval p a = 0 := by
  rw [mem_roots', isRoot_toPoly_iff]

/-- Finitely many roots: at most `qdeg p` (`Polynomial.card_roots'`). -/
theorem card_roots_le_qdeg (p : qpoly) : Multiset.card (toPoly p).roots ≤ qdeg p := by
  rw [qdeg_eq_natDegree]; exact card_roots' _

end TDLean.Spectral.QPolyRoot
