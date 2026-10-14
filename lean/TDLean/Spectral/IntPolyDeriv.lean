/-
  TDLean.Spectral.IntPolyDeriv

  ORACLE: spectral-theory/IntPolyDeriv.v

  WHAT IS PROVED. The formal derivative on coefficient lists (`IntPoly.poly = List ℤ`):
  `pderiv_aux p k` multiplies the `i`-th coefficient by `k + i`, `pderiv (c :: p) =
  pderiv_aux p 1`. At the level of Horner evaluation: the shift rule for `pderiv_aux`,
  additivity, scaling, the cons rule `(c + X p)' = p + X p'`, the product rule
  `pderiv_mul_eval`, `(X^n)' = n X^(n-1)` (`peval_pderiv_pmonom`) and
  `(X^n - 1)' = n X^(n-1)` (`peval_pderiv_Xn1`). All 10 results are ported (`zofnat_S`
  becomes the cast lemma `Nat.cast_succ`). Rocq's `x ^ Z.of_nat (pred n)` is `x ^ (n - 1)`.

  MATHLIB IDENTIFICATIONS. With `IntPoly.toPoly : List ℤ → ℤ[X]`:
  * `toPoly_pderiv : toPoly (pderiv p) = derivative (toPoly p)` — `pderiv` IS
    `Polynomial.derivative` (via `toPoly_pderiv_aux : toPoly (pderiv_aux p k) =
    k • toPoly p + X * derivative (toPoly p)`).
  * Hence `pderiv_mul_eval` is `Polynomial.derivative_mul` evaluated, and
    `peval_pderiv_Xn1` is `Polynomial.derivative_X_pow` (`peval_pderiv_Xn1_via_mathlib`).

  FINDINGS. All statements are true and correctly stated; nothing vacuous. The Rocq results
  are evaluation-level; since ℤ is infinite this loses nothing (`IntPoly.toPoly_eq_iff`), and
  the polynomial identity `toPoly_pderiv` holds outright. Axioms: Rocq closed; Lean results
  over `List ℤ` and the `Polynomial` bridges report at most `[propext, Classical.choice,
  Quot.sound]` (L1).
-/
import TDLean.Spectral.IntPoly
import Mathlib.Algebra.Polynomial.Derivative

namespace TDLean.Spectral.IntPolyDeriv

open TDLean.Spectral.IntPoly

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_aux. -/
def pderiv_aux : poly → ℕ → poly
  | [], _ => []
  | c :: p', k => ((k : ℤ) * c) :: pderiv_aux p' (k + 1)

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv. -/
def pderiv : poly → poly
  | [] => []
  | _ :: p' => pderiv_aux p' 1

/-- ORACLE: spectral-theory/IntPolyDeriv.v : zofnat_S. -/
theorem zofnat_S (k : ℕ) : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_aux_shift. -/
theorem pderiv_aux_shift (p : poly) (k : ℕ) (x : ℤ) :
    eval (pderiv_aux p (k + 1)) x = eval (pderiv_aux p k) x + eval p x := by
  induction p generalizing k with
  | nil => simp [pderiv_aux, eval]
  | cons c p ih =>
    simp only [pderiv_aux, eval]
    rw [ih (k + 1)]; push_cast; ring

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_aux_add. -/
theorem pderiv_aux_add (p q : poly) (k : ℕ) (x : ℤ) :
    eval (pderiv_aux (padd p q) k) x = eval (pderiv_aux p k) x + eval (pderiv_aux q k) x := by
  induction p generalizing q k with
  | nil => simp [padd, pderiv_aux, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, pderiv_aux, eval]
    | cons b q => simp only [padd, pderiv_aux, eval, ih]; ring

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_aux_scale. -/
theorem pderiv_aux_scale (c : ℤ) (p : poly) (k : ℕ) (x : ℤ) :
    eval (pderiv_aux (pscale c p) k) x = c * eval (pderiv_aux p k) x := by
  induction p generalizing k with
  | nil => simp [pscale, pderiv_aux, eval]
  | cons a p ih =>
    have := ih (k + 1)
    simp only [pscale, List.map_cons, pderiv_aux, eval] at this ⊢
    rw [this]; ring

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_cons_eval. -/
theorem pderiv_cons_eval (c : ℤ) (p' : poly) (x : ℤ) :
    eval (pderiv (c :: p')) x = eval p' x + x * eval (pderiv p') x := by
  cases p' with
  | nil => simp [pderiv, pderiv_aux, eval]
  | cons d p'' =>
    simp only [pderiv, pderiv_aux, eval]
    rw [pderiv_aux_shift p'' 1 x]; push_cast; ring

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_add_eval. -/
theorem pderiv_add_eval (p q : poly) (x : ℤ) :
    eval (pderiv (padd p q)) x = eval (pderiv p) x + eval (pderiv q) x := by
  cases p with
  | nil => simp [padd, pderiv, eval]
  | cons a p =>
    cases q with
    | nil => simp [padd, pderiv, eval]
    | cons b q => exact pderiv_aux_add p q 1 x

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_scale_eval. -/
theorem pderiv_scale_eval (c : ℤ) (p : poly) (x : ℤ) :
    eval (pderiv (pscale c p)) x = c * eval (pderiv p) x := by
  cases p with
  | nil => simp [pscale, pderiv, eval]
  | cons a p => exact pderiv_aux_scale c p 1 x

/-- ORACLE: spectral-theory/IntPolyDeriv.v : pderiv_mul_eval. The product rule. -/
theorem pderiv_mul_eval (p q : poly) (x : ℤ) :
    eval (pderiv (pmul p q)) x = eval (pderiv p) x * eval q x + eval p x * eval (pderiv q) x := by
  induction p with
  | nil => simp [pmul, pderiv, eval]
  | cons c p' ih =>
    rw [pmul, pderiv_add_eval, pderiv_scale_eval, pderiv_cons_eval 0 (pmul p' q) x, eval_mul,
      ih, pderiv_cons_eval c p' x]
    simp only [eval]; ring

/-- ORACLE: spectral-theory/IntPolyDeriv.v : peval_pderiv_pmonom. -/
theorem peval_pderiv_pmonom (n : ℕ) (x : ℤ) :
    eval (pderiv (pmonom n)) x = (n : ℤ) * x ^ (n - 1) := by
  induction n with
  | zero => simp [pmonom, pderiv, pderiv_aux, eval]
  | succ n ih =>
    rw [pmonom, pderiv_cons_eval 0 (pmonom n) x, eval_monom, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring

/-- ORACLE: spectral-theory/IntPolyDeriv.v : peval_pderiv_Xn1. `(X^n - 1)' = n X^(n-1)`. -/
theorem peval_pderiv_Xn1 (n : ℕ) (x : ℤ) :
    eval (pderiv (Xn1 n)) x = (n : ℤ) * x ^ (n - 1) := by
  rw [Xn1, pderiv_add_eval, peval_pderiv_pmonom]
  simp [pconst, pderiv, pderiv_aux, eval]

/-! ## mathlib: `pderiv` is `Polynomial.derivative` -/

section Mathlib
open Polynomial

theorem toPoly_pderiv_aux (p : poly) (k : ℕ) :
    toPoly (pderiv_aux p k) = (k : ℤ[X]) * toPoly p + X * derivative (toPoly p) := by
  induction p generalizing k with
  | nil => simp [pderiv_aux, toPoly]
  | cons c p ih =>
    simp only [pderiv_aux, toPoly, ih, derivative_add, derivative_C, derivative_mul,
      derivative_X]
    push_cast; simp only [C_mul, C_eq_natCast]; ring

/-- `pderiv` IS `Polynomial.derivative`. -/
theorem toPoly_pderiv (p : poly) : toPoly (pderiv p) = derivative (toPoly p) := by
  cases p with
  | nil => simp [pderiv, toPoly]
  | cons c p =>
    simp [pderiv, toPoly, toPoly_pderiv_aux, derivative_mul]

/-- `peval_pderiv_Xn1` re-derived from `Polynomial.derivative_X_pow`. -/
theorem peval_pderiv_Xn1_via_mathlib (n : ℕ) (x : ℤ) :
    IntPoly.eval (pderiv (Xn1 n)) x = (n : ℤ) * x ^ (n - 1) := by
  rw [eval_eq_toPoly, toPoly_pderiv, toPoly_Xn1]
  simp [derivative_X_pow]

/-- `pderiv_mul_eval` re-derived from `Polynomial.derivative_mul`. -/
theorem pderiv_mul_eval_via_mathlib (p q : poly) (x : ℤ) :
    IntPoly.eval (pderiv (pmul p q)) x =
      IntPoly.eval (pderiv p) x * IntPoly.eval q x +
        IntPoly.eval p x * IntPoly.eval (pderiv q) x := by
  simp only [eval_eq_toPoly, toPoly_pderiv, toPoly_pmul, derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul]

end Mathlib

end TDLean.Spectral.IntPolyDeriv
