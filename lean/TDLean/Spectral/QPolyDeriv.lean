/-
  TDLean.Spectral.QPolyDeriv

  ORACLE: spectral-theory/QPolyDeriv.v

  WHAT IS PROVED. The formal derivative on coefficient lists over ℚ (`QPoly.qpoly = List ℚ`):
  `qderiv_aux p k` multiplies the `i`-th coefficient by `k + i`, `qderiv (c :: p) =
  qderiv_aux p 1`. At the level of Horner evaluation: the shift rule, additivity, scaling,
  the cons rule `(c + X p)' = p + X p'`, the product rule `qderiv_mul_eval`; on coefficients
  `qcoeff (qderiv p) i = (i + 1)·qcoeff p (i + 1)` (`qcoeff_qderiv`); lists with equal
  coefficients evaluate equally and conversely (`qcoeff_ext_eval`, `qeval_ext_coeff`), so
  `qderiv` respects functional equality (`qderiv_resp_eval`); `(X^n)' = (X^n − 1)' = n X^{n−1}`
  (`qeval_qderiv_qmonom`, `qeval_qderiv_Xn1`). Arithmetic helpers `Q2Qc_plus`, `qnat_1`,
  `qnat_S`. All 17 Rocq results and the definitions `qderiv_aux`, `qderiv` are ported.

  TRANSCRIPTION. Rocq's `Qc` (canonical rationals) is Lean's `ℚ`; Rocq `Q2Qc` (reduce a
  fraction) is `Rat.divInt`, so `Q2Qc_plus` (reduce-then-add = add-then-reduce) is
  `Rat.divInt_add_divInt` with Rocq's unreduced `Qplus` formula. `qnat k = (k : ℚ)`
  (`QPolyCoeffPIT.qnat`). Rocq `x ^ Nat.pred n` is `x ^ (n - 1)`.

  MATHLIB IDENTIFICATIONS. With `QPoly.toPoly : List ℚ → ℚ[X]`:
  * `toPoly_qderiv : toPoly (qderiv p) = derivative (toPoly p)` — `qderiv` IS
    `Polynomial.derivative` (as `IntPolyDeriv.toPoly_pderiv` over ℤ).
  * `qderiv_mul_eval` is `Polynomial.derivative_mul` evaluated, `qeval_qderiv_Xn1` is
    `Polynomial.derivative_X_pow` (`qderiv_mul_eval_via_mathlib`, `qeval_qderiv_Xn1_via_mathlib`);
    `qcoeff_qderiv` is `Polynomial.coeff_derivative`; `qeval_ext_coeff` is `Polynomial.funext`.

  FINDINGS. All true as stated, none vacuous. The header says "together with the ℚ[X] gcd this
  gives squarefreeness of `X^n − 1`"; the file does not prove that. Beyond Rocq:
  `squarefree_Xn1` (`Squarefree (X^n − 1 : ℚ[X])` for `n ≥ 1`, from `IsCoprime` with the
  derivative, mathlib `Polynomial.separable_X_pow_sub_C`). Rocq axiom-free; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyGcd
import TDLean.Spectral.QPolyCoeffPIT
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable

namespace TDLean.Spectral.QPolyDeriv

open scoped Polynomial
open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyDeg TDLean.Spectral.QPolyGcd
  TDLean.Spectral.QPolyCoeffPIT

/-! ## Rational arithmetic on `qnat` -/

/-- ORACLE: spectral-theory/QPolyDeriv.v : Q2Qc_plus.
Rocq `Q2Qc a + Q2Qc b = Q2Qc (a + b)`: reducing the fractions `n₁/d₁`, `n₂/d₂` and adding
equals reducing the unreduced sum `(n₁d₂ + n₂d₁)/(d₁d₂)` (`Rat.divInt_add_divInt`). -/
theorem Q2Qc_plus (n₁ n₂ d₁ d₂ : ℤ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    Rat.divInt n₁ d₁ + Rat.divInt n₂ d₂ = Rat.divInt (n₁ * d₂ + n₂ * d₁) (d₁ * d₂) :=
  Rat.divInt_add_divInt n₁ n₂ h₁ h₂

/-- ORACLE: spectral-theory/QPolyDeriv.v : qnat_1. -/
theorem qnat_1 : qnat 1 = 1 := Nat.cast_one

/-- ORACLE: spectral-theory/QPolyDeriv.v : qnat_S. -/
theorem qnat_S (k : ℕ) : qnat (k + 1) = qnat k + 1 := Nat.cast_succ k

/-! ## The derivative -/

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_aux. -/
def qderiv_aux : qpoly → ℕ → qpoly
  | [], _ => []
  | c :: p', k => (qnat k * c) :: qderiv_aux p' (k + 1)

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv. -/
def qderiv : qpoly → qpoly
  | [] => []
  | _ :: p' => qderiv_aux p' 1

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_aux_shift. -/
theorem qderiv_aux_shift (p : qpoly) (k : ℕ) (x : ℚ) :
    qeval (qderiv_aux p (k + 1)) x = qeval (qderiv_aux p k) x + qeval p x := by
  induction p generalizing k with
  | nil => simp [qderiv_aux, qeval]
  | cons c p ih =>
    simp only [qderiv_aux, qeval]
    rw [ih (k + 1), qnat_S]; ring

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_aux_add. -/
theorem qderiv_aux_add (p q : qpoly) (k : ℕ) (x : ℚ) :
    qeval (qderiv_aux (qadd p q) k) x = qeval (qderiv_aux p k) x + qeval (qderiv_aux q k) x := by
  induction p generalizing q k with
  | nil => simp [qadd, qderiv_aux, qeval]
  | cons a p ih =>
    cases q with
    | nil => simp [qadd, qderiv_aux, qeval]
    | cons b q => simp only [qadd, qderiv_aux, qeval, ih]; ring

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_aux_scale. -/
theorem qderiv_aux_scale (c : ℚ) (p : qpoly) (k : ℕ) (x : ℚ) :
    qeval (qderiv_aux (qscale c p) k) x = c * qeval (qderiv_aux p k) x := by
  induction p generalizing k with
  | nil => simp [qscale, qderiv_aux, qeval]
  | cons a p ih =>
    have := ih (k + 1)
    simp only [qscale, List.map_cons, qderiv_aux, qeval] at this ⊢
    rw [this]; ring

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_cons_eval. -/
theorem qderiv_cons_eval (c : ℚ) (p' : qpoly) (x : ℚ) :
    qeval (qderiv (c :: p')) x = qeval p' x + x * qeval (qderiv p') x := by
  cases p' with
  | nil => simp [qderiv, qderiv_aux, qeval]
  | cons d p'' =>
    simp only [qderiv, qderiv_aux, qeval]
    rw [qderiv_aux_shift p'' 1 x, qnat_1]; ring

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_add_eval. -/
theorem qderiv_add_eval (p q : qpoly) (x : ℚ) :
    qeval (qderiv (qadd p q)) x = qeval (qderiv p) x + qeval (qderiv q) x := by
  cases p with
  | nil => simp [qadd, qderiv, qeval]
  | cons a p =>
    cases q with
    | nil => simp [qadd, qderiv, qeval]
    | cons b q => exact qderiv_aux_add p q 1 x

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_scale_eval. -/
theorem qderiv_scale_eval (c : ℚ) (p : qpoly) (x : ℚ) :
    qeval (qderiv (qscale c p)) x = c * qeval (qderiv p) x := by
  cases p with
  | nil => simp [qscale, qderiv, qeval]
  | cons a p => exact qderiv_aux_scale c p 1 x

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_mul_eval. The product rule. -/
theorem qderiv_mul_eval (p q : qpoly) (x : ℚ) :
    qeval (qderiv (qmul p q)) x =
      qeval (qderiv p) x * qeval q x + qeval p x * qeval (qderiv q) x := by
  induction p with
  | nil => simp [qmul, qderiv, qeval]
  | cons c p' ih =>
    rw [qmul, qderiv_add_eval, qderiv_scale_eval, qderiv_cons_eval 0 (qmul p' q) x, qeval_mul,
      ih, qderiv_cons_eval c p' x]
    simp only [qeval]; ring

/-! ## Coefficients and functional equality -/

/-- ORACLE: spectral-theory/QPolyDeriv.v : qcoeff_qderiv_aux. -/
theorem qcoeff_qderiv_aux (p : qpoly) (k i : ℕ) :
    qcoeff (qderiv_aux p k) i = qnat (k + i) * qcoeff p i := by
  induction p generalizing k i with
  | nil => simp [qderiv_aux, qcoeff]
  | cons c p ih =>
    cases i with
    | zero => simp [qderiv_aux, qcoeff]
    | succ i =>
      have := ih (k + 1) i
      simp only [qcoeff, qderiv_aux, List.getD_cons_succ] at this ⊢
      rw [this, show k + 1 + i = k + (i + 1) by omega]

/-- ORACLE: spectral-theory/QPolyDeriv.v : qcoeff_qderiv. -/
theorem qcoeff_qderiv (p : qpoly) (i : ℕ) :
    qcoeff (qderiv p) i = qnat (i + 1) * qcoeff p (i + 1) := by
  cases p with
  | nil => simp [qderiv, qcoeff]
  | cons c p =>
    change qcoeff (qderiv_aux p 1) i = qnat (i + 1) * qcoeff p i
    rw [qcoeff_qderiv_aux, Nat.add_comm 1 i]

/-- ORACLE: spectral-theory/QPolyDeriv.v : qcoeff_ext_eval. -/
theorem qcoeff_ext_eval (p q : qpoly) (h : ∀ i, qcoeff p i = qcoeff q i) (x : ℚ) :
    qeval p x = qeval q x := by
  have : toPoly p = toPoly q := Polynomial.ext fun i => by
    rw [← qcoeff_eq_coeff, ← qcoeff_eq_coeff, h]
  rw [qeval_eq_eval, qeval_eq_eval, this]

/-- ORACLE: spectral-theory/QPolyDeriv.v : qeval_ext_coeff. -/
theorem qeval_ext_coeff (p q : qpoly) (h : ∀ x, qeval p x = qeval q x) (i : ℕ) :
    qcoeff p i = qcoeff q i := by
  have h0 := toPoly_eq_zero_of_forall_eval (qsub p q) fun x => by rw [qeval_sub, h, sub_self]
  rw [toPoly_qsub, sub_eq_zero] at h0
  rw [qcoeff_eq_coeff, qcoeff_eq_coeff, h0]

/-- ORACLE: spectral-theory/QPolyDeriv.v : qderiv_resp_eval. -/
theorem qderiv_resp_eval (p q : qpoly) (h : ∀ x, qeval p x = qeval q x) (x : ℚ) :
    qeval (qderiv p) x = qeval (qderiv q) x :=
  qcoeff_ext_eval _ _ (fun i => by rw [qcoeff_qderiv, qcoeff_qderiv, qeval_ext_coeff p q h]) x

/-! ## The derivative of `X^n − 1` -/

/-- ORACLE: spectral-theory/QPolyDeriv.v : qeval_qderiv_qmonom. -/
theorem qeval_qderiv_qmonom (n : ℕ) (x : ℚ) :
    qeval (qderiv (qmonom n)) x = qnat n * x ^ (n - 1) := by
  induction n with
  | zero => simp [qmonom, qderiv, qderiv_aux, qeval, qnat]
  | succ n ih =>
    rw [qmonom, qderiv_cons_eval 0 (qmonom n) x, qeval_monom, ih, qnat_S]
    cases n with
    | zero => simp [qnat]
    | succ m => simp only [Nat.add_sub_cancel, qnat]; push_cast; ring

/-- ORACLE: spectral-theory/QPolyDeriv.v : qeval_qderiv_Xn1. `(X^n − 1)' = n X^{n−1}`. -/
theorem qeval_qderiv_Xn1 (n : ℕ) (x : ℚ) :
    qeval (qderiv (qXn1 n)) x = qnat n * x ^ (n - 1) := by
  rw [qXn1, qderiv_add_eval, qeval_qderiv_qmonom]
  simp [qconst, qderiv, qderiv_aux, qeval]

/-! ## mathlib: `qderiv` is `Polynomial.derivative` -/

theorem toPoly_qderiv_aux (p : qpoly) (k : ℕ) :
    toPoly (qderiv_aux p k) = (k : ℚ[X]) * toPoly p + X * derivative (toPoly p) := by
  induction p generalizing k with
  | nil => simp [qderiv_aux, toPoly]
  | cons c p ih =>
    simp only [qderiv_aux, toPoly, ih, derivative_add, derivative_C, derivative_mul,
      derivative_X, qnat]
    push_cast; simp only [C_mul, C_eq_natCast]; ring

/-- `qderiv` IS `Polynomial.derivative`. -/
theorem toPoly_qderiv (p : qpoly) : toPoly (qderiv p) = derivative (toPoly p) := by
  cases p with
  | nil => simp [qderiv, toPoly]
  | cons c p => simp [qderiv, toPoly, toPoly_qderiv_aux, derivative_mul]

/-- `qderiv_mul_eval` re-derived from `Polynomial.derivative_mul`. -/
theorem qderiv_mul_eval_via_mathlib (p q : qpoly) (x : ℚ) :
    qeval (qderiv (qmul p q)) x =
      qeval (qderiv p) x * qeval q x + qeval p x * qeval (qderiv q) x := by
  simp only [qeval_eq_eval, toPoly_qderiv, toPoly_qmul, derivative_mul, eval_add, eval_mul]

/-- `qeval_qderiv_Xn1` re-derived from `Polynomial.derivative_X_pow`. -/
theorem qeval_qderiv_Xn1_via_mathlib (n : ℕ) (x : ℚ) :
    qeval (qderiv (qXn1 n)) x = (n : ℚ) * x ^ (n - 1) := by
  rw [qeval_eq_eval, toPoly_qderiv, toPoly_qXn1]
  simp [derivative_X_pow]

/-- Beyond Rocq (the header's stated payoff): `X^n − 1` is squarefree in `ℚ[X]` for `n ≥ 1`. -/
theorem squarefree_Xn1 (n : ℕ) (hn : 1 ≤ n) : Squarefree (toPoly (qXn1 n)) := by
  rw [toPoly_qXn1]
  have h := separable_X_pow_sub_C (F := ℚ) (n := n) 1
    (by exact_mod_cast (show n ≠ 0 by omega)) one_ne_zero
  rw [C_1] at h
  exact h.squarefree

end TDLean.Spectral.QPolyDeriv
