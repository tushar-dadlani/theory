/-
  TDLean.Spectral.QPoly

  ORACLE: spectral-theory/QPoly.v

  What is proved. Polynomials over ℚ as coefficient lists (`List ℚ`, low degree first; Coq
  uses `list Qc`, canonical rationals, which is what Lean's `ℚ` is), with Horner evaluation
  `qeval`, `qadd`, `qscale`, `qmul`, `qneg`, `qsub`, `qconst`, `qmonom`, `qXn1 n = X^n − 1`,
  `qshiftk`, `qcoeff`, `qdegle`, `qmonic`. All 16 Coq lemmas are transcribed: evaluation is
  a ring homomorphism (`qeval_add`, `qeval_mul`, …), and coefficients behave as expected
  (`qcoeff_add`, `qcoeff_shiftk`, …).

  Mathlib identification. `toPoly : List ℚ → ℚ[X]`, `[c₀, c₁, …] ↦ Σ cᵢ Xⁱ`:
    * `toPoly_qadd`, `toPoly_qmul`, `toPoly_qscale`, `toPoly_qneg`, `toPoly_qsub`: it
      intertwines the list operations with `Polynomial ℚ`'s ring operations;
    * `qeval_eq_eval`: `qeval p x = (toPoly p).eval x`;
    * `qcoeff_eq_coeff`: `qcoeff p i = (toPoly p).coeff i`;
    * `toPoly_qmonom`, `toPoly_qXn1`: `X^n`, `X^n − 1`;
    * `qdegle_iff`: `qdegle p n ↔ (toPoly p).natDegree ≤ n`;
    * `qmonic_iff`: `qmonic g d ↔ (toPoly g).Monic ∧ (toPoly g).natDegree = d`;
    * `toPoly_surjective`. (`toPoly` is not injective: trailing zeros. So `List ℚ` with these
      operations is a presentation of `ℚ[X]`, and every Coq lemma is the image of a mathlib
      ring identity.)

  Findings. All true as stated. The Coq file's stated goal (`∏_{d∣n} Φ_d = X^n − 1`) is not
  proved there; in mathlib it is `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace TDLean.Spectral.QPoly

open Polynomial

abbrev qpoly := List ℚ

/-- Horner evaluation. -/
def qeval : qpoly → ℚ → ℚ
  | [], _ => 0
  | c :: p, x => c + x * qeval p x

def qadd : qpoly → qpoly → qpoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qadd p q

def qscale (c : ℚ) (p : qpoly) : qpoly := p.map (c * ·)

def qmul : qpoly → qpoly → qpoly
  | [], _ => []
  | a :: p, q => qadd (qscale a q) (0 :: qmul p q)

def qneg (p : qpoly) : qpoly := p.map (- ·)
def qsub (p q : qpoly) : qpoly := qadd p (qneg q)
def qconst (c : ℚ) : qpoly := [c]

def qmonom : ℕ → qpoly
  | 0 => [1]
  | k + 1 => 0 :: qmonom k

def qXn1 (n : ℕ) : qpoly := qadd (qmonom n) (qconst (-1))
def qshiftk (k : ℕ) (p : qpoly) : qpoly := List.replicate k 0 ++ p
def qcoeff (p : qpoly) (i : ℕ) : ℚ := p.getD i 0
def qdegle (p : qpoly) (n : ℕ) : Prop := ∀ i, n < i → qcoeff p i = 0
def qmonic (g : qpoly) (d : ℕ) : Prop := qcoeff g d = 1 ∧ qdegle g d

@[simp] theorem qadd_nil_left (q : qpoly) : qadd [] q = q := by cases q <;> rfl
@[simp] theorem qadd_nil_right (p : qpoly) : qadd p [] = p := by cases p <;> rfl
@[simp] theorem qadd_cons (a b : ℚ) (p q : qpoly) : qadd (a :: p) (b :: q) = (a + b) :: qadd p q :=
  rfl

/-- ORACLE: spectral-theory/QPoly.v : qeval_add. -/
theorem qeval_add (p q : qpoly) (x : ℚ) : qeval (qadd p q) x = qeval p x + qeval q x := by
  induction p generalizing q with
  | nil => simp [qeval]
  | cons a p ih =>
    cases q with
    | nil => simp [qeval]
    | cons b q => simp only [qadd_cons, qeval, ih]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_scale. -/
theorem qeval_scale (c : ℚ) (p : qpoly) (x : ℚ) : qeval (qscale c p) x = c * qeval p x := by
  induction p with
  | nil => simp [qscale, qeval]
  | cons a p ih => simp only [qscale, List.map_cons, qeval] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_mul. -/
theorem qeval_mul (p q : qpoly) (x : ℚ) : qeval (qmul p q) x = qeval p x * qeval q x := by
  induction p with
  | nil => simp [qmul, qeval]
  | cons a p ih => simp only [qmul, qeval_add, qeval_scale, qeval, ih]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_neg. -/
theorem qeval_neg (p : qpoly) (x : ℚ) : qeval (qneg p) x = - qeval p x := by
  induction p with
  | nil => simp [qneg, qeval]
  | cons a p ih => simp only [qneg, List.map_cons, qeval] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_sub. -/
theorem qeval_sub (p q : qpoly) (x : ℚ) : qeval (qsub p q) x = qeval p x - qeval q x := by
  rw [qsub, qeval_add, qeval_neg]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_const. -/
theorem qeval_const (c x : ℚ) : qeval (qconst c) x = c := by simp [qconst, qeval]

/-- ORACLE: spectral-theory/QPoly.v : qeval_monom. -/
theorem qeval_monom (n : ℕ) (x : ℚ) : qeval (qmonom n) x = x ^ n := by
  induction n with
  | zero => simp [qmonom, qeval]
  | succ n ih => simp only [qmonom, qeval, ih]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_Xn1. -/
theorem qeval_Xn1 (n : ℕ) (x : ℚ) : qeval (qXn1 n) x = x ^ n - 1 := by
  rw [qXn1, qeval_add, qeval_monom, qeval_const]; ring

/-- ORACLE: spectral-theory/QPoly.v : qeval_shiftk. -/
theorem qeval_shiftk (k : ℕ) (p : qpoly) (x : ℚ) : qeval (qshiftk k p) x = x ^ k * qeval p x := by
  induction k with
  | zero => simp [qshiftk]
  | succ k ih =>
    simp only [qshiftk, List.replicate_succ, List.cons_append, qeval] at ih ⊢
    rw [ih]; ring

/-- ORACLE: spectral-theory/QPoly.v : qnth_repeat0. -/
theorem qnth_repeat0 (k i : ℕ) : (List.replicate k (0 : ℚ)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

@[simp] theorem qcoeff_nil' (i : ℕ) : qcoeff [] i = 0 := by simp [qcoeff]
@[simp] theorem qcoeff_cons_zero (a : ℚ) (p : qpoly) : qcoeff (a :: p) 0 = a := rfl
@[simp] theorem qcoeff_cons_succ (a : ℚ) (p : qpoly) (i : ℕ) :
    qcoeff (a :: p) (i + 1) = qcoeff p i := rfl

/-- ORACLE: spectral-theory/QPoly.v : qcoeff_add. -/
theorem qcoeff_add (p q : qpoly) (i : ℕ) : qcoeff (qadd p q) i = qcoeff p i + qcoeff q i := by
  induction p generalizing q i with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => cases i <;> simp [ih]

/-- ORACLE: spectral-theory/QPoly.v : qcoeff_scale. -/
theorem qcoeff_scale (c : ℚ) (p : qpoly) (i : ℕ) : qcoeff (qscale c p) i = c * qcoeff p i := by
  induction p generalizing i with
  | nil => simp [qscale]
  | cons a p ih => cases i <;> simp_all [qscale]

/-- ORACLE: spectral-theory/QPoly.v : qcoeff_neg. -/
theorem qcoeff_neg (p : qpoly) (i : ℕ) : qcoeff (qneg p) i = - qcoeff p i := by
  induction p generalizing i with
  | nil => simp [qneg]
  | cons a p ih => cases i <;> simp_all [qneg]

/-- ORACLE: spectral-theory/QPoly.v : qcoeff_sub. -/
theorem qcoeff_sub (p q : qpoly) (i : ℕ) : qcoeff (qsub p q) i = qcoeff p i - qcoeff q i := by
  rw [qsub, qcoeff_add, qcoeff_neg]; ring

/-- ORACLE: spectral-theory/QPoly.v : qcoeff_shiftk. -/
theorem qcoeff_shiftk (k : ℕ) (p : qpoly) (i : ℕ) :
    qcoeff (qshiftk k p) i = if i < k then 0 else qcoeff p (i - k) := by
  induction k generalizing i with
  | zero => simp [qshiftk]
  | succ k ih =>
    cases i with
    | zero => simp [qshiftk, List.replicate_succ]
    | succ i =>
      have := ih i
      simp only [qshiftk, List.replicate_succ, List.cons_append, qcoeff_cons_succ] at this ⊢
      rw [this]
      by_cases h : i < k
      · simp [h]
      · simp [h, show ¬ i + 1 < k + 1 by omega]

/-- ORACLE: spectral-theory/QPoly.v : qcoeff_nil. -/
theorem qcoeff_nil (i : ℕ) : qcoeff [] i = 0 := qcoeff_nil' i

/-! ### Identification with `Polynomial ℚ` -/

/-- `[c₀, c₁, …] ↦ Σ cᵢ Xⁱ`. -/
noncomputable def toPoly : qpoly → ℚ[X]
  | [] => 0
  | c :: p => C c + X * toPoly p

theorem qeval_eq_eval (p : qpoly) (x : ℚ) : qeval p x = (toPoly p).eval x := by
  induction p with
  | nil => simp [qeval, toPoly]
  | cons a p ih => simp [qeval, toPoly, ih]

theorem qcoeff_eq_coeff (p : qpoly) (i : ℕ) : qcoeff p i = (toPoly p).coeff i := by
  induction p generalizing i with
  | nil => simp [toPoly]
  | cons a p ih =>
    cases i with
    | zero => simp [toPoly]
    | succ i => simp [toPoly, coeff_X_mul, ih]

theorem toPoly_qadd (p q : qpoly) : toPoly (qadd p q) = toPoly p + toPoly q := by
  ext i; rw [← qcoeff_eq_coeff, coeff_add, ← qcoeff_eq_coeff, ← qcoeff_eq_coeff, qcoeff_add]

theorem toPoly_qscale (c : ℚ) (p : qpoly) : toPoly (qscale c p) = C c * toPoly p := by
  ext i; rw [← qcoeff_eq_coeff, coeff_C_mul, ← qcoeff_eq_coeff, qcoeff_scale]

theorem toPoly_qneg (p : qpoly) : toPoly (qneg p) = - toPoly p := by
  ext i; rw [← qcoeff_eq_coeff, coeff_neg, ← qcoeff_eq_coeff, qcoeff_neg]

theorem toPoly_qsub (p q : qpoly) : toPoly (qsub p q) = toPoly p - toPoly q := by
  rw [qsub, toPoly_qadd, toPoly_qneg, sub_eq_add_neg]

theorem toPoly_qmul (p q : qpoly) : toPoly (qmul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [qmul, toPoly]
  | cons a p ih =>
    rw [qmul, toPoly_qadd, toPoly_qscale]
    simp only [toPoly, ih, map_zero, zero_add]; ring

theorem toPoly_qmonom (n : ℕ) : toPoly (qmonom n) = X ^ n := by
  induction n with
  | zero => simp [qmonom, toPoly]
  | succ n ih => simp [qmonom, toPoly, ih, pow_succ, mul_comm]

theorem toPoly_qXn1 (n : ℕ) : toPoly (qXn1 n) = X ^ n - 1 := by
  rw [qXn1, toPoly_qadd, toPoly_qmonom]; simp [qconst, toPoly, sub_eq_add_neg]

theorem qdegle_iff (p : qpoly) (n : ℕ) : qdegle p n ↔ (toPoly p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero, qdegle]
  simp only [qcoeff_eq_coeff]

theorem qmonic_iff (g : qpoly) (d : ℕ) :
    qmonic g d ↔ (toPoly g).Monic ∧ (toPoly g).natDegree = d := by
  rw [qmonic, qdegle_iff, qcoeff_eq_coeff]
  constructor
  · rintro ⟨h1, h2⟩
    have hd : (toPoly g).natDegree = d := by
      refine le_antisymm h2 (le_natDegree_of_ne_zero ?_)
      rw [h1]; exact one_ne_zero
    exact ⟨by rw [Monic, leadingCoeff, hd, h1], hd⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨hm, le_rfl⟩

theorem toPoly_surjective : Function.Surjective toPoly := by
  intro f
  refine ⟨(List.range (f.natDegree + 1)).map f.coeff, ?_⟩
  ext i
  rw [← qcoeff_eq_coeff, qcoeff]
  by_cases h : i < f.natDegree + 1
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end TDLean.Spectral.QPoly
