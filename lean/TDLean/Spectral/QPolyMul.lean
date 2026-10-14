/-
  TDLean.Spectral.QPolyMul

  ORACLE: spectral-theory/QPolyMul.v

  WHAT IS PROVED. The ℚ port of `PolyMonic`, over the coefficient lists of
  `TDLean.Spectral.QPoly`: the `i`-th coefficient of `qmul p q` is the convolution
  `qconv p q i = Σ_{j ≤ i} qcoeff p j · qcoeff q (i - j)` (`qcoeff_qmul`); degree bounds add
  (`qdegle_qmul`); the coefficient at `dp + dq` is the product of the coefficients at `dp`,
  `dq` (`qcoeff_qmul_top`). All seven Rocq results, including the folding helpers
  (`qfold_add_zero`, `qfold_app`, stated for `List.sum`, which is Rocq's
  `fold_right Qcplus 0`), `qcoeff_nil`, `qconv_cons`.

  MATHLIB IDENTIFICATION (with `QPoly.toPoly : List ℚ → ℚ[X]`, `QPoly.qcoeff_eq_coeff`).
  * `qconv_eq_coeff_mul : qconv p q i = (toPoly p * toPoly q).coeff i` (`Polynomial.coeff_mul`);
  * `qdegle_qmul` is `Polynomial.natDegree_mul_le`, `qcoeff_qmul_top` is
    `Polynomial.coeff_mul_add_eq_of_natDegree_le`;
  * the consequence the Rocq header names (with `QPolyDeg`, `deg(p·q) = deg p + deg q`, so a
    divisor of a nonzero constant is constant) is proved here as `qdeg_qmul`
    (`Polynomial.natDegree_mul`) and `natDegree_eq_zero_of_dvd_C` (from
    `Polynomial.natDegree_le_of_dvd`); Rocq states neither.

  FINDINGS. All seven true as stated, none vacuous. Lean: `[propext, Classical.choice,
  Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.QPolyDiv
import TDLean.Spectral.QPolyDeg

namespace TDLean.Spectral.QPolyMul

open scoped Polynomial
open TDLean.Spectral.QPoly

/-- Rocq `qconv`: `Σ_{j=0}^{i} qcoeff p j · qcoeff q (i − j)` as a list sum. -/
def qconv (p q : qpoly) (i : ℕ) : ℚ :=
  ((List.range (i + 1)).map (fun j => qcoeff p j * qcoeff q (i - j))).sum

/-- ORACLE: spectral-theory/QPolyMul.v : qcoeff_nil. -/
theorem qcoeff_nil (j : ℕ) : qcoeff [] j = 0 := QPoly.qcoeff_nil j

/-- ORACLE: spectral-theory/QPolyMul.v : qfold_add_zero. -/
theorem qfold_add_zero (l : List ℕ) (f : ℕ → ℚ) (h : ∀ j ∈ l, f j = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj), add_zero]

/-- ORACLE: spectral-theory/QPolyMul.v : qfold_app. -/
theorem qfold_app (l1 l2 : List ℚ) : (l1 ++ l2).sum = l1.sum + l2.sum := List.sum_append

theorem qconv_eq_sum (p q : qpoly) (i : ℕ) :
    qconv p q i = ∑ j ∈ Finset.range (i + 1), qcoeff p j * qcoeff q (i - j) := rfl

/-- The convolution is the coefficient of the product in `ℚ[X]` (`Polynomial.coeff_mul`). -/
theorem qconv_eq_coeff_mul (p q : qpoly) (i : ℕ) :
    qconv p q i = (toPoly p * toPoly q).coeff i := by
  rw [qconv_eq_sum, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [qcoeff_eq_coeff]

/-- ORACLE: spectral-theory/QPolyMul.v : qconv_cons. -/
theorem qconv_cons (a : ℚ) (p q : qpoly) (i : ℕ) :
    qconv (a :: p) q i
      = a * qcoeff q i + (match i with | 0 => 0 | i' + 1 => qconv p q i') := by
  rw [qconv_eq_sum, Finset.sum_range_succ']
  cases i with
  | zero => simp
  | succ i =>
    change _ = _ + qconv p q i
    rw [qconv_eq_sum, add_comm]
    simp

/-- ORACLE: spectral-theory/QPolyMul.v : qcoeff_qmul. -/
theorem qcoeff_qmul (p q : qpoly) (i : ℕ) : qcoeff (qmul p q) i = qconv p q i := by
  rw [qconv_eq_coeff_mul, qcoeff_eq_coeff, toPoly_qmul]

/-- ORACLE: spectral-theory/QPolyMul.v : qdegle_qmul. -/
theorem qdegle_qmul (p q : qpoly) (dp dq : ℕ) (hp : qdegle p dp) (hq : qdegle q dq) :
    qdegle (qmul p q) (dp + dq) := by
  rw [qdegle_iff] at *
  rw [toPoly_qmul]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)

/-- ORACLE: spectral-theory/QPolyMul.v : qcoeff_qmul_top. -/
theorem qcoeff_qmul_top (p q : qpoly) (dp dq : ℕ) (hp : qdegle p dp) (hq : qdegle q dq) :
    qcoeff (qmul p q) (dp + dq) = qcoeff p dp * qcoeff q dq := by
  rw [qdegle_iff] at hp hq
  rw [qcoeff_eq_coeff, qcoeff_eq_coeff, qcoeff_eq_coeff, toPoly_qmul]
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le hp hq

open TDLean.Spectral.QPolyDeg in
/-- Degrees add for nonzero factors (`Polynomial.natDegree_mul`). -/
theorem qdeg_qmul (p q : qpoly) (hp : qnorm p ≠ []) (hq : qnorm q ≠ []) :
    qdeg (qmul p q) = qdeg p + qdeg q := by
  rw [Ne, qnorm_eq_nil_iff] at hp hq
  rw [qdeg_eq_natDegree, qdeg_eq_natDegree, qdeg_eq_natDegree, toPoly_qmul,
    Polynomial.natDegree_mul hp hq]

/-- A divisor of a nonzero constant in `ℚ[X]` is constant. -/
theorem natDegree_eq_zero_of_dvd_C (f : ℚ[X]) (c : ℚ) (hc : c ≠ 0)
    (h : f ∣ Polynomial.C c) : f.natDegree = 0 := by
  have := Polynomial.natDegree_le_of_dvd h (by simpa using hc)
  simpa using this

end TDLean.Spectral.QPolyMul
