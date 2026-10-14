/-
  TDLean.Spectral.QPolyDeg

  ORACLE: spectral-theory/QPolyDeg.v

  WHAT IS PROVED. For coefficient lists over `ℚ` (`TDLean.Spectral.QPoly`): `qnorm` strips
  trailing zeros, `qdeg p = length (qnorm p) - 1`, `qlead p = qcoeff p (qdeg p)`. All six
  Rocq results: `qnorm` does not change coefficients; `qnorm p = []` forces every
  coefficient to vanish; coefficients above `qdeg` vanish; the last entry of a nonempty
  normal form is nonzero, so `qlead p ≠ 0` when `qnorm p ≠ []`; a degree bound bounds `qdeg`.

  MATHLIB IDENTIFICATION (with `QPoly.toPoly : List ℚ → ℚ[X]`).
  * `toPoly_qnorm : toPoly (qnorm p) = toPoly p`;
  * `qnorm_eq_nil_iff : qnorm p = [] ↔ toPoly p = 0`;
  * `qdeg_eq_natDegree : qdeg p = (toPoly p).natDegree`;
  * `qlead_eq_leadingCoeff : qlead p = (toPoly p).leadingCoeff`.
  So `qlead_nonzero` is `Polynomial.leadingCoeff_ne_zero` and `qdegle_qdeg` is
  `Polynomial.natDegree_le_iff_coeff_eq_zero`.

  FINDINGS. All six true as stated, none vacuous. As with `QPoly`, Rocq's `Qc` (canonical
  rationals) is Lean's `ℚ`. Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPoly

namespace TDLean.Spectral.QPolyDeg

open scoped Polynomial
open TDLean.Spectral.QPoly

/-- Rocq `qnonzero`. -/
def qnonzero (c : ℚ) : Bool := decide (c ≠ 0)

/-- Prepend `c` to an already normalized tail. -/
def consNorm (c : ℚ) : qpoly → qpoly
  | [] => if qnonzero c then [c] else []
  | a :: q => c :: a :: q

/-- Rocq `qnorm`: strip trailing zeros. -/
def qnorm : qpoly → qpoly
  | [] => []
  | c :: p => consNorm c (qnorm p)

/-- Rocq `qdeg`. -/
def qdeg (p : qpoly) : ℕ := (qnorm p).length - 1

/-- Rocq `qlead`. -/
def qlead (p : qpoly) : ℚ := qcoeff p (qdeg p)

/-- ORACLE: spectral-theory/QPolyDeg.v : qcoeff_qnorm. -/
theorem qcoeff_qnorm (p : qpoly) (i : ℕ) : qcoeff (qnorm p) i = qcoeff p i := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih =>
    simp only [qnorm]
    cases h : qnorm p with
    | nil =>
      have hz : ∀ j, qcoeff p j = 0 := fun j => by rw [← ih j, h]; simp
      by_cases hc : c = 0
      · cases i <;> simp [consNorm, qnonzero, hc, hz]
      · cases i <;> simp [consNorm, qnonzero, hc, hz]
    | cons a q =>
      cases i with
      | zero => rfl
      | succ i => simp only [consNorm, qcoeff_cons_succ]; rw [← h, ih]

/-- ORACLE: spectral-theory/QPolyDeg.v : qnorm_all_zero. -/
theorem qnorm_all_zero (p : qpoly) (h : qnorm p = []) (i : ℕ) : qcoeff p i = 0 := by
  rw [← qcoeff_qnorm, h]; simp

/-- ORACLE: spectral-theory/QPolyDeg.v : qdegle_above. -/
theorem qdegle_above (p : qpoly) : qdegle p (qdeg p) := by
  intro i hi
  rw [← qcoeff_qnorm, qcoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · unfold qdeg at hi; omega

/-- ORACLE: spectral-theory/QPolyDeg.v : qnorm_top_nz. -/
theorem qnorm_top_nz (p : qpoly) (h : qnorm p ≠ []) :
    qcoeff (qnorm p) ((qnorm p).length - 1) ≠ 0 := by
  induction p with
  | nil => exact absurd rfl h
  | cons c p ih =>
    simp only [qnorm] at h ⊢
    cases e : qnorm p with
    | nil =>
      rw [e] at h
      by_cases hc : c = 0
      · simp [consNorm, qnonzero, hc] at h
      · simp [consNorm, qnonzero, hc]
    | cons a q =>
      have := ih (by rw [e]; simp)
      rw [e] at this
      simpa [consNorm] using this

/-- ORACLE: spectral-theory/QPolyDeg.v : qlead_nonzero. -/
theorem qlead_nonzero (p : qpoly) (h : qnorm p ≠ []) : qlead p ≠ 0 := by
  rw [qlead, qdeg, ← qcoeff_qnorm]; exact qnorm_top_nz p h

/-- ORACLE: spectral-theory/QPolyDeg.v : qdegle_qdeg. -/
theorem qdegle_qdeg (p : qpoly) (n : ℕ) (h : qdegle p n) : qdeg p ≤ n := by
  by_cases e : qnorm p = []
  · simp [qdeg, e]
  · by_contra hlt
    exact qlead_nonzero p e (h _ (by omega))

/-! ## The bridge to `ℚ[X]` -/

theorem toPoly_qnorm (p : qpoly) : toPoly (qnorm p) = toPoly p := by
  ext i; rw [← qcoeff_eq_coeff, ← qcoeff_eq_coeff, qcoeff_qnorm]

theorem qnorm_eq_nil_iff (p : qpoly) : qnorm p = [] ↔ toPoly p = 0 := by
  constructor
  · intro h; ext i; rw [← qcoeff_eq_coeff, qnorm_all_zero p h]; simp
  · intro h
    by_contra e
    apply qlead_nonzero p e
    rw [qlead, qcoeff_eq_coeff, h]; simp

theorem qdeg_eq_natDegree (p : qpoly) : qdeg p = (toPoly p).natDegree := by
  apply le_antisymm
  · by_cases e : qnorm p = []
    · simp [qdeg, e]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [← qcoeff_eq_coeff]; exact qlead_nonzero p e
  · exact (qdegle_iff p _).1 (qdegle_above p)

theorem qlead_eq_leadingCoeff (p : qpoly) : qlead p = (toPoly p).leadingCoeff := by
  rw [qlead, qcoeff_eq_coeff, qdeg_eq_natDegree, Polynomial.leadingCoeff]

end TDLean.Spectral.QPolyDeg
