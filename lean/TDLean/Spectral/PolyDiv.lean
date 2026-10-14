/-
  TDLean.Spectral.PolyDiv

  ORACLE: spectral-theory/PolyDiv.v

  WHAT IS PROVED. Over the coefficient-list integer polynomials of `TDLean.Spectral.IntPoly`:
  `coeff`, negation `pneg`, subtraction `psub`, shift by `X^k` (`pshiftk`), the degree bound
  `degle`, and `monic g d` (coefficient `d` is `1`, nothing above). All twelve Rocq results:
  evaluation of `pneg`/`psub`/`pshiftk`, the coefficient formulas for `padd`, `pscale`,
  `pneg`, `psub`, `pshiftk`, `degle_length`, and Euclidean division by a monic polynomial
  (`monic_div_aux`, `monic_div`): `f = q·g + r` pointwise with `deg r < d`.

  MATHLIB IDENTIFICATION (with `IntPoly.toPoly : List ℤ → ℤ[X]`).
  * `coeff_eq : coeff p i = (toPoly p).coeff i`;
  * `degle_iff : degle p n ↔ (toPoly p).natDegree ≤ n`;
  * `monic_iff : monic g d ↔ (toPoly g).Monic ∧ (toPoly g).natDegree = d`;
  * `monic_div` is proved here by mathlib's `Polynomial.modByMonic` / `divByMonic`
    (`modByMonic_add_div`, `natDegree_modByMonic_lt`), an independent route from the Rocq
    induction; `monic_div_poly` is the same statement inside `ℤ[X]`.

  FINDINGS. All twelve results are true as stated. The hypothesis `1 ≤ d` of `monic_div`
  is unnecessary: for `d = 0`, `g` is the constant `1` and `r = 0` works
  (`monic_div_all_d`). The induction parameter `n` of `monic_div_aux` (with `degle f n`) is
  not used by the conclusion. Rocq: closed. Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.IntPoly
import Mathlib.Algebra.Polynomial.Div

namespace TDLean.Spectral.PolyDiv

open scoped Polynomial
open TDLean.Spectral.IntPoly
open Polynomial (Monic natDegree modByMonic divByMonic)

/-- ORACLE: spectral-theory/PolyDiv.v : coeff. The `i`-th coefficient (`0` beyond). -/
def coeff (p : poly) (i : ℕ) : ℤ := p.getD i 0

/-- Rocq `pneg`. -/
def pneg (p : poly) : poly := p.map (- ·)

/-- Rocq `psub`. -/
def psub (p q : poly) : poly := padd p (pneg q)

/-- Rocq `pshiftk`: multiplication by `X^k`. -/
def pshiftk (k : ℕ) (p : poly) : poly := List.replicate k 0 ++ p

/-- ORACLE: spectral-theory/PolyDiv.v : eval_neg. -/
theorem eval_neg (p : poly) (x : ℤ) : eval (pneg p) x = - eval p x := by
  induction p with
  | nil => simp [pneg, eval]
  | cons a p ih => simp only [pneg, List.map_cons, eval] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/PolyDiv.v : eval_sub. -/
theorem eval_sub (p q : poly) (x : ℤ) : eval (psub p q) x = eval p x - eval q x := by
  rw [psub, eval_add, eval_neg]; ring

/-- ORACLE: spectral-theory/PolyDiv.v : eval_pshiftk. -/
theorem eval_pshiftk (k : ℕ) (p : poly) (x : ℤ) :
    eval (pshiftk k p) x = x ^ k * eval p x := by
  induction k with
  | zero => simp [pshiftk]
  | succ k ih =>
    simp only [pshiftk, List.replicate_succ, List.cons_append, eval] at ih ⊢
    rw [ih]; ring

/-- ORACLE: spectral-theory/PolyDiv.v : nth_repeat0. -/
theorem nth_repeat0 (k i : ℕ) : (List.replicate k (0 : ℤ)).getD i 0 = 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases i <;> simp [List.replicate_succ]
    simpa [List.getD_eq_getElem?_getD] using ih _

/-- ORACLE: spectral-theory/PolyDiv.v : coeff_padd. -/
theorem coeff_padd (p q : poly) (i : ℕ) : coeff (padd p q) i = coeff p i + coeff q i := by
  induction p generalizing q i with
  | nil => simp [padd, coeff]
  | cons a p ih =>
    cases q with
    | nil => cases i <;> simp [padd, coeff]
    | cons b q =>
      cases i with
      | zero => simp [padd, coeff]
      | succ i => simpa [padd, coeff] using ih q i

/-- ORACLE: spectral-theory/PolyDiv.v : coeff_pscale. -/
theorem coeff_pscale (c : ℤ) (p : poly) (i : ℕ) : coeff (pscale c p) i = c * coeff p i := by
  induction p generalizing i with
  | nil => simp [pscale, coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [pscale, coeff]
    | succ i => simpa [pscale, coeff] using ih i

/-- ORACLE: spectral-theory/PolyDiv.v : coeff_pneg. -/
theorem coeff_pneg (p : poly) (i : ℕ) : coeff (pneg p) i = - coeff p i := by
  induction p generalizing i with
  | nil => simp [pneg, coeff]
  | cons a p ih =>
    cases i with
    | zero => simp [pneg, coeff]
    | succ i => simpa [pneg, coeff] using ih i

/-- ORACLE: spectral-theory/PolyDiv.v : coeff_psub. -/
theorem coeff_psub (p q : poly) (i : ℕ) : coeff (psub p q) i = coeff p i - coeff q i := by
  rw [psub, coeff_padd, coeff_pneg]; ring

/-- ORACLE: spectral-theory/PolyDiv.v : coeff_pshiftk. -/
theorem coeff_pshiftk (k : ℕ) (p : poly) (i : ℕ) :
    coeff (pshiftk k p) i = if i < k then 0 else coeff p (i - k) := by
  induction k generalizing i with
  | zero => simp [pshiftk]
  | succ k ih =>
    cases i with
    | zero => simp [pshiftk, coeff, List.replicate_succ]
    | succ i =>
      have := ih i
      simp only [pshiftk, coeff, List.replicate_succ, List.cons_append,
        List.getD_cons_succ] at this ⊢
      rw [this]; simp

/-- ORACLE: spectral-theory/PolyDiv.v : degle. Coefficients above `n` vanish. -/
def degle (p : poly) (n : ℕ) : Prop := ∀ i, n < i → coeff p i = 0

/-- ORACLE: spectral-theory/PolyDiv.v : monic. -/
def monic (g : poly) (d : ℕ) : Prop := coeff g d = 1 ∧ degle g d

/-- ORACLE: spectral-theory/PolyDiv.v : degle_length. -/
theorem degle_length (f : poly) : degle f f.length := by
  intro i hi
  simp [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : f.length ≤ i)]

/-! ## The bridge to `ℤ[X]` -/

/-- `coeff` is `Polynomial.coeff` of `toPoly`. -/
theorem coeff_eq (p : poly) (i : ℕ) : coeff p i = (toPoly p).coeff i := by
  induction p generalizing i with
  | nil => simp [coeff, toPoly]
  | cons c p ih =>
    cases i with
    | zero => simp [coeff, toPoly]
    | succ i =>
      rw [toPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, ← ih]
      simp [coeff]

theorem degle_iff (p : poly) (n : ℕ) : degle p n ↔ (toPoly p).natDegree ≤ n := by
  simp only [degle, coeff_eq]
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.symm

theorem monic_iff (g : poly) (d : ℕ) :
    monic g d ↔ (toPoly g).Monic ∧ (toPoly g).natDegree = d := by
  rw [monic, degle_iff, coeff_eq]
  constructor
  · rintro ⟨h1, hd⟩
    have hne : toPoly g ≠ 0 := fun h => by simp [h] at h1
    have : (toPoly g).natDegree = d :=
      le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero))
    exact ⟨by rw [Monic, Polynomial.leadingCoeff, this, h1], this⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨hm, le_rfl⟩

/-- Euclidean division by a monic polynomial, inside `ℤ[X]`: mathlib's `modByMonic`. -/
theorem monic_div_poly (f g : ℤ[X]) (hg : g.Monic) :
    f = (f /ₘ g) * g + f %ₘ g ∧ (g.natDegree = 0 → f %ₘ g = 0) ∧
      (0 < g.natDegree → (f %ₘ g).natDegree < g.natDegree) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [mul_comm, add_comm]; exact (Polynomial.modByMonic_add_div f g).symm
  · rw [hg.natDegree_eq_zero.1 h, Polynomial.modByMonic_one]
  · exact Polynomial.natDegree_modByMonic_lt f hg (by rintro rfl; simp at h)

/-- Division for every `d`, including `d = 0` (then `r = 0`). -/
theorem monic_div_all_d (f g : poly) (d : ℕ) (hm : monic g d) :
    ∃ q r : poly, (∀ x, eval f x = eval q x * eval g x + eval r x) ∧ degle r (d - 1) ∧
      (d = 0 → ∀ x, eval r x = 0) := by
  obtain ⟨hmon, hdeg⟩ := (monic_iff g d).1 hm
  obtain ⟨q, hq⟩ := toPoly_surjective (toPoly f /ₘ toPoly g)
  obtain ⟨r, hr⟩ := toPoly_surjective (toPoly f %ₘ toPoly g)
  obtain ⟨he, h0, hlt⟩ := monic_div_poly (toPoly f) (toPoly g) hmon
  refine ⟨q, r, fun x => ?_, ?_, fun hd x => ?_⟩
  · rw [eval_eq_toPoly, eval_eq_toPoly, eval_eq_toPoly, eval_eq_toPoly, hq, hr]
    conv_lhs => rw [he]
    simp
  · rw [degle_iff, hr]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [h0 hdeg]
    · have := hlt (by omega); omega
  · rw [eval_eq_toPoly, hr, h0 (hdeg.trans hd)]; simp

/-- ORACLE: spectral-theory/PolyDiv.v : monic_div_aux. The degree-bound parameter `n` of
the Rocq induction plays no role in the conclusion. -/
theorem monic_div_aux (g : poly) (d : ℕ) (_hd : 1 ≤ d) (hm : monic g d) (n : ℕ) (f : poly)
    (_hf : degle f n) :
    ∃ q r : poly, (∀ x, eval f x = eval q x * eval g x + eval r x) ∧ degle r (d - 1) := by
  obtain ⟨q, r, h1, h2, -⟩ := monic_div_all_d f g d hm
  exact ⟨q, r, h1, h2⟩

/-- ORACLE: spectral-theory/PolyDiv.v : monic_div. `f = q·g + r`, `deg r < d`, integer
coefficients, for `g` monic of degree `d ≥ 1` (the hypothesis `1 ≤ d` is not needed:
`monic_div_all_d`). -/
theorem monic_div (f g : poly) (d : ℕ) (hd : 1 ≤ d) (hm : monic g d) :
    ∃ q r : poly, (∀ x, eval f x = eval q x * eval g x + eval r x) ∧ degle r (d - 1) :=
  monic_div_aux g d hd hm f.length f (degle_length f)

end TDLean.Spectral.PolyDiv
