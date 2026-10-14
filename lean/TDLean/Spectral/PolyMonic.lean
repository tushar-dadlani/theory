/-
  TDLean.Spectral.PolyMonic

  ORACLE: spectral-theory/PolyMonic.v

  WHAT IS PROVED. Over the coefficient-list integer polynomials of `TDLean.Spectral.IntPoly`
  and `TDLean.Spectral.PolyDiv`: the `i`-th coefficient of `pmul p q` is the discrete
  convolution `conv p q i = Σ_{j ≤ i} coeff p j · coeff q (i - j)` (`coeff_pmul`); a product
  of polynomials of degree `≤ dp`, `≤ dq` has degree `≤ dp + dq` (`degle_pmul`) and
  coefficient `coeff p dp · coeff q dq` at `dp + dq` (`coeff_pmul_top`); hence the product of
  monic polynomials is monic (`monic_pmul`). All eight Rocq results, including the folding
  helpers (`fold_add_zero`, `fold_app`, stated for `List.sum`, which is Rocq's
  `fold_right Z.add 0`), `coeff_nil`, `conv_cons`.

  MATHLIB IDENTIFICATION (with `IntPoly.toPoly : List ℤ → ℤ[X]`, `PolyDiv.coeff_eq`).
  * `conv_eq_sum`: `conv` is `∑ j ∈ range (i+1), …`, and `conv_eq_coeff_mul`:
    `conv p q i = (toPoly p * toPoly q).coeff i` — the convolution formula is mathlib's
    `Polynomial.coeff_mul` (sum over `antidiagonal i`);
  * `degle_pmul` is `Polynomial.natDegree_mul_le`; `coeff_pmul_top` is
    `Polynomial.coeff_mul_add_eq_of_natDegree_le`; `monic_pmul` is `Polynomial.Monic.mul`
    with `natDegree_mul'` (`monic_pmul_poly`). The Lean proofs go through these.

  FINDINGS. All eight true as stated, none vacuous. Lean: `[propext, Classical.choice,
  Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.PolyDiv
import Mathlib.Algebra.Polynomial.Monic

namespace TDLean.Spectral.PolyMonic

open scoped Polynomial
open TDLean.Spectral.IntPoly TDLean.Spectral.PolyDiv

/-- Rocq `conv`: `Σ_{j=0}^{i} coeff p j · coeff q (i − j)` as a list sum over `seq 0 (S i)`. -/
def conv (p q : poly) (i : ℕ) : ℤ :=
  ((List.range (i + 1)).map (fun j => coeff p j * coeff q (i - j))).sum

/-- ORACLE: spectral-theory/PolyMonic.v : fold_add_zero. -/
theorem fold_add_zero (l : List ℕ) (f : ℕ → ℤ) (h : ∀ j ∈ l, f j = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj), add_zero]

/-- ORACLE: spectral-theory/PolyMonic.v : fold_app. -/
theorem fold_app (l1 l2 : List ℤ) : (l1 ++ l2).sum = l1.sum + l2.sum := List.sum_append

/-- ORACLE: spectral-theory/PolyMonic.v : coeff_nil. -/
theorem coeff_nil (j : ℕ) : coeff [] j = 0 := by simp [coeff]

theorem conv_eq_sum (p q : poly) (i : ℕ) :
    conv p q i = ∑ j ∈ Finset.range (i + 1), coeff p j * coeff q (i - j) := rfl

/-- The convolution is the coefficient of the product in `ℤ[X]` (`Polynomial.coeff_mul`). -/
theorem conv_eq_coeff_mul (p q : poly) (i : ℕ) :
    conv p q i = (toPoly p * toPoly q).coeff i := by
  rw [conv_eq_sum, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_eq]

/-- ORACLE: spectral-theory/PolyMonic.v : conv_cons. -/
theorem conv_cons (a : ℤ) (p q : poly) (i : ℕ) :
    conv (a :: p) q i = a * coeff q i + (match i with | 0 => 0 | i' + 1 => conv p q i') := by
  rw [conv_eq_sum, Finset.sum_range_succ']
  cases i with
  | zero => simp [coeff]
  | succ i =>
    change _ = _ + conv p q i
    rw [conv_eq_sum, add_comm]
    simp [coeff]

/-- ORACLE: spectral-theory/PolyMonic.v : coeff_pmul. -/
theorem coeff_pmul (p q : poly) (i : ℕ) : coeff (pmul p q) i = conv p q i := by
  rw [conv_eq_coeff_mul, coeff_eq, toPoly_pmul]

/-- ORACLE: spectral-theory/PolyMonic.v : degle_pmul. -/
theorem degle_pmul (p q : poly) (dp dq : ℕ) (hp : degle p dp) (hq : degle q dq) :
    degle (pmul p q) (dp + dq) := by
  rw [degle_iff] at *
  rw [toPoly_pmul]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)

/-- ORACLE: spectral-theory/PolyMonic.v : coeff_pmul_top. -/
theorem coeff_pmul_top (p q : poly) (dp dq : ℕ) (hp : degle p dp) (hq : degle q dq) :
    coeff (pmul p q) (dp + dq) = coeff p dp * coeff q dq := by
  rw [degle_iff] at hp hq
  rw [coeff_eq, coeff_eq, coeff_eq, toPoly_pmul]
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le hp hq

/-- ORACLE: spectral-theory/PolyMonic.v : monic_pmul. -/
theorem monic_pmul (p : poly) (dp : ℕ) (q : poly) (dq : ℕ) (hp : monic p dp)
    (hq : monic q dq) : monic (pmul p q) (dp + dq) :=
  ⟨by rw [coeff_pmul_top p q dp dq hp.2 hq.2, hp.1, hq.1, mul_one],
    degle_pmul p q dp dq hp.2 hq.2⟩

/-- `monic_pmul` read in `ℤ[X]`: `Polynomial.Monic.mul`, degrees add. -/
theorem monic_pmul_poly (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic) :
    (f * g).Monic ∧ (f * g).natDegree = f.natDegree + g.natDegree :=
  ⟨hf.mul hg, hf.natDegree_mul hg⟩

end TDLean.Spectral.PolyMonic
