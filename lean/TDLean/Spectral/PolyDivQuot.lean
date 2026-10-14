/-
  TDLean.Spectral.PolyDivQuot

  ORACLE: spectral-theory/PolyDivQuot.v

  WHAT IS PROVED. For integer coefficient lists (`IntPoly.poly`): `pmonom k` is `k` zeros then
  `1` (`pmonom_repeat`) with coefficients `0` below `k` and `1` at `k`; the coefficient of
  `pmul` is additive and homogeneous in the left factor and `pmonom k · g` is the shift
  `pshiftk k g` (`coeff_pmul_padd_l`, `coeff_pmul_pscale_l`, `coeff_pmul_pmonom_l`); the
  coefficient-level division identity `coeff f i = coeff (q·g) i + coeff r i` for Rocq's long
  division `pdivmod` by a monic `g` of degree `d ≥ 1` (`pdivmod_coeff`); and the quotient of a
  monic of degree `n` by a monic of degree `d` (`1 ≤ d ≤ n`) is monic of degree `n − d`
  (`monic_div_monic`). All 10 Rocq results are ported.

  MATHLIB IDENTIFICATIONS.
  * Proofs go through `toPoly : poly → ℤ[X]` (`PolyDiv.coeff_eq`, `IntPoly.toPoly_pmul`,
    `toPoly_pmonom`): `coeff_pmul_pmonom_l` is `Polynomial.coeff_X_pow_mul'`, and
    `pdivmod_coeff` is the coefficient of `f = f %ₘ g + g * (f /ₘ g)`
    (`Polynomial.modByMonic_add_div`) through `PolyDivComp.pdivmod_eq_divByMonic`.
  * `monic_div_monic` in `ℤ[X]` (`monic_divByMonic`): for monic `f g` with
    `g.natDegree ≤ f.natDegree`, `(f /ₘ g).Monic` and
    `(f /ₘ g).natDegree = f.natDegree − g.natDegree` (no hypothesis `1 ≤ d` needed there).

  FINDINGS. All true as stated; nothing vacuous. `fold_map_add`/`fold_map_scale` are
  `List.sum_map_add` / `List.sum_map_mul_left`. Rocq "closed under the global context";
  Lean results report a subset of `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PolyMonic
import TDLean.Spectral.PolyDivComp

namespace TDLean.Spectral.PolyDivQuot

open scoped Polynomial
open TDLean.Spectral.IntPoly TDLean.Spectral.PolyDiv TDLean.Spectral.PolyMonic
open TDLean.Spectral.PolyDivComp

/-- ORACLE: spectral-theory/PolyDivQuot.v : pmonom_repeat. -/
theorem pmonom_repeat (k : ℕ) : pmonom k = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pmonom, ih, List.replicate_succ, List.cons_append]

/-- ORACLE: spectral-theory/PolyDivQuot.v : coeff_pmonom_lo. -/
theorem coeff_pmonom_lo (k j : ℕ) (hj : j < k) : coeff (pmonom k) j = 0 := by
  rw [coeff_eq, toPoly_pmonom, Polynomial.coeff_X_pow, if_neg (by omega)]

/-- ORACLE: spectral-theory/PolyDivQuot.v : coeff_pmonom_eq. -/
theorem coeff_pmonom_eq (k : ℕ) : coeff (pmonom k) k = 1 := by
  rw [coeff_eq, toPoly_pmonom, Polynomial.coeff_X_pow_self]

/-- ORACLE: spectral-theory/PolyDivQuot.v : fold_map_add. -/
theorem fold_map_add (l : List ℕ) (f h : ℕ → ℤ) :
    (l.map f).sum + (l.map h).sum = (l.map fun j => f j + h j).sum :=
  List.sum_map_add.symm

/-- ORACLE: spectral-theory/PolyDivQuot.v : fold_map_scale. -/
theorem fold_map_scale (l : List ℕ) (c : ℤ) (f : ℕ → ℤ) :
    c * (l.map f).sum = (l.map fun j => c * f j).sum :=
  (List.sum_map_mul_left l f c).symm

/-- ORACLE: spectral-theory/PolyDivQuot.v : coeff_pmul_padd_l. -/
theorem coeff_pmul_padd_l (a b g : poly) (i : ℕ) :
    coeff (pmul (padd a b) g) i = coeff (pmul a g) i + coeff (pmul b g) i := by
  simp only [coeff_eq, toPoly_pmul, toPoly_padd, add_mul, Polynomial.coeff_add]

/-- ORACLE: spectral-theory/PolyDivQuot.v : coeff_pmul_pscale_l. -/
theorem coeff_pmul_pscale_l (c : ℤ) (a g : poly) (i : ℕ) :
    coeff (pmul (pscale c a) g) i = c * coeff (pmul a g) i := by
  simp only [coeff_eq, toPoly_pmul, toPoly_pscale, mul_assoc, Polynomial.coeff_C_mul]

/-- ORACLE: spectral-theory/PolyDivQuot.v : coeff_pmul_pmonom_l. `X^k · g` is the shift. -/
theorem coeff_pmul_pmonom_l (k : ℕ) (g : poly) (i : ℕ) :
    coeff (pmul (pmonom k) g) i = coeff (pshiftk k g) i := by
  rw [coeff_pshiftk, coeff_eq, toPoly_pmul, toPoly_pmonom, Polynomial.coeff_X_pow_mul',
    coeff_eq]
  split_ifs <;> first | rfl | omega

/-- ORACLE: spectral-theory/PolyDivQuot.v : pdivmod_coeff. `f = q·g + r` coefficientwise. -/
theorem pdivmod_coeff (g : poly) (d : ℕ) (hd : 1 ≤ d) (hg : monic g d) (n : ℕ) (f : poly)
    (hf : degle f n) (i : ℕ) :
    coeff f i = coeff (pmul (pdivmod n f g d).1 g) i + coeff (pdivmod n f g d).2 i := by
  obtain ⟨hq, hr⟩ := pdivmod_eq_divByMonic g d hd hg n f hf
  rw [coeff_eq, coeff_eq, coeff_eq, toPoly_pmul, hq, hr, ← Polynomial.coeff_add, mul_comm,
    add_comm, Polynomial.modByMonic_add_div]

/-- ORACLE: spectral-theory/PolyDivQuot.v : monic_div_monic. -/
theorem monic_div_monic (f : poly) (n : ℕ) (g : poly) (d : ℕ) (hdn : 1 ≤ d ∧ d ≤ n)
    (hf : monic f n) (hg : monic g d) : monic (pdivmod n f g d).1 (n - d) := by
  obtain ⟨hd1, hdn⟩ := hdn
  obtain ⟨-, -, hq⟩ := pdivmod_spec g d hd1 hg n f hf.2
  refine ⟨?_, hq⟩
  have hn := pdivmod_coeff g d hd1 hg n f hf.2 n
  have hrn : coeff (pdivmod n f g d).2 n = 0 :=
    (pdivmod_spec g d hd1 hg n f hf.2).2.1 n (by omega)
  have htop := coeff_pmul_top (pdivmod n f g d).1 g (n - d) d hq hg.2
  rw [show n - d + d = n by omega, hg.1, mul_one] at htop
  rw [hf.1, htop, hrn, add_zero] at hn
  exact hn.symm

/-- `monic_div_monic` in `ℤ[X]`: the quotient of monics is monic, degrees subtract. -/
theorem monic_divByMonic (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hdeg : g.natDegree ≤ f.natDegree) :
    (f /ₘ g).Monic ∧ (f /ₘ g).natDegree = f.natDegree - g.natDegree := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · have : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg h0
    subst this
    simpa using hf
  obtain ⟨lf, rfl⟩ := toPoly_surjective f
  obtain ⟨lg, rfl⟩ := toPoly_surjective g
  have hmf : monic lf (toPoly lf).natDegree := (monic_iff _ _).2 ⟨hf, rfl⟩
  have hmg : monic lg (toPoly lg).natDegree := (monic_iff _ _).2 ⟨hg, rfl⟩
  have hq := monic_div_monic lf _ lg _ ⟨hpos, hdeg⟩ hmf hmg
  rw [← (pdivmod_eq_divByMonic lg _ hpos hmg _ lf hmf.2).1]
  exact (monic_iff _ _).1 hq

end TDLean.Spectral.PolyDivQuot
