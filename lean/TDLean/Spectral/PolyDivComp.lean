/-
  TDLean.Spectral.PolyDivComp

  ORACLE: spectral-theory/PolyDivComp.v

  WHAT IS PROVED. A computable division by a monic polynomial in `ℤ[X]`, on the coefficient
  lists of `TDLean.Spectral.IntPoly`/`PolyDiv`: `pdivmod n f g d` cancels the coefficient of
  `X^n` at each step. All seven Rocq results: the degree-bound helpers (`degle_nil`,
  `degle_mono`, `degle_padd`, `degle_pscale`, `coeff_pmonom_hi`, `degle_pmonom`) and
  `pdivmod_spec`: for `g` monic of degree `d ≥ 1` and `deg f ≤ n`, `f = q·g + r` pointwise,
  `deg r ≤ d - 1`, `deg q ≤ n - d`.

  MATHLIB IDENTIFICATION (with `IntPoly.toPoly : List ℤ → ℤ[X]`). `pdivmod_eq_divByMonic`:
  under the hypotheses of `pdivmod_spec`, the algorithm computes mathlib's
  `toPoly f /ₘ toPoly g` and `toPoly f %ₘ toPoly g` (uniqueness:
  `Polynomial.div_modByMonic_unique`). It is the ℤ twin of `QPolyDiv.qdivmod_eq_divmod`.

  FINDINGS. All seven true as stated, none vacuous. Lean: `[propext, Classical.choice,
  Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.PolyDiv

namespace TDLean.Spectral.PolyDivComp

open scoped Polynomial
open TDLean.Spectral.IntPoly TDLean.Spectral.PolyDiv

/-- ORACLE: spectral-theory/PolyDivComp.v : degle_nil. -/
theorem degle_nil (n : ℕ) : degle [] n := fun i _ => by simp [coeff]

/-- ORACLE: spectral-theory/PolyDivComp.v : degle_mono. -/
theorem degle_mono (p : poly) (a b : ℕ) (h : degle p a) (hab : a ≤ b) : degle p b :=
  fun i hi => h i (by omega)

/-- ORACLE: spectral-theory/PolyDivComp.v : degle_padd. -/
theorem degle_padd (p q : poly) (n : ℕ) (hp : degle p n) (hq : degle q n) :
    degle (padd p q) n := fun i hi => by rw [coeff_padd, hp i hi, hq i hi, add_zero]

/-- ORACLE: spectral-theory/PolyDivComp.v : degle_pscale. -/
theorem degle_pscale (c : ℤ) (p : poly) (n : ℕ) (hp : degle p n) :
    degle (pscale c p) n := fun i hi => by rw [coeff_pscale, hp i hi, mul_zero]

/-- ORACLE: spectral-theory/PolyDivComp.v : coeff_pmonom_hi. -/
theorem coeff_pmonom_hi (k i : ℕ) (h : k < i) : coeff (pmonom k) i = 0 := by
  rw [coeff_eq, toPoly_pmonom, Polynomial.coeff_X_pow, if_neg (by omega)]

/-- ORACLE: spectral-theory/PolyDivComp.v : degle_pmonom. -/
theorem degle_pmonom (k : ℕ) : degle (pmonom k) k := fun i hi => coeff_pmonom_hi k i hi

/-- Rocq `pdivmod`: long division by a monic `g` of degree `d`. -/
def pdivmod : ℕ → poly → poly → ℕ → poly × poly
  | 0, f, _, _ => ([], f)
  | m + 1, f, g, d =>
    if d ≤ m + 1 then
      let c := coeff f (m + 1)
      let f' := psub f (pscale c (pshiftk (m + 1 - d) g))
      let qr := pdivmod m f' g d
      (padd qr.1 (pscale c (pmonom (m + 1 - d))), qr.2)
    else ([], f)

/-- ORACLE: spectral-theory/PolyDivComp.v : pdivmod_spec. -/
theorem pdivmod_spec (g : poly) (d : ℕ) (_hd : 1 ≤ d) (hg : monic g d) (n : ℕ) (f : poly)
    (hf : degle f n) :
    (∀ x, eval f x = eval (pdivmod n f g d).1 x * eval g x + eval (pdivmod n f g d).2 x) ∧
      degle (pdivmod n f g d).2 (d - 1) ∧ degle (pdivmod n f g d).1 (n - d) := by
  obtain ⟨hlead, hdeg⟩ := hg
  induction n generalizing f with
  | zero =>
    refine ⟨fun x => by simp [pdivmod, eval], fun i hi => hf i (by omega), degle_nil _⟩
  | succ n ih =>
    by_cases hdn : d ≤ n + 1
    · set c := coeff f (n + 1) with hc
      set f' := psub f (pscale c (pshiftk (n + 1 - d) g)) with hf'def
      have hf' : degle f' n := by
        intro i hi
        rw [hf'def, coeff_psub, coeff_pscale, coeff_pshiftk, if_neg (by omega)]
        by_cases hie : i = n + 1
        · subst hie
          rw [show n + 1 - (n + 1 - d) = d by omega, hlead, mul_one, hc, sub_self]
        · rw [hf i (by omega), hdeg _ (by omega), mul_zero, sub_zero]
      obtain ⟨hev, hr, hq⟩ := ih f' hf'
      simp only [pdivmod, if_pos hdn]
      refine ⟨fun x => ?_, hr, ?_⟩
      · rw [eval_add, eval_scale, eval_monom]
        have hfx : eval f x = eval f' x + c * (x ^ (n + 1 - d) * eval g x) := by
          rw [hf'def, eval_sub, eval_scale, eval_pshiftk]; ring
        rw [hfx, hev x]; ring
      · apply degle_padd
        · exact degle_mono _ _ _ hq (by omega)
        · exact degle_pscale _ _ _ (degle_mono _ _ _ (degle_pmonom _) (by omega))
    · simp only [pdivmod, if_neg hdn]
      refine ⟨fun x => by simp [eval], fun i hi => hf i (by omega), degle_nil _⟩

/-- The algorithm computes mathlib's `divByMonic` / `modByMonic` in `ℤ[X]`. -/
theorem pdivmod_eq_divByMonic (g : poly) (d : ℕ) (hd : 1 ≤ d) (hg : monic g d) (n : ℕ)
    (f : poly) (hf : degle f n) :
    toPoly (pdivmod n f g d).1 = toPoly f /ₘ toPoly g ∧
      toPoly (pdivmod n f g d).2 = toPoly f %ₘ toPoly g := by
  obtain ⟨hev, hr, -⟩ := pdivmod_spec g d hd hg n f hf
  obtain ⟨hmon, hgd⟩ := (monic_iff g d).1 hg
  set q := toPoly (pdivmod n f g d).1
  set r := toPoly (pdivmod n f g d).2
  have hfe : r + toPoly g * q = toPoly f := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, q, r, ← eval_eq_toPoly]
    rw [hev x]; ring
  have hrdeg : r.degree < (toPoly g).degree := by
    have : r.natDegree ≤ d - 1 := (degle_iff _ _).1 hr
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (show r.natDegree < (toPoly g).natDegree by omega))
  obtain ⟨h1, h2⟩ := Polynomial.div_modByMonic_unique q r hmon ⟨hfe, hrdeg⟩
  exact ⟨h1.symm, h2.symm⟩

end TDLean.Spectral.PolyDivComp
