/-
  TDLean.Spectral.CTwistedCoeff

  ORACLE: spectral-theory/CTwistedCoeff.v

  WHAT IS PROVED. The twisted Dirichlet coefficient `χ(n) n^{−s}` (`χ = dchar p g a`), in the
  two indexings: `Gchi m = χ(m) m^{−s}` on `ℕ` and `Fchi n = χ(n.toNat) n^{−s}` on `ℤ`. All six
  Rocq results and both definitions: `Re (−s) = −Re s` (`Re_Copp_s`), `Fchi 1 = 1`
  (`Fchi_1`), `Fchi (uv) = Fchi u · Fchi v` for `u, v > 0` (`Fchi_mul`), `Fchi m = Gchi m` on
  naturals (`Fchi_nat`), the majorant `‖Gchi m‖ ≤ z (Re s) m` (`Gchi_mod_le`; `z σ 0 = 0`,
  `z σ m = m^{−σ}`), and `‖Fchi q‖ ≤ 2^{−Re s}` for `q ≥ 2`, `Re s ≥ 0` (`Fchi_mod_q0`).

  TRANSCRIPTION. Rocq's real-base power `Cpw c w = exp (w ln c)` is mathlib's `(c : ℂ) ^ w` for
  `c > 0` (`CexpFull.Cpw_eq_cpow`). At bases `≤ 0` they differ (`Cpw` gives `1`, `cpow` gives
  `0` or a branch value), but there the character factor is `χ(0) = 0`, so `Gchi`, `Fchi` stated
  with `cpow` equal the literal Rocq definitions everywhere (`Gchi_eq_coq`, `Fchi_eq_coq`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Gchi_eq_dcharMC`: `Gchi m = χ(m) / m^s` with `χ = dcharMC … : DirichletCharacter ℂ p`.
  * `Gchi_mul`: `Gchi` is completely multiplicative on all of `ℕ` (also at `0`).
  * `summable_Gchi`: for `Re s > 1`, `Σ_m Gchi m` converges absolutely (the `L(s, χ)` series),
    by the majorant `Gchi_mod_le` and `Real.summable_nat_rpow`.

  FINDINGS. All true as stated, none vacuous. `Gchi_mod_le` and `Fchi_mod_q0` need none of the
  section hypotheses (`p` prime, `g` primitive root): `‖χ(n)‖ ≤ 1` holds for every `p, g`
  (`CharModulus.Cmod_dchar_le`). The majorant is an equality off multiples of `p` (not needed).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPowMul
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.DirichletLEuler
import TDLean.Spectral.CharModulus
import TDLean.Spectral.CEulerProductFull

namespace TDLean.Spectral.CTwistedCoeff

open Complex
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC dchar_zero dchar_1)
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.Ell2Zeta (z)

variable (p g a : ℕ) (s : ℂ)

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Gchi. `Gchi m = χ(m) m^{−s}` (mathlib `cpow`). -/
noncomputable def Gchi (m : ℕ) : ℂ := dchar p g a m * (m : ℂ) ^ (-s)

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Fchi. `Fchi n = χ(n.toNat) n^{−s}` on `ℤ`. -/
noncomputable def Fchi (n : ℤ) : ℂ := dchar p g a n.toNat * (n : ℂ) ^ (-s)

/-- The literal Rocq `Gchi` (with `Cpw (INR m)`) is `Gchi`, for every `m`. -/
theorem Gchi_eq_coq (m : ℕ) : dchar p g a m * Cpw (m : ℝ) (-s) = Gchi p g a s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Gchi, dchar_zero p g a 0 (dvd_zero p)]
  · rw [Gchi, Cpw_eq_cpow (by exact_mod_cast hm)]; push_cast; rfl

/-- The literal Rocq `Fchi` (with `Cpw (IZR n)`) is `Fchi`, for every `n`. -/
theorem Fchi_eq_coq (n : ℤ) : dchar p g a n.toNat * Cpw (n : ℝ) (-s) = Fchi p g a s n := by
  rcases le_or_gt n 0 with hn | hn
  · rw [Fchi, Int.toNat_of_nonpos hn, dchar_zero p g a 0 (dvd_zero p), zero_mul, zero_mul]
  · rw [Fchi, Cpw_eq_cpow (by exact_mod_cast hn)]; push_cast; rfl

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Re_Copp_s. -/
theorem Re_Copp_s : (-s).re = -s.re := neg_re s

variable {p g}

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Fchi_1. -/
theorem Fchi_1 (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ZmodOrder.ord p g = p - 1) :
    Fchi p g a s 1 = 1 := by
  rw [Fchi, show (1 : ℤ).toNat = 1 from rfl, dchar_1 p g a hp hg hord]; simp

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Fchi_mul. Complete multiplicativity on `ℤ_{>0}`. -/
theorem Fchi_mul (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ZmodOrder.ord p g = p - 1)
    (u v : ℤ) (hu : 0 < u) (hv : 0 < v) :
    Fchi p g a s (u * v) = Fchi p g a s u * Fchi p g a s v := by
  rw [Fchi, Fchi, Fchi, Int.toNat_mul hu.le hv.le,
    DirichletLEuler.dchar_mul p g a _ _ hp hg hord]
  have h := Complex.mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ u by exact_mod_cast hu.le)
    (show (0 : ℝ) ≤ v by exact_mod_cast hv.le) (-s)
  push_cast at h ⊢
  rw [h]; ring

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Fchi_nat. -/
theorem Fchi_nat (m : ℕ) : Fchi p g a s m = Gchi p g a s m := by
  rw [Fchi, Gchi, Int.toNat_natCast]; push_cast; rfl

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Gchi_mod_le.
`‖χ(m) m^{−s}‖ ≤ z (Re s) m`; no hypothesis on `p`, `g` is needed. -/
theorem Gchi_mod_le (m : ℕ) : ‖Gchi p g a s m‖ ≤ z s.re m := by
  rw [Gchi, z, norm_mul]
  split_ifs with hm
  · subst hm; rw [dchar_zero p g a 0 (dvd_zero p), norm_zero, zero_mul]
  · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), neg_re]
    exact mul_le_of_le_one_left (by positivity) (CharModulus.Cmod_dchar_le p g a m)

/-- ORACLE: spectral-theory/CTwistedCoeff.v : Fchi_mod_q0.
`‖Fchi q‖ ≤ 2^{−Re s}` for `q ≥ 2`, `Re s ≥ 0`; no hypothesis on `p`, `g` is needed. -/
theorem Fchi_mod_q0 (hs : 0 ≤ s.re) (q : ℤ) (hq : 2 ≤ (q : ℝ)) :
    ‖Fchi p g a s q‖ ≤ (2 : ℝ) ^ (-s.re) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have e : (q : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
  rw [Fchi, norm_mul, e, Complex.norm_cpow_eq_rpow_re_of_pos hq0, neg_re]
  have hb : (q : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos two_pos hq (by linarith)
  calc ‖dchar p g a q.toNat‖ * (q : ℝ) ^ (-s.re) ≤ 1 * (q : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (CharModulus.Cmod_dchar_le p g a _) (by positivity)
    _ ≤ (2 : ℝ) ^ (-s.re) := by rw [one_mul]; exact hb

/-! ## Beyond Rocq -/

/-- `Gchi m = χ(m) / m^s` with `χ` the mathlib Dirichlet character `dcharMC`. -/
theorem Gchi_eq_dcharMC (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (m : ℕ) :
    Gchi p g a s m = dcharMC p g hp hg hord a m / (m : ℂ) ^ s := by
  rw [Gchi, dchar_eq_dcharMC p g hp hg hord, Complex.cpow_neg, div_eq_mul_inv]

/-- `Gchi` is completely multiplicative on all of `ℕ` (at `0` both sides vanish). -/
theorem Gchi_mul (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ZmodOrder.ord p g = p - 1)
    (m n : ℕ) : Gchi p g a s (m * n) = Gchi p g a s m * Gchi p g a s n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Gchi, dchar_zero p g a 0 (dvd_zero p)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Gchi, dchar_zero p g a 0 (dvd_zero p)]
  rw [← Fchi_nat, ← Fchi_nat, ← Fchi_nat, Nat.cast_mul,
    Fchi_mul a s hp hg hord _ _ (by exact_mod_cast hm) (by exact_mod_cast hn)]

/-- For `Re s > 1` the twisted series `Σ_m χ(m) m^{−s}` converges absolutely. -/
theorem summable_Gchi (hs : 1 < s.re) : Summable fun m => ‖Gchi p g a s m‖ := by
  have hz : Summable fun m : ℕ => z s.re m := by
    refine (Real.summable_nat_rpow.2 (by linarith : -s.re < -1)).of_nonneg_of_le
      (fun m => ?_) (fun m => ?_)
    · rw [z]; split_ifs <;> positivity
    · rw [z]; split_ifs <;> [positivity; exact le_rfl]
  exact hz.of_nonneg_of_le (fun _ => norm_nonneg _) (Gchi_mod_le a s)

end TDLean.Spectral.CTwistedCoeff
