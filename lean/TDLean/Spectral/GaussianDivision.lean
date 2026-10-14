/-
  TDLean.Spectral.GaussianDivision

  ORACLE: spectral-theory/GaussianDivision.v

  WHAT IS PROVED. On the Rocq Gaussian integers `ZI` (from `GaussianIntegers`, product
  `ZImul`, norm `ZInorm (-1)`): the nearest-integer quotient `znear x d = (2x + d) / (2d)` with
  `-d ≤ 2 (x - znear x d * d) ≤ d` (`znear_spec`), conjugation preserves the norm
  (`ZInorm_conj`), norm `0` forces `0` (`norm0_zero`) and `b ≠ 0 → 0 < N b` (`norm_pos`); the
  quotient `ZIdiv a b` (coordinatewise `znear` of `a · conj b` by `N b`) and remainder
  `ZImod a b = a - ZIdiv a b * b` satisfy `a = q b + r` (`ZI_div_mod`) and
  `N r < N b` for `b ≠ 0` (`ZI_euclid_norm`), bundled in `ZI_euclid`. All 7 results ported.

  MATHLIB IDENTIFICATIONS. Under `GaussianIntegers.toGaussianInt : ZI ≃ ℤ[i]`:
  * `znear x d = round (x / d : ℚ)` for `0 < d` (`znear_eq_round`; mathlib's `round` rounds
    halves up, exactly like `⌊(2x+d)/(2d)⌋`), and also for `d = 0` (both sides `0`).
  * `ZIdiv` IS mathlib's `GaussianInt` division and `ZImod` its `%`, for EVERY `b`, including
    `b = 0` (`toGaussianInt_ZIdiv`, `toGaussianInt_ZImod`). Hence `ZI_euclid_norm` is
    `GaussianInt.norm_mod_lt`, and the Euclidean domain of the Rocq file is mathlib's
    `EuclideanDomain ℤ[i]` instance (`ZI_euclid_norm_via_mathlib` re-derives it that way).

  FINDINGS. All statements are true and correctly stated; nothing vacuous. The Rocq
  construction coincides with mathlib's on the nose (same rounding convention), not just up
  to the choice of remainder. Axioms: Rocq closed; Lean `[propext, Classical.choice,
  Quot.sound]` (L1).
-/
import TDLean.Spectral.GaussianIntegers
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.Spectral.GaussianDivision

open TDLean.Spectral.GaussianIntegers

/-! ## §1 nearest-integer quotient over ℤ -/

/-- ORACLE: spectral-theory/GaussianDivision.v : znear. `round (x / d)` for `d > 0`. -/
def znear (x d : ℤ) : ℤ := (2 * x + d) / (2 * d)

/-- ORACLE: spectral-theory/GaussianDivision.v : znear_spec. -/
theorem znear_spec (x d : ℤ) (hd : 0 < d) : -d ≤ 2 * (x - znear x d * d) ∧
    2 * (x - znear x d * d) ≤ d := by
  unfold znear
  have h1 := Int.emod_add_mul_ediv (2 * x + d) (2 * d)
  have h2 := Int.emod_nonneg (2 * x + d) (show 2 * d ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * x + d) (show 0 < 2 * d by omega)
  constructor <;> nlinarith

/-- `znear` is mathlib's `round` of the rational quotient. -/
theorem znear_eq_round (x d : ℤ) (hd : 0 ≤ d) : znear x d = round ((x : ℚ) / d) := by
  rcases hd.lt_or_eq with hd | rfl
  · lift d to ℕ using hd.le
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (show (0:ℤ) < d from hd).ne'
    rw [round_eq, znear]
    have : (x : ℚ) / (d : ℤ) + 1 / 2 = ((2 * x + d : ℤ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [this, Rat.floor_intCast_div_natCast]; push_cast; rfl
  · simp [znear]

/-! ## §2 conjugate preserves the norm -/

/-- ORACLE: spectral-theory/GaussianDivision.v : ZInorm_conj. -/
theorem ZInorm_conj (a : ZI) : ZInorm (-1) (ZIconj a) = ZInorm (-1) a := by
  simp [ZInorm, ZIconj]

/-- ORACLE: spectral-theory/GaussianDivision.v : norm0_zero. -/
theorem norm0_zero (b : ZI) (h : ZInorm (-1) b = 0) : b = ZI0 := by
  rw [ZInorm_neg1] at h
  have h1 : b.zRe = 0 := by nlinarith [mul_self_nonneg b.zRe, mul_self_nonneg b.zIm]
  have h2 : b.zIm = 0 := by nlinarith [mul_self_nonneg b.zRe, mul_self_nonneg b.zIm]
  exact ZIeq _ _ h1 h2

/-- ORACLE: spectral-theory/GaussianDivision.v : norm_pos. -/
theorem norm_pos (b : ZI) (hb : b ≠ ZI0) : 0 < ZInorm (-1) b := by
  rcases (ZInorm_nonneg b).lt_or_eq with h | h
  · exact h
  · exact absurd (norm0_zero b h.symm) hb

/-! ## §3 quotient, remainder, Euclidean property -/

/-- ORACLE: spectral-theory/GaussianDivision.v : ZIdiv. -/
def ZIdiv (a b : ZI) : ZI :=
  ⟨znear (ZImul a (ZIconj b)).zRe (ZInorm (-1) b),
    znear (ZImul a (ZIconj b)).zIm (ZInorm (-1) b)⟩

/-- ORACLE: spectral-theory/GaussianDivision.v : ZImod. -/
def ZImod (a b : ZI) : ZI := ZIsub a (ZImul (ZIdiv a b) b)

/-- ORACLE: spectral-theory/GaussianDivision.v : ZI_div_mod. -/
theorem ZI_div_mod (a b : ZI) : a = ZIadd (ZImul (ZIdiv a b) b) (ZImod a b) := by
  ext <;> simp [ZIadd, ZImod, ZIsub]

/-- ORACLE: spectral-theory/GaussianDivision.v : ZI_euclid_norm. -/
theorem ZI_euclid_norm (a b : ZI) (hb : b ≠ ZI0) :
    ZInorm (-1) (ZImod a b) < ZInorm (-1) b := by
  have hd := norm_pos b hb
  set d := ZInorm (-1) b with hd_def
  set X := (ZImul a (ZIconj b)).zRe
  set Y := (ZImul a (ZIconj b)).zIm
  set qx := znear X d
  set qy := znear Y d
  -- N(r) * d = (X - qx d)^2 + (Y - qy d)^2
  have hprod : ZInorm (-1) (ZImod a b) * d =
      (X - qx * d) * (X - qx * d) + (Y - qy * d) * (Y - qy * d) := by
    simp only [hd_def, X, Y, qx, qy, ZInorm, ZImod, ZIsub, ZImul, ZImulg, ZIdiv, ZIconj]
    ring
  obtain ⟨hx1, hx2⟩ := znear_spec X d hd
  obtain ⟨hy1, hy2⟩ := znear_spec Y d hd
  have hrn := ZInorm_nonneg (ZImod a b)
  by_contra hcon
  push_neg at hcon
  have : d * d ≤ ZInorm (-1) (ZImod a b) * d := mul_le_mul_of_nonneg_right hcon hd.le
  nlinarith

/-- ORACLE: spectral-theory/GaussianDivision.v : ZI_euclid. -/
theorem ZI_euclid (a b : ZI) (hb : b ≠ ZI0) :
    a = ZIadd (ZImul (ZIdiv a b) b) (ZImod a b) ∧
    ZInorm (-1) (ZImod a b) < ZInorm (-1) b :=
  ⟨ZI_div_mod a b, ZI_euclid_norm a b hb⟩

/-! ## mathlib: this is `GaussianInt`'s Euclidean division -/

/-- `ZIdiv` is mathlib's division on `ℤ[i]`, for every `b` (including `0`). -/
theorem toGaussianInt_ZIdiv (a b : ZI) :
    toGaussianInt (ZIdiv a b) = toGaussianInt a / toGaussianInt b := by
  rw [GaussianInt.div_def]
  have hn : (toGaussianInt b).norm = ZInorm (-1) b := toGaussianInt_norm b
  have hre : (toGaussianInt a * star (toGaussianInt b)).re = (ZImul a (ZIconj b)).zRe := by
    simp [toGaussianInt, toZsqrtd, ZImul, ZImulg, ZIconj]
  have him : (toGaussianInt a * star (toGaussianInt b)).im = (ZImul a (ZIconj b)).zIm := by
    simp [toGaussianInt, toZsqrtd, ZImul, ZImulg, ZIconj]
  rw [hn, hre, him, ← znear_eq_round _ _ (ZInorm_nonneg b),
    ← znear_eq_round _ _ (ZInorm_nonneg b)]
  rfl

/-- `ZImod` is mathlib's `%` on `ℤ[i]`, for every `b`. -/
theorem toGaussianInt_ZImod (a b : ZI) :
    toGaussianInt (ZImod a b) = toGaussianInt a % toGaussianInt b := by
  rw [GaussianInt.mod_def, ← toGaussianInt_ZIdiv]
  change toZsqrtd (-1) (ZImod a b) = _
  rw [ZImod, toZsqrtd_sub, ZImul, toZsqrtd_mul]
  simp [toGaussianInt, mul_comm]

/-- `ZI_euclid_norm` re-derived from mathlib's `GaussianInt.norm_mod_lt`. -/
theorem ZI_euclid_norm_via_mathlib (a b : ZI) (hb : b ≠ ZI0) :
    ZInorm (-1) (ZImod a b) < ZInorm (-1) b := by
  have hb' : toGaussianInt b ≠ 0 := by
    intro h; apply hb
    rw [← toGaussianInt.symm_apply_apply b, h]; rfl
  rw [← toGaussianInt_norm, ← toGaussianInt_norm, toGaussianInt_ZImod]
  exact GaussianInt.norm_mod_lt _ hb'

end TDLean.Spectral.GaussianDivision
