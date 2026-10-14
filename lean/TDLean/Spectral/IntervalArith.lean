/-
  TDLean.Spectral.IntervalArith

  ORACLE: spectral-theory/IntervalArith.v

  WHAT IS PROVED. Rational intervals `Itv = (ilo, ihi) : ℚ × ℚ`, with
  `Icontains i x := ilo ≤ x ≤ ihi` read in `ℝ`, and computable `Iconst`, `Iadd`, `Ineg`,
  `Isub`, `Imul` (min/max of the four corner products, via `Qmin2`/`Qmax2` defined by a
  boolean `≤` test). All twelve Rocq results are transcribed: the `ℚ → ℝ` cast commutes with
  `Qmin2`/`Qmax2`; the four one-variable corner bounds; and soundness of every operation
  (`Iconst_sound`, `Iadd_sound`, `Ineg_sound`, `Isub_sound`, `Imul_sound`).

  MATHLIB IDENTIFICATION.
  * Rocq's `Q2R` is the ring hom `Rat.castHom ℝ`; `Rmin`/`Rmax` are `min`/`max`;
    `Qmin2 = min`, `Qmax2 = max` on `ℚ` (`Qmin2_eq_min`, `Qmax2_eq_max`).
  * `Icontains i x ↔ x ∈ Set.Icc (ilo i : ℝ) (ihi i)` (`Icontains_iff_mem_Icc`).
  * Soundness as set inclusion of the pointwise image: `Set.Icc … + Set.Icc … ⊆ Iadd`,
    `Set.image2 (·*·) … ⊆ Imul` (`Iadd_image_subset`, `Imul_image_subset`); for addition the
    enclosure is exact (`Iadd_exact`, from mathlib's `Set.Icc_add_Icc`), so `Iadd` loses
    nothing.

  FINDINGS. All twelve results are true as stated; none is vacuous. Soundness never needs
  `ilo ≤ ihi`: an ill-formed interval contains nothing, so the hypotheses already force
  well-formedness. `Qle_bool_false` is the trivial direction of totality of `≤` on `ℚ`.
  Axioms: the standard three (Rocq: classical-`Reals` axioms only).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TDLean.Spectral.IntervalArith

open Pointwise

/-- ORACLE: spectral-theory/IntervalArith.v : Itv. -/
structure Itv where
  ilo : ℚ
  ihi : ℚ

/-- ORACLE: spectral-theory/IntervalArith.v : Icontains. -/
def Icontains (i : Itv) (x : ℝ) : Prop := (i.ilo : ℝ) ≤ x ∧ x ≤ (i.ihi : ℝ)

/-- `Icontains` is membership in the real closed interval. -/
theorem Icontains_iff_mem_Icc (i : Itv) (x : ℝ) :
    Icontains i x ↔ x ∈ Set.Icc (i.ilo : ℝ) (i.ihi : ℝ) := Iff.rfl

/-- ORACLE: spectral-theory/IntervalArith.v : Qmin2. -/
def Qmin2 (a b : ℚ) : ℚ := if decide (a ≤ b) then a else b

/-- ORACLE: spectral-theory/IntervalArith.v : Qmax2. -/
def Qmax2 (a b : ℚ) : ℚ := if decide (a ≤ b) then b else a

theorem Qmin2_eq_min (a b : ℚ) : Qmin2 a b = min a b := by
  unfold Qmin2; split_ifs with h <;> simp_all [min_def]

theorem Qmax2_eq_max (a b : ℚ) : Qmax2 a b = max a b := by
  unfold Qmax2; split_ifs with h <;> simp_all [max_def]

/-- ORACLE: spectral-theory/IntervalArith.v : Qle_bool_false. -/
theorem Qle_bool_false (a b : ℚ) (h : decide (a ≤ b) = false) : b ≤ a := by
  simp only [decide_eq_false_iff_not, not_le] at h; exact h.le

/-- ORACLE: spectral-theory/IntervalArith.v : Q2R_Qmin2. -/
theorem Q2R_Qmin2 (a b : ℚ) : ((Qmin2 a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rw [Qmin2_eq_min, Rat.cast_min]

/-- ORACLE: spectral-theory/IntervalArith.v : Q2R_Qmax2. -/
theorem Q2R_Qmax2 (a b : ℚ) : ((Qmax2 a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rw [Qmax2_eq_max, Rat.cast_max]

/-- ORACLE: spectral-theory/IntervalArith.v : Iconst. -/
def Iconst (q : ℚ) : Itv := ⟨q, q⟩

/-- ORACLE: spectral-theory/IntervalArith.v : Iadd. -/
def Iadd (i j : Itv) : Itv := ⟨i.ilo + j.ilo, i.ihi + j.ihi⟩

/-- ORACLE: spectral-theory/IntervalArith.v : Ineg. -/
def Ineg (i : Itv) : Itv := ⟨-i.ihi, -i.ilo⟩

/-- ORACLE: spectral-theory/IntervalArith.v : Isub. -/
def Isub (i j : Itv) : Itv := Iadd i (Ineg j)

/-- ORACLE: spectral-theory/IntervalArith.v : Iconst_sound. -/
theorem Iconst_sound (q : ℚ) : Icontains (Iconst q) (q : ℝ) := ⟨le_rfl, le_rfl⟩

/-- ORACLE: spectral-theory/IntervalArith.v : Iadd_sound. -/
theorem Iadd_sound (i j : Itv) (x y : ℝ) (hx : Icontains i x) (hy : Icontains j y) :
    Icontains (Iadd i j) (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Icontains, Iadd, Rat.cast_add]; constructor <;> linarith

/-- ORACLE: spectral-theory/IntervalArith.v : Ineg_sound. -/
theorem Ineg_sound (i : Itv) (x : ℝ) (hx : Icontains i x) : Icontains (Ineg i) (-x) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [Icontains, Ineg, Rat.cast_neg]; constructor <;> linarith

/-- ORACLE: spectral-theory/IntervalArith.v : Isub_sound. -/
theorem Isub_sound (i j : Itv) (x y : ℝ) (hx : Icontains i x) (hy : Icontains j y) :
    Icontains (Isub i j) (x - y) := by
  rw [sub_eq_add_neg]; exact Iadd_sound _ _ _ _ hx (Ineg_sound _ _ hy)

/-- ORACLE: spectral-theory/IntervalArith.v : mul_le_max2. -/
theorem mul_le_max2 (x c d y : ℝ) (h : c ≤ y ∧ y ≤ d) : x * y ≤ max (x * c) (x * d) := by
  obtain ⟨hc, hd⟩ := h
  rcases le_or_gt 0 x with hx | hx
  · exact (mul_le_mul_of_nonneg_left hd hx).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hc hx.le).trans (le_max_left _ _)

/-- ORACLE: spectral-theory/IntervalArith.v : min_le_mul2. -/
theorem min_le_mul2 (x c d y : ℝ) (h : c ≤ y ∧ y ≤ d) : min (x * c) (x * d) ≤ x * y := by
  obtain ⟨hc, hd⟩ := h
  rcases le_or_gt 0 x with hx | hx
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc hx)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd hx.le)

/-- ORACLE: spectral-theory/IntervalArith.v : mul_le_max1. -/
theorem mul_le_max1 (a b x c : ℝ) (h : a ≤ x ∧ x ≤ b) : x * c ≤ max (a * c) (b * c) := by
  obtain ⟨ha, hb⟩ := h
  rcases le_or_gt 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_right hb hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right ha hc.le).trans (le_max_left _ _)

/-- ORACLE: spectral-theory/IntervalArith.v : min_le_mul1. -/
theorem min_le_mul1 (a b x c : ℝ) (h : a ≤ x ∧ x ≤ b) : min (a * c) (b * c) ≤ x * c := by
  obtain ⟨ha, hb⟩ := h
  rcases le_or_gt 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hc.le)

/-- ORACLE: spectral-theory/IntervalArith.v : Imul. Min/max of the four corner products. -/
def Imul (i j : Itv) : Itv :=
  let a := i.ilo; let b := i.ihi; let c := j.ilo; let d := j.ihi
  ⟨Qmin2 (Qmin2 (a * c) (a * d)) (Qmin2 (b * c) (b * d)),
   Qmax2 (Qmax2 (a * c) (a * d)) (Qmax2 (b * c) (b * d))⟩

/-- ORACLE: spectral-theory/IntervalArith.v : Imul_sound. -/
theorem Imul_sound (i j : Itv) (x y : ℝ) (hx : Icontains i x) (hy : Icontains j y) :
    Icontains (Imul i j) (x * y) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  simp only [Icontains, Imul, Q2R_Qmin2, Q2R_Qmax2, Rat.cast_mul]
  set a : ℝ := (i.ilo : ℝ); set b : ℝ := (i.ihi : ℝ)
  set c : ℝ := (j.ilo : ℝ); set d : ℝ := (j.ihi : ℝ)
  have l1 := min_le_mul1 a b x c ⟨hx1, hx2⟩
  have l2 := min_le_mul1 a b x d ⟨hx1, hx2⟩
  have l3 := min_le_mul2 x c d y ⟨hy1, hy2⟩
  have u1 := mul_le_max1 a b x c ⟨hx1, hx2⟩
  have u2 := mul_le_max1 a b x d ⟨hx1, hx2⟩
  have u3 := mul_le_max2 x c d y ⟨hy1, hy2⟩
  constructor
  · refine le_trans ?_ l3
    refine le_min (le_trans ?_ l1) (le_trans ?_ l2)
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))
    · exact le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
  · refine le_trans u3 ?_
    refine max_le (le_trans u1 ?_) (le_trans u2 ?_)
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))

/-! ## Set-level form -/

/-- The real interval an `Itv` denotes. -/
def toSet (i : Itv) : Set ℝ := Set.Icc (i.ilo : ℝ) (i.ihi : ℝ)

/-- `Iadd_sound` as an inclusion of the pointwise sum. -/
theorem Iadd_image_subset (i j : Itv) : toSet i + toSet j ⊆ toSet (Iadd i j) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact Iadd_sound i j x y hx hy

/-- Interval addition is exact (mathlib `Set.Icc_add_Icc`): no overestimation. -/
theorem Iadd_exact (i j : Itv) (hi : i.ilo ≤ i.ihi) (hj : j.ilo ≤ j.ihi) :
    toSet i + toSet j = toSet (Iadd i j) := by
  simp only [toSet, Iadd, Rat.cast_add]
  exact Set.Icc_add_Icc (by exact_mod_cast hi) (by exact_mod_cast hj)

/-- `Imul_sound` as an inclusion of the pointwise product. -/
theorem Imul_image_subset (i j : Itv) :
    Set.image2 (· * ·) (toSet i) (toSet j) ⊆ toSet (Imul i j) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact Imul_sound i j x y hx hy

end TDLean.Spectral.IntervalArith
