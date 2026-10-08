/-
  TDLean.Inference.IntRange -- the integer (int8 → int32) path for fast matmul.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  Floating point is not a ring, so `Bilinear.apply_eq_mul` says nothing about fp32/bf16.
  Integer inference IS ring arithmetic: int32 wraparound is `ZMod (2^32)`. So on this path
  the ring theorem applies verbatim -- with one catch that the ring theorem cannot see:
  a fast scheme's PRE-ADDITIONS leave the input range. `A11 + A22` of two int8 values is
  not int8, so an int8 multiplier cannot run Strassen. This file states both halves.

  1. `comb_abs_le`, `preadd_abs_le` -- a pre-addition `Σ u·A` is bounded by `‖U_t‖₁ · M`.
  2. `strassen_preadd_leaves_int8` -- and for Strassen that bound is attained outside int8.
  3. `naive2_preadd_l1` -- the schoolbook scheme has `‖U_t‖₁ = 1`: it never leaves int8.
  4. `apply_zmod` / `int32_lift_unique` -- with int32 wraparound the scheme is exact mod
     2³², and when the true entry fits in int32 the wrapped value determines it.
-/
import TDLean.Inference.Bilinear
import TDLean.Inference.Cost
import Mathlib.Data.ZMod.Basic

namespace TDLean.Inference

open Finset

/-! ## 1. Pre-additions grow the input range -/

/-- `|Σ c·A| ≤ (Σ |c|) · M` when every `|A i j| ≤ M`. -/
theorem comb_abs_le {n m : ℕ} (c A : Fin n → Fin m → ℤ) (M : ℤ)
    (hA : ∀ i j, |A i j| ≤ M) :
    |∑ i, ∑ j, c i j * A i j| ≤ (∑ i, ∑ j, |c i j|) * M := by
  calc |∑ i, ∑ j, c i j * A i j|
      ≤ ∑ i, |∑ j, c i j * A i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i j * A i j| := sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i j| * M := by
        gcongr with i _ j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |c i j|) * M := by simp [sum_mul]

/-- The left pre-addition of term `t` of any scheme, on inputs bounded by `M`, is bounded
    by `‖U_t‖₁ · M`. With `M = 128` (int8) a multiplier input needs `‖U_t‖₁ · 128`. -/
theorem preadd_abs_le {n m p r : ℕ} (alg : Bilinear n m p r) (t : Fin r)
    (A : Matrix (Fin n) (Fin m) ℤ) (M : ℤ) (hA : ∀ i j, |A i j| ≤ M) :
    |∑ i, ∑ j, alg.U t i j • A i j| ≤ (∑ i, ∑ j, |alg.U t i j|) * M := by
  simpa only [smul_eq_mul] using comb_abs_le (alg.U t) A M hA

/-- Strassen's first product needs `A₁₁ + A₂₂`: two int8 values whose sum is 254. -/
theorem strassen_preadd_leaves_int8 :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, -128 ≤ A i j ∧ A i j ≤ 127) ∧
      127 < ∑ i, ∑ j, Bilinear.strassen.U 0 i j • A i j := by
  refine ⟨fun _ _ => 127, fun _ _ => by norm_num, ?_⟩
  simp [Fin.sum_univ_two, Bilinear.strassen]

/-- The schoolbook scheme picks out a single entry per product: `‖U_t‖₁ = 1`, so it never
    leaves the input range. That is the property every faster scheme gives up. -/
theorem naive2_preadd_l1 (t : Fin 8) : ∑ i, ∑ j, |Bilinear.naive2.U t i j| = 1 := by
  fin_cases t <;> simp [Fin.sum_univ_two, Bilinear.naive2]

/-! ## 2. int32 wraparound is a ring: exact mod 2³² -/

/-- Any Brent-valid scheme computes `A * B` exactly in `ZMod (2^32)` -- int32 arithmetic
    with wraparound -- however much the intermediates overflow. -/
theorem apply_zmod {n m p r : ℕ} (alg : Bilinear n m p r) (h : alg.Brent)
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin p) ℤ) :
    alg.apply (A.map (Int.cast : ℤ → ZMod (2 ^ 32))) (B.map Int.cast)
      = (A * B).map Int.cast := by
  rw [Bilinear.apply_eq_mul alg h]
  ext a b
  simp [Matrix.mul_apply]

/-- When the true entry fits in int32, the wrapped value determines it: any `|x| < 2³¹`
    congruent to it mod 2³² IS it. (CRT uniqueness from `Cost.lean`, one modulus.) -/
theorem int32_lift_unique (x y : ℤ) (hx : |x| < 2 ^ 31) (hy : |y| < 2 ^ 31)
    (h : (x : ZMod (2 ^ 32)) = (y : ZMod (2 ^ 32))) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff] at h
  refine rns_determines ({()} : Finset Unit) (fun _ => (2 : ℤ) ^ 32) (by simp)
    (2 ^ 31 - 1) x y (by linarith [Int.lt_iff_add_one_le.mp hx])
    (by linarith [Int.lt_iff_add_one_le.mp hy]) (by norm_num) ?_
  intro _ _
  exact_mod_cast h

/-- Together: run any Brent-valid scheme in int32 with wraparound; if the true product
    entry fits in int32, an int32 value matching the wrapped result is the true entry. -/
theorem scheme_int32_exact {n m p r : ℕ} (alg : Bilinear n m p r) (h : alg.Brent)
    (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin p) ℤ) (a : Fin n) (b : Fin p)
    (x : ℤ) (hx : |x| < 2 ^ 31) (htrue : |(A * B) a b| < 2 ^ 31)
    (hwrap : (x : ZMod (2 ^ 32)) =
      alg.apply (A.map (Int.cast : ℤ → ZMod (2 ^ 32))) (B.map Int.cast) a b) :
    x = (A * B) a b := by
  rw [apply_zmod alg h] at hwrap
  exact int32_lift_unique x _ hx htrue hwrap

end TDLean.Inference
