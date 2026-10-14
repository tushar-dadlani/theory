/-
  TDLean.Spectral.IntervalArithFun

  ORACLE: spectral-theory/IntervalArithFun.v

  WHAT IS PROVED. A computable enclosure of `exp` at a rational point, by argument reduction
  and repeated squaring with outward dyadic rounding. All 14 Rocq results are ported:
  * plumbing: `Q2R_inject`, `pow2_pos`, `Qp2_nat`, `Qp2_pos`, `Qp2_neq0`, `Q2R_Qp2`,
    `Q2R_Qred`, `Q2R_one`;
  * outward rounding to the grid `2^{-p} ℤ`: `Qfl_le` (`⌊q 2^p⌋ / 2^p ≤ q`), `Qce_ge`, and
    `Iround_sound` (rounding only widens an interval);
  * `Iexp_base_sound`: `1 + z ≤ exp z ≤ (1 - z)⁻¹` as an enclosure, for `-1 ≤ z < 1`;
  * `Isq_iter_sound`: `m` rounded squarings of an enclosure of `x` enclose `x^(2^m)`;
  * `Iexp_pt_sound`: `Iexp_pt p m q` encloses `exp q` when `-1 ≤ q / 2^m < 1`.
  Soundness theorems are enclosure statements over `ℝ` (mathlib has no interval arithmetic);
  intervals are `IntervalArith.Itv` and `Icontains i x ↔ x ∈ Set.Icc ilo ihi`.

  MATHLIB IDENTIFICATIONS. `Qfloor`/`Qceiling` are `Int.floor`/`Int.ceil` on `ℚ`
  (`Int.floor_le`, `Int.le_ceil`); the base bounds are `Real.add_one_le_exp` and
  `ExpEnclosure.exp_le_inv1`; `exp q = (exp (q/2^m))^(2^m)` is `Real.exp_nat_mul`.
  Lean's `ℚ` is always in lowest terms (`Rat.reduced`), so Rocq's `Qred` (normalisation,
  essential there to keep denominators bounded) is the identity: `Q2R_Qred` becomes
  `num / den = q`, and `Iround` needs no `Qred`.

  FINDINGS. All 14 statements are true. The hypothesis `-1 ≤ z` of `Iexp_base_sound` (and
  hence `-1 ≤ q / 2^m` of `Iexp_pt_sound`) is never needed: `1 + z ≤ exp z` holds for all
  real `z`, and the squaring step needs no sign condition. Sharper versions without it:
  `Iexp_base_sound'`, `Iexp_pt_sound'`. `Iround` is exact on grid points
  (`Iround_of_grid`), so it does not widen intervals that are already dyadic of level `p`.
  The enclosure is kernel-computable: `exp_neg16_enclosure` (`1.1253e-7 ≤ e^{-16} ≤
  1.1254e-7`) and `exp_one_enclosure` are certified by `decide +kernel` on `Iexp_pt` plus
  soundness (no `native_decide`). Axioms: the standard three.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.ExpEnclosure
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace TDLean.Spectral.IntervalArithFun

open TDLean.Spectral.IntervalArith

/-! ## A. ℚ/ℝ plumbing -/

/-- ORACLE: spectral-theory/IntervalArithFun.v : Q2R_inject. -/
theorem Q2R_inject (z : ℤ) : (((z : ℚ)) : ℝ) = (z : ℝ) := Rat.cast_intCast z

/-- ORACLE: spectral-theory/IntervalArithFun.v : pow2_pos. -/
theorem pow2_pos (m : ℕ) : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qp2. `2^m` as a rational (exponent in `ℤ`
arithmetic, as in Rocq). -/
def Qp2 (m : ℕ) : ℚ := (((2 : ℤ) ^ m : ℤ) : ℚ)

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qp2_nat. -/
theorem Qp2_nat (m : ℕ) : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by push_cast; rfl

/-- ORACLE: spectral-theory/IntervalArithFun.v : Q2R_Qp2. -/
theorem Q2R_Qp2 (m : ℕ) : ((Qp2 m : ℚ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
  simp [Qp2]

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qp2_pos. -/
theorem Qp2_pos (m : ℕ) : 0 < ((Qp2 m : ℚ) : ℝ) := by
  rw [Q2R_Qp2]; exact_mod_cast pow2_pos m

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qp2_neq0. -/
theorem Qp2_neq0 (m : ℕ) : Qp2 m ≠ 0 := by
  have := Qp2_pos m; intro h; rw [h, Rat.cast_zero] at this; exact lt_irrefl _ this

/-! ## B. Outward dyadic rounding -/

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qfl. Round down to the grid `2^{-p} ℤ`. -/
def Qfl (p : ℕ) (q : ℚ) : ℚ := (⌊q * Qp2 p⌋ : ℚ) / Qp2 p

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qce. Round up to the grid `2^{-p} ℤ`. -/
def Qce (p : ℕ) (q : ℚ) : ℚ := (⌈q * Qp2 p⌉ : ℚ) / Qp2 p

/-- ORACLE: spectral-theory/IntervalArithFun.v : Iround. Rocq wraps each endpoint in `Qred`;
Lean's `ℚ` is always reduced, so no normalisation is needed. -/
def Iround (p : ℕ) (i : Itv) : Itv := ⟨Qfl p i.ilo, Qce p i.ihi⟩

/-- ORACLE: spectral-theory/IntervalArithFun.v : Q2R_Qred. Lean's rationals are already in
lowest terms, so `Qred q` is `q.num / q.den = q` itself. -/
theorem Q2R_Qred (q : ℚ) : (((q.num : ℚ) / q.den : ℚ) : ℝ) = (q : ℝ) := by
  rw [Rat.num_div_den]

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qfl_le. -/
theorem Qfl_le (p : ℕ) (q : ℚ) : ((Qfl p q : ℚ) : ℝ) ≤ (q : ℝ) := by
  have hP : (0 : ℚ) < Qp2 p := by exact_mod_cast Qp2_pos p
  have : Qfl p q ≤ q := by
    unfold Qfl; rw [div_le_iff₀ hP]; exact Int.floor_le _
  exact_mod_cast this

/-- ORACLE: spectral-theory/IntervalArithFun.v : Qce_ge. -/
theorem Qce_ge (p : ℕ) (q : ℚ) : (q : ℝ) ≤ ((Qce p q : ℚ) : ℝ) := by
  have hP : (0 : ℚ) < Qp2 p := by exact_mod_cast Qp2_pos p
  have : q ≤ Qce p q := by
    unfold Qce; rw [le_div_iff₀ hP]; exact Int.le_ceil _
  exact_mod_cast this

/-- ORACLE: spectral-theory/IntervalArithFun.v : Iround_sound. Outward rounding only widens. -/
theorem Iround_sound (p : ℕ) (i : Itv) (x : ℝ) (h : Icontains i x) :
    Icontains (Iround p i) x :=
  ⟨(Qfl_le p i.ilo).trans h.1, h.2.trans (Qce_ge p i.ihi)⟩

/-- `Iround` is the identity on endpoints already on the grid `2^{-p} ℤ`. -/
theorem Iround_of_grid (p : ℕ) (a b : ℤ) :
    Iround p ⟨(a : ℚ) / Qp2 p, (b : ℚ) / Qp2 p⟩ = ⟨(a : ℚ) / Qp2 p, (b : ℚ) / Qp2 p⟩ := by
  have hP := Qp2_neq0 p
  simp [Iround, Qfl, Qce, div_mul_cancel₀ _ hP]

/-! ## C. The base enclosure on a reduced argument -/

/-- ORACLE: spectral-theory/IntervalArithFun.v : Iexp_base. -/
def Iexp_base (z : ℚ) : Itv := ⟨1 + z, (1 - z)⁻¹⟩

/-- ORACLE: spectral-theory/IntervalArithFun.v : Q2R_one. -/
theorem Q2R_one : (((1 : ℚ)) : ℝ) = 1 := Rat.cast_one

/-- `Iexp_base_sound` without the unused hypothesis `-1 ≤ z`. -/
theorem Iexp_base_sound' (z : ℚ) (hhi : (z : ℝ) < 1) :
    Icontains (Iexp_base z) (Real.exp (z : ℝ)) := by
  refine ⟨?_, ?_⟩
  · simp only [Iexp_base, Rat.cast_add, Rat.cast_one]
    have := Real.add_one_le_exp (z : ℝ); linarith
  · simp only [Iexp_base, Rat.cast_inv, Rat.cast_sub, Rat.cast_one]
    exact ExpEnclosure.exp_le_inv1 _ hhi

/-- ORACLE: spectral-theory/IntervalArithFun.v : Iexp_base_sound.
`1 + z ≤ exp z ≤ (1 - z)⁻¹` for `-1 ≤ z < 1`. -/
theorem Iexp_base_sound (z : ℚ) (_hlo : -1 ≤ (z : ℝ)) (hhi : (z : ℝ) < 1) :
    Icontains (Iexp_base z) (Real.exp (z : ℝ)) :=
  Iexp_base_sound' z hhi

/-! ## D. Repeated squaring with outward rounding -/

/-- ORACLE: spectral-theory/IntervalArithFun.v : Isq_iter. -/
def Isq_iter (p : ℕ) : ℕ → Itv → Itv
  | 0, i => i
  | m + 1, i => Isq_iter p m (Iround p (Imul i i))

/-- ORACLE: spectral-theory/IntervalArithFun.v : Isq_iter_sound. -/
theorem Isq_iter_sound (p m : ℕ) (i : Itv) (x : ℝ) (h : Icontains i x) :
    Icontains (Isq_iter p m i) (x ^ (2 ^ m)) := by
  induction m generalizing i x with
  | zero => simpa [Isq_iter] using h
  | succ m ih =>
    have h2 := Iround_sound p _ _ (Imul_sound i i x x h h)
    have h3 := ih _ _ h2
    rw [Isq_iter, pow_succ', pow_mul, sq]
    exact h3

/-! ## E. The enclosure of `exp` at a rational point -/

/-- ORACLE: spectral-theory/IntervalArithFun.v : Iexp_pt. -/
def Iexp_pt (p m : ℕ) (q : ℚ) : Itv := Isq_iter p m (Iexp_base (q / Qp2 m))

/-- `Iexp_pt_sound` without the unused hypothesis `-1 ≤ q / 2^m`. -/
theorem Iexp_pt_sound' (p m : ℕ) (q : ℚ) (hhi : (q : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1) :
    Icontains (Iexp_pt p m q) (Real.exp (q : ℝ)) := by
  have hN : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast pow2_pos m
  have hz : (((q / Qp2 m : ℚ)) : ℝ) = (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    rw [Rat.cast_div, Q2R_Qp2]
  have hbase := Iexp_base_sound' (q / Qp2 m) (by rw [hz]; exact hhi)
  have H := Isq_iter_sound p m _ _ hbase
  have hexp : Real.exp (q : ℝ) = Real.exp (((q / Qp2 m : ℚ)) : ℝ) ^ (2 ^ m) := by
    rw [← Real.exp_nat_mul, hz]; congr 1; field_simp
  rw [hexp]; exact H

/-- ORACLE: spectral-theory/IntervalArithFun.v : Iexp_pt_sound.
For `-1 ≤ q / 2^m < 1`, `Iexp_pt p m q` encloses `exp q` (every rounding precision `p`). -/
theorem Iexp_pt_sound (p m : ℕ) (q : ℚ) (_hlo : -1 ≤ (q : ℝ) / ((2 ^ m : ℕ) : ℝ))
    (hhi : (q : ℝ) / ((2 ^ m : ℕ) : ℝ) < 1) :
    Icontains (Iexp_pt p m q) (Real.exp (q : ℝ)) :=
  Iexp_pt_sound' p m q hhi

/-! ## F. The enclosure runs in the kernel

`decide +kernel` evaluates `Iexp_pt` exactly over `ℚ` (no `native_decide`), and
`Iexp_pt_sound` turns the result into a theorem about `Real.exp`. At `m = 40`, `p = 60` the
argument `-16` (the Rocq header's design point) is enclosed to five significant digits. -/

/-- Kernel-evaluated: `Iexp_pt 60 40 (-16) ⊆ [1.1253e-7, 1.1254e-7]`. -/
theorem Iexp_pt_neg16_bounds :
    (1.1253e-7 : ℚ) ≤ (Iexp_pt 60 40 (-16)).ilo ∧ (Iexp_pt 60 40 (-16)).ihi ≤ 1.1254e-7 := by
  decide +kernel

/-- `1.1253e-7 ≤ exp (-16) ≤ 1.1254e-7`, certified by the enclosure. -/
theorem exp_neg16_enclosure :
    (1.1253e-7 : ℝ) ≤ Real.exp (-16) ∧ Real.exp (-16) ≤ 1.1254e-7 := by
  have h := Iexp_pt_sound' 60 40 (-16) (by
    rw [div_lt_one (by positivity)]; push_cast; linarith [pow_pos (by norm_num : (0:ℝ) < 2) 40])
  obtain ⟨lo, hi⟩ := Iexp_pt_neg16_bounds
  have lo' : ((1.1253e-7 : ℚ) : ℝ) ≤ ((Iexp_pt 60 40 (-16)).ilo : ℝ) := by exact_mod_cast lo
  have hi' : ((Iexp_pt 60 40 (-16)).ihi : ℝ) ≤ ((1.1254e-7 : ℚ) : ℝ) := by exact_mod_cast hi
  push_cast at h lo' hi'
  exact ⟨lo'.trans h.1, h.2.trans hi'⟩

/-- Kernel-evaluated: `Iexp_pt 40 20 1 ⊆ [2.71828, 2.71829]`, so `2.71828 ≤ e ≤ 2.71829`. -/
theorem exp_one_enclosure :
    (2.71828 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.71829 := by
  have hb : (2.71828 : ℚ) ≤ (Iexp_pt 40 20 1).ilo ∧ (Iexp_pt 40 20 1).ihi ≤ 2.71829 := by
    decide +kernel
  have h := Iexp_pt_sound' 40 20 1 (by
    rw [div_lt_one (by positivity)]; push_cast
    have : (2 : ℝ) ≤ 2 ^ 20 := le_self_pow₀ (by norm_num) (by norm_num)
    linarith)
  have lo' : ((2.71828 : ℚ) : ℝ) ≤ ((Iexp_pt 40 20 1).ilo : ℝ) := by exact_mod_cast hb.1
  have hi' : ((Iexp_pt 40 20 1).ihi : ℝ) ≤ ((2.71829 : ℚ) : ℝ) := by exact_mod_cast hb.2
  push_cast at h lo' hi'
  exact ⟨lo'.trans h.1, h.2.trans hi'⟩

end TDLean.Spectral.IntervalArithFun
