/-
  TDLean.Spectral.RiemannSumGeneral

  ORACLE: spectral-theory/RiemannSumGeneral.v

  WHAT IS PROVED. For `f` continuous at every point of `[0, 1]` (Rocq's section hypothesis
  `Hc`), the left Riemann sums `Rsum f N = N⁻¹ Σ_{j<N} f (j/N)` (`PrimorialRiemann.Rsum`)
  converge to `∫₀¹ f`: along `N = m + 1` (`riemann_sum_cv`) and along the grid sizes
  `nprimorial Q k = Π_{i<k} Q i`, `Q i ≥ 2` (`riemann_grid_cv`). All twenty Rocq results are
  ported with their names: the partial-sum lemmas (`psum_*`, `sum_f_R0_psum`), the grid
  points (`xk_*`), `f_int`, the interval integral `iv` on `[a, b] ⊆ [0, 1]` with `iv_val`,
  `iv_same`, `iv_add`, `partition_additive`, the per-cell bound `cell_bound`, uniform
  continuity `unif`, and `riemann_sum_step`.

  TRANSCRIPTION. `continuity_pt` is `CoqReals.continuity_pt` (= `ContinuousAt`), `Un_cv` is
  `CoqReals.Un_cv`, `sum_f_R0` is `CoqReals.sum_f_R0`. Rocq's `iv a b` is the Riemann integral
  of the witness `f_int a b`; here it is `∫ x in a..b, f x`, and `iv_val` proves it equals
  `RiemannInt pr` for EVERY Rocq witness `pr` (`RiemannInt.RiemannInt_eq`), in particular for
  `f_int` (`iv_val_f_int`).

  NEW BRIDGE. `riemann_integrable_of_continuousOn`: a function continuous on `[a, b]` has a
  Rocq `Riemann_integrable` witness (Rocq stdlib's `continuity_implies_RiemannInt`), built
  from the step function "value at the left grid point" on a uniform partition, with mesh
  below the uniform-continuity modulus. This is the converse direction, for continuous
  functions, of the one-way bridge `Riemann_integrable.intervalIntegrable` (DICTIONARY), and
  is what `f_int` needs.

  MATHLIB IDENTIFICATIONS. `riemann_sum_tendsto`: `Rsum f (m+1) → ∫ x in 0..1, f x` as a
  `Tendsto`; `riemann_sum_tendsto_of_tendsto`: along any grid sizes `u k → ∞`; `unif` is
  Heine–Cantor (`IsCompact.uniformContinuousOn_of_continuous`); `iv_add` is
  `intervalIntegral.integral_add_adjacent_intervals`; `cell_bound` is
  `intervalIntegral.norm_integral_le_of_norm_le_const`. `riemann_grid_cv_coq` states the grid
  result with Rocq's `RiemannInt`, any witness.

  FINDINGS. All twenty true as stated; none vacuous. The hypothesis `Hc` (continuity at `0`
  and `1` from both sides) is used only through `ContinuousOn f [0, 1]`
  (`continuousOn_of_Hc`), which is weaker. As in `PrimorialRiemann`, the primorial grid is an
  arbitrary sequence of sizes tending to infinity; nothing here involves primes or ζ. The
  hypothesis `0 ≤ eps` of `cell_bound` is not used. Lean: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.PrimorialRiemann
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Order.Floor

namespace TDLean.Spectral.RiemannSumGeneral

open Finset Filter Topology Set TDLean.Spectral.CoqReals TDLean.Spectral.RiemannInt

/-! ## Continuous functions are Rocq-Riemann integrable -/

section Construct

/-- The left grid point below `t` for mesh `h` starting at `a`. -/
noncomputable def gridPt (a h t : ℝ) : ℝ := a + h * ⌊(t - a) / h⌋

theorem gridPt_props {a b t : ℝ} (N : ℕ) (hab : a ≤ b) (ht : t ∈ Icc a b) :
    a ≤ gridPt a ((b - a) / (N + 1)) t ∧ gridPt a ((b - a) / (N + 1)) t ≤ t ∧
      t - gridPt a ((b - a) / (N + 1)) t ≤ (b - a) / (N + 1) := by
  set h := (b - a) / (N + 1) with hh
  have hN : (0 : ℝ) < N + 1 := by positivity
  rcases eq_or_lt_of_le hab with hab' | hab'
  · subst hab'
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    simp [gridPt, hh]
  · have hpos : 0 < h := div_pos (by linarith) hN
    have hq : 0 ≤ (t - a) / h := div_nonneg (by linarith [ht.1]) hpos.le
    have h1 : (0 : ℝ) ≤ ⌊(t - a) / h⌋ := by exact_mod_cast Int.floor_nonneg.mpr hq
    have h2 : (⌊(t - a) / h⌋ : ℝ) ≤ (t - a) / h := Int.floor_le _
    have h3 : (t - a) / h < ⌊(t - a) / h⌋ + 1 := Int.lt_floor_add_one _
    have e : h * ((t - a) / h) = t - a := by field_simp
    refine ⟨?_, ?_, ?_⟩ <;> simp only [gridPt]
    · nlinarith
    · nlinarith
    · nlinarith

theorem getD_ofFn {n : ℕ} (g : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (List.ofFn g).getD i 0 = g ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The step function `f (left grid point)` on the uniform partition of `[a, b]` into
`N + 1` cells. -/
noncomputable def gridStep (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (N : ℕ) : StepFun a b where
  fe t := f (gridPt a ((b - a) / (N + 1)) t)
  subdivision := List.ofFn fun i : Fin (N + 2) => a + (i : ℝ) * ((b - a) / (N + 1))
  subdivision_val := List.ofFn fun i : Fin (N + 1) => f (a + (i : ℝ) * ((b - a) / (N + 1)))
  pre := by
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hh : 0 ≤ (b - a) / (N + 1) := div_nonneg (by linarith) hN.le
    refine ⟨fun i hi => ?_, ?_, ?_, by simp, fun i hi x hx => ?_⟩
    · simp only [List.length_ofFn] at hi
      simp only [pos_Rl, getD_ofFn (n := N + 2) _ i (by omega),
        getD_ofFn (n := N + 2) _ (i + 1) (by omega)]
      push_cast; nlinarith
    · simp [pos_Rl, min_eq_left hab]
    · rw [max_eq_right hab, List.length_ofFn, show N + 2 - 1 = N + 1 by omega, pos_Rl,
        getD_ofFn (n := N + 2) _ (N + 1) (by omega)]
      push_cast; field_simp; ring
    · simp only [List.length_ofFn] at hi
      simp only [pos_Rl, getD_ofFn (n := N + 2) _ i (by omega),
        getD_ofFn (n := N + 2) _ (i + 1) (by omega), getD_ofFn (n := N + 1) _ i (by omega)]
        at hx ⊢
      push_cast at hx
      obtain ⟨hx1, hx2⟩ := hx
      have hpos : 0 < (b - a) / (N + 1) := by
        rcases eq_or_lt_of_le hh with h0 | h0
        · rw [← h0] at hx1 hx2; linarith
        · exact h0
      congr 1
      simp only [gridPt]
      have hfl : ⌊(x - a) / ((b - a) / (N + 1))⌋ = i := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hpos]; push_cast; linarith
        · rw [div_lt_iff₀ hpos]; push_cast; linarith
      rw [hfl]; push_cast; ring

/-- A function continuous on `[a, b]` is Riemann integrable in Rocq's sense (Rocq stdlib
`continuity_implies_RiemannInt`). -/
noncomputable def riemann_integrable_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : Riemann_integrable f a b := fun ε hε =>
  have hη : 0 < ε / (2 * (b - a + 1)) := div_pos hε (by linarith)
  have hu := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) _ hη
  let δ := Classical.choose hu
  let N := ⌈(b - a) / δ⌉₊
  ⟨(gridStep f a b hab N, constStep (ε / (2 * (b - a + 1))) a b), by
    obtain ⟨hδ, hδf⟩ := Classical.choose_spec hu
    intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    obtain ⟨g1, g2, g3⟩ := gridPt_props N hab ht
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hlt : (b - a) / (N + 1) < δ := by
      rw [div_lt_iff₀ hN]
      have := Nat.le_ceil ((b - a) / δ)
      rw [div_le_iff₀ hδ] at this
      nlinarith
    have hd := hδf t ht _ ⟨g1, g2.trans ht.2⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq] at hd
    exact hd.le, by
    rw [RiemannInt_SF_const, abs_of_nonneg (mul_nonneg hη.le (by linarith))]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith⟩

end Construct

/-! ## Partial sums and grid points -/

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : psum. `∑_{j<k} g j`. -/
def psum (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => psum g k + g k

theorem psum_eq_sum (g : ℕ → ℝ) (k : ℕ) : psum g k = ∑ j ∈ range k, g j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [psum, ih, sum_range_succ]

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : sum_f_R0_psum. -/
theorem sum_f_R0_psum (g : ℕ → ℝ) (m : ℕ) : sum_f_R0 g m = psum g (m + 1) := by
  rw [sum_f_R0_eq, psum_eq_sum]

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : psum_le. -/
theorem psum_le (g h : ℕ → ℝ) (k : ℕ) (H : ∀ j, j < k → g j ≤ h j) : psum g k ≤ psum h k := by
  rw [psum_eq_sum, psum_eq_sum]
  exact sum_le_sum fun j hj => H j (mem_range.mp hj)

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : psum_const. -/
theorem psum_const (c : ℝ) (k : ℕ) : psum (fun _ => c) k = k * c := by
  simp [psum_eq_sum]

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : psum_Rabs_triang. -/
theorem psum_Rabs_triang (g : ℕ → ℝ) (k : ℕ) : |psum g k| ≤ psum (fun j => |g j|) k := by
  rw [psum_eq_sum, psum_eq_sum]; exact abs_sum_le_sum_abs _ _

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : psum_scal. -/
theorem psum_scal (a : ℝ) (g : ℕ → ℝ) (k : ℕ) : a * psum g k = psum (fun j => a * g j) k := by
  rw [psum_eq_sum, psum_eq_sum, mul_sum]

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : psum_minus. -/
theorem psum_minus (g h : ℕ → ℝ) (k : ℕ) :
    psum g k - psum h k = psum (fun j => g j - h j) k := by
  rw [psum_eq_sum, psum_eq_sum, psum_eq_sum, sum_sub_distrib]

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : xk_nonneg. -/
theorem xk_nonneg (N k : ℕ) (_hN : 0 < N) : 0 ≤ (k : ℝ) / N := by positivity

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : xk_mono. -/
theorem xk_mono (N j : ℕ) (_hN : 0 < N) : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by
  gcongr; linarith

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : xk_le1. -/
theorem xk_le1 (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) : (k : ℝ) / N ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast hk

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : xk_diff. -/
theorem xk_diff (N j : ℕ) (hN : 0 < N) : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = (N : ℝ)⁻¹ := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast; field_simp; ring

/-! ## The integral over subintervals of `[0, 1]` -/

section RS

variable (f : ℝ → ℝ) (Hc : ∀ x, 0 ≤ x ∧ x ≤ 1 → continuity_pt f x)

include Hc in
/-- The hypothesis gives continuity on `[0, 1]` (it is stronger: two-sided at `0` and `1`). -/
theorem continuousOn_of_Hc : ContinuousOn f (Icc 0 1) := fun x hx =>
  ((continuity_pt_iff f x).mp (Hc x hx)).continuousWithinAt

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : f_int. A Rocq `Riemann_integrable` witness,
built from uniform continuity (`riemann_integrable_of_continuousOn`). -/
noncomputable def f_int (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hb : b ≤ 1) :
    Riemann_integrable f a b :=
  riemann_integrable_of_continuousOn Hab
    ((continuousOn_of_Hc f Hc).mono (Icc_subset_Icc Ha Hb))

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : iv. `∫_a^b f` for `0 ≤ a ≤ b ≤ 1`, else
`0` (Rocq: the Riemann integral of the witness `f_int`; by `iv_val` every witness gives the
same value, so the Lebesgue integral is used here). -/
noncomputable def iv (a b : ℝ) : ℝ :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 then ∫ x in a..b, f x else 0

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : iv_val. For every Rocq witness. -/
theorem iv_val (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hb : b ≤ 1)
    (pr : Riemann_integrable f a b) : iv f a b = RiemannInt pr := by
  rw [iv, if_pos ⟨Ha, Hab, Hb⟩, RiemannInt_eq]

/-- `iv_val` at Rocq's own witness `f_int`. -/
theorem iv_val_f_int (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hb : b ≤ 1) :
    iv f a b = RiemannInt (f_int f Hc a b Ha Hab Hb) :=
  iv_val f a b Ha Hab Hb _

/-- ORACLE: spectral-theory/RiemannSumGeneral.v : iv_same. -/
theorem iv_same (a : ℝ) (Ha : 0 ≤ a) (Ha1 : a ≤ 1) : iv f a a = 0 := by
  rw [iv, if_pos ⟨Ha, le_rfl, Ha1⟩, intervalIntegral.integral_same]

include Hc in
theorem intervalIntegrable_of_Hc {a b : ℝ} (Ha : 0 ≤ a) (Hab : a ≤ b) (Hb : b ≤ 1) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ((continuousOn_of_Hc f Hc).mono (by rw [uIcc_of_le Hab]; exact Icc_subset_Icc Ha Hb))
    |>.intervalIntegrable

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : iv_add. -/
theorem iv_add (a b c : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hbc : b ≤ c) (Hc1 : c ≤ 1) :
    iv f a c = iv f a b + iv f b c := by
  rw [iv, iv, iv, if_pos ⟨Ha, Hab.trans Hbc, Hc1⟩, if_pos ⟨Ha, Hab, Hbc.trans Hc1⟩,
    if_pos ⟨Ha.trans Hab, Hbc, Hc1⟩, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_Hc f Hc Ha Hab (Hbc.trans Hc1))
      (intervalIntegrable_of_Hc f Hc (Ha.trans Hab) Hbc Hc1)]

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : partition_additive. -/
theorem partition_additive (N : ℕ) (HN : 1 ≤ N) (k : ℕ) (hk : k ≤ N) :
    iv f 0 ((k : ℝ) / N) = psum (fun j => iv f ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) k := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_div, psum]; exact iv_same f 0 le_rfl zero_le_one
  | succ k ih =>
    rw [psum, ← ih (by omega)]
    exact iv_add f Hc _ _ _ le_rfl (xk_nonneg N k HN) (xk_mono N k HN) (xk_le1 N _ HN hk)

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : cell_bound. -/
theorem cell_bound (a b eps : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hb : b ≤ 1) (_Heps : 0 ≤ eps)
    (Hmod : ∀ y, a ≤ y ∧ y ≤ b → |f y - f a| ≤ eps) :
    |iv f a b - (b - a) * f a| ≤ eps * (b - a) := by
  rw [iv, if_pos ⟨Ha, Hab, Hb⟩]
  have hfi := intervalIntegrable_of_Hc f Hc Ha Hab Hb
  have hdiff : (∫ x in a..b, f x) - (b - a) * f a = ∫ x in a..b, (f x - f a) := by
    rw [intervalIntegral.integral_sub hfi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hdiff]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (C := eps)
    (f := fun x => f x - f a) (a := a) (b := b) (fun x hx => by
      rw [uIoc_of_le Hab] at hx
      exact Hmod x ⟨hx.1.le, hx.2⟩)
  rwa [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : unif. Uniform continuity on `[0, 1]`
(Heine–Cantor: `IsCompact.uniformContinuousOn_of_continuous`). -/
theorem unif (eps : ℝ) (heps : 0 < eps) : ∃ delta, 0 < delta ∧
    ∀ x y, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → |x - y| < delta → |f x - f y| < eps := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_of_Hc f Hc)) eps heps
  exact ⟨δ, hδ, fun x y hx hy hxy => h x hx y hy hxy⟩

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : riemann_sum_step. -/
theorem riemann_sum_step (m : ℕ) (eps : ℝ) (Heps : 0 ≤ eps)
    (Hmod : ∀ j, j < m + 1 → ∀ y, (j : ℝ) / (m + 1 : ℕ) ≤ y ∧ y ≤ ((j + 1 : ℕ) : ℝ) / (m + 1 : ℕ) →
      |f y - f ((j : ℝ) / (m + 1 : ℕ))| ≤ eps) :
    |iv f 0 1 - PrimorialRiemann.Rsum f (m + 1)| ≤ eps := by
  set N := m + 1 with hNdef
  have HN : 0 < N := Nat.succ_pos m
  have HN0 : (0 : ℝ) < N := by exact_mod_cast HN
  have hpart := partition_additive f Hc N HN N le_rfl
  rw [div_self HN0.ne'] at hpart
  have hR : PrimorialRiemann.Rsum f N = psum (fun j => (N : ℝ)⁻¹ * f ((j : ℝ) / N)) N := by
    rw [PrimorialRiemann.Rsum_eq, psum_eq_sum, mul_sum]
  rw [hpart, hR, psum_minus]
  refine (psum_Rabs_triang _ _).trans ?_
  refine (psum_le _ (fun _ => eps * (N : ℝ)⁻¹) N fun j hj => ?_).trans ?_
  · rw [← xk_diff N j HN]
    exact cell_bound f Hc _ _ eps (xk_nonneg N j HN) (xk_mono N j HN) (xk_le1 N _ HN hj) Heps
      (Hmod j hj)
  · rw [psum_const]; field_simp; rfl

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : riemann_sum_cv. The left Riemann sums of a
continuous `f` converge to `∫₀¹ f` (Rocq's `Un_cv`). -/
theorem riemann_sum_cv : Un_cv (fun m => PrimorialRiemann.Rsum f (m + 1)) (iv f 0 1) := by
  intro eps heps
  obtain ⟨δ, hδ, hmod⟩ := unif f Hc (eps / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt δ⁻¹
  refine ⟨M, fun n hn => ?_⟩
  rw [abs_sub_comm]
  refine lt_of_le_of_lt (riemann_sum_step f Hc n (eps / 2) (by linarith) ?_) (by linarith)
  intro j hj y hy
  have HSn : 0 < n + 1 := Nat.succ_pos n
  have ha0 := xk_nonneg (n + 1) j HSn
  have ha1 := xk_le1 (n + 1) j HSn hj.le
  have hb1 := xk_le1 (n + 1) (j + 1) HSn hj
  have hdiff := xk_diff (n + 1) j HSn
  have hsmall : ((n + 1 : ℕ) : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ (by positivity) hδ]
    calc δ⁻¹ < M := hM
      _ ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ n + 1)
  refine (hmod y _ ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨ha0, ha1⟩ ?_).le
  rw [abs_of_nonneg (by linarith [hy.1])]
  linarith [hy.2]

include Hc in
/-- `riemann_sum_cv` over mathlib: `Rsum f (m+1) → ∫₀¹ f`. -/
theorem riemann_sum_tendsto :
    Tendsto (fun m : ℕ => PrimorialRiemann.Rsum f (m + 1)) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have h := (Un_cv_iff _ _).mp (riemann_sum_cv f Hc)
  rwa [iv, if_pos ⟨le_rfl, zero_le_one, le_rfl⟩] at h

include Hc in
/-- Any grid size tending to infinity: `Rsum f (u k) → ∫₀¹ f`. -/
theorem riemann_sum_tendsto_of_tendsto (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    Tendsto (fun k => PrimorialRiemann.Rsum f (u k)) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have h1 : Tendsto (fun k => u k - 1) atTop atTop :=
    tendsto_sub_atTop_nat 1 |>.comp hu
  refine ((riemann_sum_tendsto f Hc).comp h1).congr' ?_
  filter_upwards [hu.eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply, Nat.sub_add_cancel hk]

include Hc in
/-- ORACLE: spectral-theory/RiemannSumGeneral.v : riemann_grid_cv. -/
theorem riemann_grid_cv (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i) :
    Un_cv (fun k => PrimorialRiemann.Rsum f (PrimorialRiemann.nprimorial Q k)) (iv f 0 1) := by
  rw [Un_cv_iff, iv, if_pos ⟨le_rfl, zero_le_one, le_rfl⟩]
  refine riemann_sum_tendsto_of_tendsto f Hc _ ?_
  have := PrimorialRiemann.nprimorial_cv_infty Q HQ
  exact tendsto_natCast_atTop_iff.mp this

include Hc in
/-- `riemann_grid_cv` with Rocq's Riemann integral, for every integrability witness. -/
theorem riemann_grid_cv_coq (Q : ℕ → ℕ) (HQ : ∀ i, 2 ≤ Q i) (pr : Riemann_integrable f 0 1) :
    Un_cv (fun k => PrimorialRiemann.Rsum f (PrimorialRiemann.nprimorial Q k)) (RiemannInt pr) := by
  rw [← iv_val f 0 1 le_rfl zero_le_one le_rfl pr]; exact riemann_grid_cv f Hc Q HQ

end RS

end TDLean.Spectral.RiemannSumGeneral
