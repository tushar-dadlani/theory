/-
  TDLean.Spectral.SqrtSumAsym

  ORACLE: spectral-theory/SqrtSumAsym.v

  WHAT IS PROVED. With `Sq N = ∑_{n=1}^{N+1} 1/√n` there is a constant `Csq` such that
  `|Sq N − 2√(N+1) − Csq| ≤ 2/√(N+1)` for every `N` (`sqrt_sum_asym`). Route, as in Coq,
  by telescoping only: `dt k = 1/√(k+1) − 2(√(k+1) − √k)` has `|dt k| ≤ bt k =
  1/((k+1)√(k+1))`, `bt k ≤ 2(1/√k − 1/√(k+1))` for `k ≥ 1`, so `∑ dt` converges to `Csq`
  with tail `≤ 2/√(N+1)`. Generic lemmas (telescoping, tail majorant, limits of shifts,
  constants and absolute values) are transcribed as stated.

  TRANSCRIPTION. `sum_f_R0` ↦ `CoqReals.sum_f_R0` (`= ∑ i ∈ range (N+1)`,
  `CoqReals.sum_f_R0_eq`); `Un_cv u l` ↦ `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`);
  `INR (S k)` ↦ `(k : ℝ) + 1`; `/ x` ↦ `x⁻¹` (both `0` at `0`). The Coq `sig` types
  `bt_cv`, `dtcv` become `∃`/`tsum`: `Csq := ∑' k, dt k` (the series is absolutely
  summable, `summable_dt`), so it is the same number as Coq's `proj1_sig dtcv`.

  MATHLIB IDENTIFICATIONS. `cv_shift`, `cv_const`, `cv_Rabs` are `Tendsto.comp
  (tendsto_add_atTop …)`, `tendsto_const_nhds`, `Tendsto.abs`; `Csq_cv` is
  `Summable.hasSum.tendsto_sum_nat`; `summable_bt` also follows from
  `Real.summable_nat_rpow_inv` at exponent `3/2`.

  FINDINGS. All statements true as stated. The constant `Csq` is `ζ(1/2)` (≈ −1.4604);
  this identification is NOT proved here (the continuation exists in the repo,
  `ZetaContinuation` / `TDLean.Zeta.zetaCont`, but the link at `s = 1/2` is not made).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TDLean.Spectral.SqrtSumAsym

open Filter Topology Finset Real TDLean.Spectral.CoqReals

/-! ## Part A: generic facts about `sum_f_R0` -/

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sum_tel_up. -/
theorem sum_tel_up (u : ℕ → ℝ) (N : ℕ) :
    sum_f_R0 (fun k => u (k + 1) - u k) N = u (N + 1) - u 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_f_R0, ih]; ring

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sum_tel_down. -/
theorem sum_tel_down (u : ℕ → ℝ) (N : ℕ) :
    sum_f_R0 (fun k => u k - u (k + 1)) N = u 0 - u (N + 1) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_f_R0, ih]; ring

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sum_diff_maj. The majorant is only needed
  beyond `N`. -/
theorem sum_diff_maj (a b : ℕ → ℝ) (N j : ℕ) (h : ∀ k, N < k → |a k| ≤ b k) :
    |sum_f_R0 a (N + j) - sum_f_R0 a N| ≤ sum_f_R0 b (N + j) - sum_f_R0 b N := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, sum_f_R0, sum_f_R0]
    calc |sum_f_R0 a (N + j) + a (N + j + 1) - sum_f_R0 a N|
        = |(sum_f_R0 a (N + j) - sum_f_R0 a N) + a (N + j + 1)| := by ring_nf
      _ ≤ |sum_f_R0 a (N + j) - sum_f_R0 a N| + |a (N + j + 1)| := abs_add_le _ _
      _ ≤ _ := by linarith [h (N + j + 1) (by omega)]

/-- ORACLE: spectral-theory/SqrtSumAsym.v : cv_shift. -/
theorem cv_shift (u : ℕ → ℝ) (C : ℝ) (N : ℕ) (h : Tendsto u atTop (𝓝 C)) :
    Tendsto (fun j => u (N + j)) atTop (𝓝 C) :=
  ((tendsto_add_atTop_iff_nat N).mpr h).congr fun j => by rw [add_comm]

/-- ORACLE: spectral-theory/SqrtSumAsym.v : cv_const. -/
theorem cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/SqrtSumAsym.v : cv_Rabs. -/
theorem cv_Rabs (u : ℕ → ℝ) (l : ℝ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => |u n|) atTop (𝓝 |l|) := h.abs

/-! ## Part B: the two algebraic identities -/

/-- ORACLE: spectral-theory/SqrtSumAsym.v : dt_key. -/
theorem dt_key (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hd : a * a - b * b = 1) :
    a⁻¹ - 2 * (a - b) = -(a * ((a + b) * (a + b)))⁻¹ := by
  have hc : 0 < a + b := by linarith
  have hsub : a - b = (a + b)⁻¹ := by
    field_simp; linarith
  rw [hsub]
  field_simp
  nlinarith

/-- ORACLE: spectral-theory/SqrtSumAsym.v : inv_diff_key. -/
theorem inv_diff_key (a b : ℝ) (hb : 0 < b) (ha : 0 < a) (hd : a * a - b * b = 1) :
    b⁻¹ - a⁻¹ = ((a + b) * (a * b))⁻¹ := by
  field_simp
  linarith

/-! ## Part C: the three sequences -/

/-- ORACLE: spectral-theory/SqrtSumAsym.v : st. `1/√(k+1)`. -/
noncomputable def st (k : ℕ) : ℝ := (√((k : ℝ) + 1))⁻¹

/-- ORACLE: spectral-theory/SqrtSumAsym.v : Sq. `∑_{n=1}^{N+1} 1/√n`. -/
noncomputable def Sq (N : ℕ) : ℝ := sum_f_R0 st N

/-- ORACLE: spectral-theory/SqrtSumAsym.v : dt. -/
noncomputable def dt (k : ℕ) : ℝ := st k - 2 * (√((k : ℝ) + 1) - √(k : ℝ))

/-- ORACLE: spectral-theory/SqrtSumAsym.v : bt. -/
noncomputable def bt (k : ℕ) : ℝ := (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹

/-- ORACLE: spectral-theory/SqrtSumAsym.v : Btel. -/
noncomputable def Btel (k : ℕ) : ℝ := 2 * ((√(k : ℝ))⁻¹ - (√((k : ℝ) + 1))⁻¹)

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sqrtS_pos. -/
theorem sqrtS_pos (k : ℕ) : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)

/-- ORACLE: spectral-theory/SqrtSumAsym.v : Sq_tel. -/
theorem Sq_tel (N : ℕ) : sum_f_R0 dt N = Sq N - 2 * √((N : ℝ) + 1) := by
  induction N with
  | zero => simp [sum_f_R0, Sq, dt]
  | succ N ih =>
    rw [sum_f_R0, ih, Sq, Sq, sum_f_R0, dt]
    push_cast
    ring

/-- ORACLE: spectral-theory/SqrtSumAsym.v : dt_bound. -/
theorem dt_bound (k : ℕ) : |dt k| ≤ bt k := by
  set a := √((k : ℝ) + 1) with ha_def
  set b := √(k : ℝ) with hb_def
  have ha : 0 < a := sqrtS_pos k
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haa : a * a = (k : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  have hbb : b * b = (k : ℝ) := Real.mul_self_sqrt (by positivity)
  have hd : a * a - b * b = 1 := by rw [haa, hbb]; ring
  have hdt : dt k = -(a * ((a + b) * (a + b)))⁻¹ := by
    rw [dt, st, ← ha_def, ← hb_def]; exact dt_key a b ha hb hd
  rw [hdt, abs_neg, abs_of_pos (by positivity), bt, ← ha_def, ← haa]
  apply inv_anti₀ (by positivity)
  nlinarith [mul_nonneg ha.le hb, mul_nonneg (mul_nonneg ha.le hb) hb]

/-- ORACLE: spectral-theory/SqrtSumAsym.v : bt_nonneg. -/
theorem bt_nonneg (k : ℕ) : 0 ≤ bt k := by
  unfold bt; have := sqrtS_pos k; positivity

/-- ORACLE: spectral-theory/SqrtSumAsym.v : bt_le_Btel. -/
theorem bt_le_Btel (k : ℕ) (hk : 1 ≤ k) : bt k ≤ Btel k := by
  set a := √((k : ℝ) + 1) with ha_def
  set b := √(k : ℝ) with hb_def
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := sqrtS_pos k
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have haa : a * a = (k : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  have hbb : b * b = (k : ℝ) := Real.mul_self_sqrt (by positivity)
  have hd : a * a - b * b = 1 := by rw [haa, hbb]; ring
  have hba : b ≤ a := by nlinarith
  rw [bt, Btel, ← ha_def, ← hb_def, inv_diff_key a b hb ha hd, ← haa]
  rw [show 2 * ((a + b) * (a * b))⁻¹ = (((a + b) * (a * b)) / 2)⁻¹ by field_simp]
  apply inv_anti₀ (by positivity)
  nlinarith [mul_pos ha hb, mul_le_mul_of_nonneg_left hba (mul_pos ha hb).le]

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sum_Btel. -/
theorem sum_Btel (N : ℕ) : sum_f_R0 Btel N = 2 * (0 - (√((N : ℝ) + 1))⁻¹) := by
  have h : ∀ M, sum_f_R0 Btel M =
      2 * sum_f_R0 (fun k => (√(k : ℝ))⁻¹ - (√(((k + 1 : ℕ) : ℝ)))⁻¹) M := by
    intro M
    induction M with
    | zero => simp [sum_f_R0, Btel]
    | succ M ih => rw [sum_f_R0, sum_f_R0, ih, Btel]; push_cast; ring
  rw [h, sum_tel_down (fun k => (√(k : ℝ))⁻¹)]
  simp

/-! ## Part D: convergence of the correction series -/

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sum_bt_ub. -/
theorem sum_bt_ub (N : ℕ) : sum_f_R0 bt N ≤ 3 := by
  rcases N with _ | N
  · simp [sum_f_R0, bt]
  · have hmaj := sum_diff_maj bt Btel 0 (N + 1) fun k hk => by
      rw [abs_of_nonneg (bt_nonneg k)]; exact bt_le_Btel k hk
    rw [zero_add] at hmaj
    have habs := (le_abs_self _).trans hmaj
    have hb0 : sum_f_R0 bt 0 = 1 := by simp [sum_f_R0, bt]
    have hB0 : sum_f_R0 Btel 0 = -2 := by rw [sum_Btel]; simp
    rw [hb0, hB0, sum_Btel (N + 1)] at habs
    have : 0 < (√(((N + 1 : ℕ) : ℝ) + 1))⁻¹ := inv_pos.mpr (sqrtS_pos _)
    linarith

theorem sum_f_R0_mono_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) : Monotone (sum_f_R0 u) :=
  monotone_nat_of_le_succ fun n => by rw [sum_f_R0]; linarith [hu (n + 1)]

/-- ORACLE: spectral-theory/SqrtSumAsym.v : bt_cv. -/
theorem bt_cv : ∃ T, Tendsto (sum_f_R0 bt) atTop (𝓝 T) :=
  ⟨_, tendsto_atTop_ciSup (sum_f_R0_mono_of_nonneg bt_nonneg)
    ⟨3, by rintro _ ⟨n, rfl⟩; exact sum_bt_ub n⟩⟩

theorem summable_bt : Summable bt := by
  refine summable_of_sum_range_le bt_nonneg (c := 3) fun n => ?_
  rcases n with _ | n
  · simp
  · rw [← sum_f_R0_eq]; exact sum_bt_ub n

theorem summable_dt : Summable dt :=
  Summable.of_norm_bounded summable_bt fun n => by rw [Real.norm_eq_abs]; exact dt_bound n

/-- ORACLE: spectral-theory/SqrtSumAsym.v : Csq. -/
noncomputable def Csq : ℝ := ∑' k, dt k

/-- ORACLE: spectral-theory/SqrtSumAsym.v : Csq_cv. -/
theorem Csq_cv : Tendsto (sum_f_R0 dt) atTop (𝓝 Csq) := by
  have h := (summable_dt.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact h.congr fun N => by simp [sum_f_R0_eq]

/-! ## Part E: the tail bound and the headline -/

/-- ORACLE: spectral-theory/SqrtSumAsym.v : dt_tail_j. -/
theorem dt_tail_j (N j : ℕ) :
    |sum_f_R0 dt (N + j) - sum_f_R0 dt N| ≤ 2 / √((N : ℝ) + 1) := by
  refine (sum_diff_maj dt bt N j fun k _ => dt_bound k).trans ?_
  have hstep := (le_abs_self _).trans (sum_diff_maj bt Btel N j fun k hk => by
    rw [abs_of_nonneg (bt_nonneg k)]; exact bt_le_Btel k (by omega))
  refine hstep.trans ?_
  rw [sum_Btel, sum_Btel]
  have : 0 < (√(((N + j : ℕ) : ℝ) + 1))⁻¹ := inv_pos.mpr (sqrtS_pos _)
  rw [div_eq_mul_inv]
  linarith

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sqrt_sum_tail. -/
theorem sqrt_sum_tail (N : ℕ) : |Csq - sum_f_R0 dt N| ≤ 2 / √((N : ℝ) + 1) := by
  have h : Tendsto (fun j => |sum_f_R0 dt (N + j) - sum_f_R0 dt N|) atTop
      (𝓝 |Csq - sum_f_R0 dt N|) :=
    cv_Rabs _ _ ((cv_shift _ _ N Csq_cv).sub (cv_const _))
  exact le_of_tendsto' h fun j => dt_tail_j N j

/-- ORACLE: spectral-theory/SqrtSumAsym.v : sqrt_sum_asym.
  `∑_{n=1}^{N+1} 1/√n = 2√(N+1) + Csq + O(1/√(N+1))`, with explicit constant `2`. -/
theorem sqrt_sum_asym (N : ℕ) :
    |Sq N - 2 * √((N : ℝ) + 1) - Csq| ≤ 2 / √((N : ℝ) + 1) := by
  rw [show Sq N - 2 * √((N : ℝ) + 1) - Csq = -(Csq - sum_f_R0 dt N) by rw [Sq_tel]; ring,
    abs_neg]
  exact sqrt_sum_tail N

theorem Sq_eq_sum_Icc (N : ℕ) : Sq N = ∑ n ∈ Icc 1 (N + 1), (√(n : ℝ))⁻¹ := by
  induction N with
  | zero => simp [Sq, sum_f_R0, st]
  | succ N ih =>
    rw [Sq, sum_f_R0, ← Sq, ih,
      Finset.sum_Icc_succ_top (show 1 ≤ N + 1 + 1 by omega) (fun n : ℕ => (√(n : ℝ))⁻¹), st]
    push_cast; ring

/-- The headline in `Finset` form: `|∑_{n=1}^{M} 1/√n − 2√M − Csq| ≤ 2/√M` for `M ≥ 1`. -/
theorem sqrt_sum_asym' (M : ℕ) (hM : 1 ≤ M) :
    |∑ n ∈ Icc 1 M, (√(n : ℝ))⁻¹ - 2 * √(M : ℝ) - Csq| ≤ 2 / √(M : ℝ) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have h := sqrt_sum_asym N
  rw [Sq_eq_sum_Icc] at h
  push_cast
  exact h

end TDLean.Spectral.SqrtSumAsym
