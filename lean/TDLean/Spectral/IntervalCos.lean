/-
  TDLean.Spectral.IntervalCos

  ORACLE: spectral-theory/IntervalCos.v

  WHAT THE ROCQ FILE PROVES. A computable rational enclosure of `cos` at a rational point, by
  argument reduction `a ↦ a / 2^m`, a Taylor enclosure at the reduced point, and `m`
  rounded doublings `cos 2w = 2 cos² w - 1`. All 12 results ported:
  * plumbing: `INR_fact_Zfact` (`n!` via the binary `Zfact`), `Q2R_Qpow`, `Q2R_Qsgn`,
    `Zfact_pos`, `inject_Z_neq0`, `Q2R_Qcos_term`, `Q2R_Qcos_approx` (the rational Taylor
    sums cast to Rocq stdlib's `cos_approx`), `Q2R_two`;
  * `Icos_base_sound`: `[cos_approx a (2n+1), cos_approx a (2n+2)]` contains `cos a` for
    `|a| ≤ π/2` (Rocq stdlib's `cos_bound`);
  * `Idbl_sound`, `Idbl_iter_sound`: `m` rounded doublings of an enclosure of `cos x` enclose
    `cos (2^m x)`;
  * `Icos_pt_sound`: `Icos_pt p m n a` contains `cos a` when `|a / 2^m| ≤ π/2`.

  MATHLIB IDENTIFICATIONS.
  * `cos_term x i = (-1)^i x^{2i}/(2i)!` is the summand of `Real.hasSum_cos`, so
    `cos_approx x n → cos x` (`cos_approx_tendsto`).
  * Rocq stdlib's `cos_bound` is proved here from scratch for **every** real `x`
    (`cos_taylor_alt`: `(-1)^{N+1} (cos x - Σ_{i ≤ N} cos_term x i) ≥ 0`), by integrating the
    alternating chain `sin`/`cos` with `monotoneOn_of_deriv_nonneg`.
  * `Icontains` is membership in `Set.Icc` (`IntervalArith`); `Q2R` is the cast `ℚ → ℝ`;
    `Zfact n = n!` (`Zfact_eq`); `Qpow a n = a ^ n` (`Qpow_eq_pow`).

  FINDINGS.
  * All 12 statements are true and correctly stated; none is vacuous.
  * The hypothesis `-π/2 ≤ a ≤ π/2` of `Icos_base_sound` (inherited from stdlib's
    `cos_bound`) is unnecessary: the alternating Taylor enclosure of `cos` holds on all of
    `ℝ` (`cos_bound'`, `Icos_base_sound'`). Hence `Icos_pt_sound`'s range condition
    `|a / 2^m| ≤ π/2` is unnecessary too (`Icos_pt_sound'`): every `Icos_pt p m n a` is a
    sound enclosure of `cos a`. The reduction is still what makes the enclosure *tight*, which
    is the header's (correct) numerical point.
  * Rocq's `Qred` is the identity on Lean's normalised `ℚ`, so `Qpow` and `Qcos_approx` carry
    no normalisation step (as in `IntervalArithFun`).
  * The enclosure is kernel-computable: `cos_one_enclosure` and `cos_1288_enclosure`
    (`cos 12.88`, the header's extreme argument) are certified by `decide +kernel` on
    `Icos_pt` plus soundness.
  AXIOMS: Rocq uses the classical `Reals` axioms; Lean tier L1 (`propext, Classical.choice,
  Quot.sound`).
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.CertifiedPi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace TDLean.Spectral.IntervalCos

open TDLean.Spectral.IntervalArith TDLean.Spectral.IntervalArithFun
open Real Finset Filter Topology Nat

/-! ## A. factorials in `ℤ`, powers in `ℚ` -/

/-- ORACLE: spectral-theory/IntervalCos.v : Zfact. -/
def Zfact : ℕ → ℤ
  | 0 => 1
  | k + 1 => ((k + 1 : ℕ) : ℤ) * Zfact k

theorem Zfact_eq (n : ℕ) : Zfact n = (n ! : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Zfact, ih, Nat.factorial_succ]; push_cast; ring

/-- ORACLE: spectral-theory/IntervalCos.v : INR_fact_Zfact. -/
theorem INR_fact_Zfact (n : ℕ) : ((n ! : ℕ) : ℝ) = ((Zfact n : ℤ) : ℝ) := by
  rw [Zfact_eq]; push_cast; rfl

/-- ORACLE: spectral-theory/IntervalCos.v : Qpow. (Rocq's `Qred` is the identity here.) -/
def Qpow (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => a * Qpow a k

theorem Qpow_eq_pow (a : ℚ) (n : ℕ) : Qpow a n = a ^ n := by
  induction n with
  | zero => simp [Qpow]
  | succ n ih => rw [Qpow, ih, pow_succ, mul_comm]

/-- ORACLE: spectral-theory/IntervalCos.v : Q2R_Qpow. -/
theorem Q2R_Qpow (a : ℚ) (n : ℕ) : ((Qpow a n : ℚ) : ℝ) = (a : ℝ) ^ n := by
  rw [Qpow_eq_pow]; push_cast; rfl

/-! ## B. the Taylor terms of `cos` -/

/-- ORACLE: spectral-theory/IntervalCos.v : Qsgn. -/
def Qsgn (i : ℕ) : ℚ := if i % 2 = 0 then 1 else -1

/-- ORACLE: spectral-theory/IntervalCos.v : Q2R_Qsgn. -/
theorem Q2R_Qsgn (i : ℕ) : ((Qsgn i : ℚ) : ℝ) = (-1) ^ i := by
  unfold Qsgn
  split_ifs with h
  · rw [(Nat.even_iff.2 h).neg_one_pow]; simp
  · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]; simp

/-- Rocq stdlib's `cos_term`: `(-1)^i · x^{2i}/(2i)!`. -/
noncomputable def cos_term (x : ℝ) (i : ℕ) : ℝ := (-1) ^ i * (x ^ (2 * i) / ((2 * i)! : ℕ))

/-- Rocq stdlib's `cos_approx x n = Σ_{i=0}^{n} cos_term x i` (`sum_f_R0`). -/
noncomputable def cos_approx (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), cos_term x i

/-- **mathlib identification.** The Taylor sums converge to `Real.cos` (`Real.hasSum_cos`). -/
theorem cos_approx_tendsto (x : ℝ) : Tendsto (cos_approx x) atTop (𝓝 (cos x)) := by
  have h := (Real.hasSum_cos x).tendsto_sum_nat
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  refine h2.congr fun n => ?_
  simp only [Function.comp, cos_approx, cos_term, mul_div_assoc]

/-- ORACLE: spectral-theory/IntervalCos.v : Qcos_term. -/
def Qcos_term (a : ℚ) (i : ℕ) : ℚ := Qsgn i * (Qpow a (2 * i) / (Zfact (2 * i) : ℚ))

/-- ORACLE: spectral-theory/IntervalCos.v : Zfact_pos. -/
theorem Zfact_pos (n : ℕ) : 0 < Zfact n := by
  rw [Zfact_eq]; exact_mod_cast Nat.factorial_pos n

/-- ORACLE: spectral-theory/IntervalCos.v : inject_Z_neq0. -/
theorem inject_Z_neq0 (z : ℤ) (hz : z ≠ 0) : (z : ℚ) ≠ 0 := by exact_mod_cast hz

/-- ORACLE: spectral-theory/IntervalCos.v : Q2R_Qcos_term. -/
theorem Q2R_Qcos_term (a : ℚ) (i : ℕ) : ((Qcos_term a i : ℚ) : ℝ) = cos_term (a : ℝ) i := by
  rw [Qcos_term, cos_term, Rat.cast_mul, Rat.cast_div, Q2R_Qsgn, Q2R_Qpow, Rat.cast_intCast,
    ← INR_fact_Zfact]

/-- ORACLE: spectral-theory/IntervalCos.v : Qcos_approx. -/
def Qcos_approx (a : ℚ) : ℕ → ℚ
  | 0 => Qcos_term a 0
  | k + 1 => Qcos_approx a k + Qcos_term a (k + 1)

/-- ORACLE: spectral-theory/IntervalCos.v : Q2R_Qcos_approx. -/
theorem Q2R_Qcos_approx (a : ℚ) (n : ℕ) :
    ((Qcos_approx a n : ℚ) : ℝ) = cos_approx (a : ℝ) n := by
  induction n with
  | zero => simp [Qcos_approx, cos_approx, Q2R_Qcos_term]
  | succ n ih =>
    rw [Qcos_approx, Rat.cast_add, ih, Q2R_Qcos_term, cos_approx, cos_approx,
      sum_range_succ _ (n + 1)]

/-! ## C. the alternating Taylor enclosure of `cos`, on all of `ℝ` -/

/-- `C N x = Σ_{i<N} cos_term x i`. -/
noncomputable def C (N : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range N, cos_term x i

/-- The sine Taylor term `(-1)^i x^{2i+1}/(2i+1)!`. -/
noncomputable def sin_term (x : ℝ) (i : ℕ) : ℝ :=
  (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1)! : ℕ))

/-- `S N x = Σ_{i<N} sin_term x i`. -/
noncomputable def S (N : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range N, sin_term x i

theorem hasDerivAt_sin_term (i : ℕ) (x : ℝ) :
    HasDerivAt (fun y => sin_term y i) (cos_term x i) x := by
  have h := ((hasDerivAt_pow (2 * i + 1) x).div_const (((2 * i + 1)! : ℕ) : ℝ)).const_mul
    ((-1 : ℝ) ^ i)
  convert h using 1
  rw [cos_term, Nat.add_sub_cancel, Nat.factorial_succ]
  have : (((2 * i)! : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem hasDerivAt_cos_term (i : ℕ) (x : ℝ) :
    HasDerivAt (fun y => cos_term y (i + 1)) (-sin_term x i) x := by
  have h := ((hasDerivAt_pow (2 * (i + 1)) x).div_const
    (((2 * (i + 1))! : ℕ) : ℝ)).const_mul ((-1 : ℝ) ^ (i + 1))
  convert h using 1
  have hf : (2 * (i + 1))! = (2 * i + 1 + 1) * (2 * i + 1)! := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]; exact Nat.factorial_succ _
  rw [sin_term, show 2 * (i + 1) - 1 = 2 * i + 1 by omega, hf]
  have : (((2 * i + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem hasDerivAt_S (N : ℕ) (x : ℝ) : HasDerivAt (S N) (C N x) x := by
  unfold S C
  convert HasDerivAt.sum (u := range N) (fun i _ => hasDerivAt_sin_term i x) using 1
  ext y; simp

theorem hasDerivAt_C (N : ℕ) (x : ℝ) : HasDerivAt (C (N + 1)) (-S N x) x := by
  induction N with
  | zero =>
    have : C 1 = fun _ => 1 := by funext y; simp [C, cos_term]
    rw [this]; simpa [S] using hasDerivAt_const x (1 : ℝ)
  | succ N ih =>
    have e : C (N + 1 + 1) = fun y => C (N + 1) y + cos_term y (N + 1) := by
      funext y; simp [C, sum_range_succ _ (N + 1)]
    rw [e, S, sum_range_succ, neg_add]
    exact ih.add (hasDerivAt_cos_term N x)

/-- A function vanishing at `0` with nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_deriv_nonneg {u u' : ℝ → ℝ} (h0 : u 0 = 0)
    (hd : ∀ x, HasDerivAt u (u' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ u' x) :
    ∀ x, 0 ≤ x → 0 ≤ u x := by
  have hmono : MonotoneOn u (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; exact hpos x (le_of_lt hx)
  intro x hx
  have := hmono (Set.self_mem_Ici) hx hx
  rwa [h0] at this

theorem step_sin (N : ℕ) (h : ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (N + 1) * (cos x - C (N + 1) x)) :
    ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (N + 1) * (sin x - S (N + 1) x) := by
  refine nonneg_of_deriv_nonneg (u' := fun x => (-1) ^ (N + 1) * (cos x - C (N + 1) x))
    (by simp [S, sin_term]) (fun x => ?_) h
  exact ((Real.hasDerivAt_sin x).sub (hasDerivAt_S (N + 1) x)).const_mul _

theorem step_cos (N : ℕ) (h : ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (N + 1) * (sin x - S (N + 1) x)) :
    ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (N + 2) * (cos x - C (N + 2) x) := by
  refine nonneg_of_deriv_nonneg (u' := fun x => (-1) ^ (N + 1) * (sin x - S (N + 1) x))
    (by simp [C, cos_term, sum_range_succ']) (fun x => ?_) h
  have := ((Real.hasDerivAt_cos x).sub (hasDerivAt_C (N + 1) x)).const_mul
    ((-1 : ℝ) ^ (N + 2))
  convert this using 1
  rw [pow_succ]; ring

theorem cos_alt_nonneg (N : ℕ) :
    ∀ x, 0 ≤ x → 0 ≤ (-1) ^ (N + 1) * (cos x - C (N + 1) x) := by
  induction N with
  | zero =>
    intro x _
    simp [C, cos_term]; linarith [cos_le_one x]
  | succ N ih => exact step_cos N (step_sin N ih)

theorem C_neg (N : ℕ) (x : ℝ) : C N (-x) = C N x := by
  simp [C, cos_term, (even_two_mul _).neg_pow]

/-- **The alternating Taylor enclosure of `cos`, for every real `x`.**
`(-1)^{N+1} (cos x - Σ_{i ≤ N} cos_term x i) ≥ 0`. -/
theorem cos_taylor_alt (N : ℕ) (x : ℝ) :
    0 ≤ (-1) ^ (N + 1) * (cos x - C (N + 1) x) := by
  rcases le_total 0 x with hx | hx
  · exact cos_alt_nonneg N x hx
  · have := cos_alt_nonneg N (-x) (by linarith)
    rwa [cos_neg, C_neg] at this

/-- Rocq stdlib's `cos_bound`, without its hypothesis `-π/2 ≤ a ≤ π/2`. -/
theorem cos_bound' (a : ℝ) (n : ℕ) :
    cos_approx a (2 * n + 1) ≤ cos a ∧ cos a ≤ cos_approx a (2 * (n + 1)) := by
  constructor
  · have h := cos_taylor_alt (2 * n + 1) a
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, (even_two_mul _).neg_one_pow, one_mul] at h
    rw [cos_approx, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    simpa [C] using h
  · have h := cos_taylor_alt (2 * (n + 1)) a
    rw [(Odd.neg_one_pow ⟨n + 1, rfl⟩)] at h
    rw [cos_approx]
    simp only [C] at h
    linarith

/-- Rocq stdlib's `cos_bound`, as stated there (the hypotheses are unused). -/
theorem cos_bound (a : ℝ) (n : ℕ) (_hlo : -(π / 2) ≤ a) (_hhi : a ≤ π / 2) :
    cos_approx a (2 * n + 1) ≤ cos a ∧ cos a ≤ cos_approx a (2 * (n + 1)) := cos_bound' a n

/-! ## D. the base enclosure -/

/-- ORACLE: spectral-theory/IntervalCos.v : Icos_base. -/
def Icos_base (a : ℚ) (n : ℕ) : Itv := ⟨Qcos_approx a (2 * n + 1), Qcos_approx a (2 * (n + 1))⟩

/-- `Icos_base` is sound at every rational point (no range hypothesis). -/
theorem Icos_base_sound' (a : ℚ) (n : ℕ) : Icontains (Icos_base a n) (cos (a : ℝ)) := by
  simp only [Icontains, Icos_base, Q2R_Qcos_approx]
  exact cos_bound' _ n

/-- ORACLE: spectral-theory/IntervalCos.v : Icos_base_sound. (Hypotheses unnecessary:
`Icos_base_sound'`.) -/
theorem Icos_base_sound (a : ℚ) (n : ℕ) (_hlo : -π / 2 ≤ (a : ℝ)) (_hhi : (a : ℝ) ≤ π / 2) :
    Icontains (Icos_base a n) (cos (a : ℝ)) := Icos_base_sound' a n

/-! ## E. the doubling step -/

/-- ORACLE: spectral-theory/IntervalCos.v : Q2R_two. -/
theorem Q2R_two : (((2 : ℚ)) : ℝ) = 2 := by norm_num

/-- ORACLE: spectral-theory/IntervalCos.v : Idbl. -/
def Idbl (i : Itv) : Itv := Isub (Imul (Iconst 2) (Imul i i)) (Iconst 1)

/-- ORACLE: spectral-theory/IntervalCos.v : Idbl_sound. -/
theorem Idbl_sound (i : Itv) (x : ℝ) (h : Icontains i (cos x)) :
    Icontains (Idbl i) (cos (2 * x)) := by
  have E : cos (2 * x) = 2 * (cos x * cos x) - 1 := by rw [cos_two_mul]; ring
  rw [E]
  refine Isub_sound _ _ _ _ (Imul_sound _ _ _ _ ?_ (Imul_sound _ _ _ _ h h)) ?_
  · rw [← Q2R_two]; exact Iconst_sound 2
  · rw [← Q2R_one]; exact Iconst_sound 1

/-- ORACLE: spectral-theory/IntervalCos.v : Idbl_iter. -/
def Idbl_iter (p : ℕ) : ℕ → Itv → Itv
  | 0, i => i
  | m + 1, i => Idbl_iter p m (Iround p (Idbl i))

/-- ORACLE: spectral-theory/IntervalCos.v : Idbl_iter_sound. -/
theorem Idbl_iter_sound (p m : ℕ) (i : Itv) (x : ℝ) (h : Icontains i (cos x)) :
    Icontains (Idbl_iter p m i) (cos (((2 ^ m : ℕ) : ℝ) * x)) := by
  induction m generalizing i x with
  | zero => simpa [Idbl_iter] using h
  | succ m ih =>
    have H2 := Iround_sound p _ _ (Idbl_sound i x h)
    have H3 := ih _ _ H2
    rw [Idbl_iter]
    convert H3 using 2
    push_cast; ring

/-! ## F. the enclosure of `cos` at a rational point -/

/-- ORACLE: spectral-theory/IntervalCos.v : Icos_pt. -/
def Icos_pt (p m n : ℕ) (a : ℚ) : Itv := Idbl_iter p m (Icos_base (a / Qp2 m) n)

/-- `Icos_pt` is sound at every rational point (no range hypothesis). -/
theorem Icos_pt_sound' (p m n : ℕ) (a : ℚ) : Icontains (Icos_pt p m n a) (cos (a : ℝ)) := by
  have hN : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have Hz : ((a / Qp2 m : ℚ) : ℝ) = (a : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    rw [Rat.cast_div, Q2R_Qp2]
  have H := Idbl_iter_sound p m _ _ (Icos_base_sound' (a / Qp2 m) n)
  rw [Hz, mul_div_cancel₀ _ hN.ne'] at H
  exact H

/-- ORACLE: spectral-theory/IntervalCos.v : Icos_pt_sound. (Hypotheses unnecessary:
`Icos_pt_sound'`.) -/
theorem Icos_pt_sound (p m n : ℕ) (a : ℚ)
    (_hlo : -π / 2 ≤ (a : ℝ) / ((2 ^ m : ℕ) : ℝ)) (_hhi : (a : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ π / 2) :
    Icontains (Icos_pt p m n a) (cos (a : ℝ)) := Icos_pt_sound' p m n a

/-! ## G. kernel-checked enclosures -/

theorem Icos_pt_one_bounds :
    (5403 / 10000 : ℚ) ≤ (Icos_pt 40 8 2 1).ilo ∧ (Icos_pt 40 8 2 1).ihi ≤ 5404 / 10000 := by
  decide +kernel

/-- `0.5403 ≤ cos 1 ≤ 0.5404`, certified by evaluating `Icos_pt`. -/
theorem cos_one_enclosure : (0.5403 : ℝ) ≤ cos 1 ∧ cos 1 ≤ 0.5404 := by
  have h := Icos_pt_sound' 40 8 2 1
  obtain ⟨b1, b2⟩ := Icos_pt_one_bounds
  have c1 : ((5403 / 10000 : ℚ) : ℝ) ≤ ((Icos_pt 40 8 2 1).ilo : ℝ) := by exact_mod_cast b1
  have c2 : ((Icos_pt 40 8 2 1).ihi : ℝ) ≤ ((5404 / 10000 : ℚ) : ℝ) := by exact_mod_cast b2
  push_cast at c1 c2 h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem Icos_pt_1288_bounds :
    (9512 / 10000 : ℚ) ≤ (Icos_pt 60 8 2 (1288 / 100)).ilo ∧
      (Icos_pt 60 8 2 (1288 / 100)).ihi ≤ 9513 / 10000 := by
  decide +kernel

/-- `0.9512 ≤ cos 12.88 ≤ 0.9513` (the header's extreme argument), certified by `Icos_pt`. -/
theorem cos_1288_enclosure : (0.9512 : ℝ) ≤ cos 12.88 ∧ cos 12.88 ≤ 0.9513 := by
  have h := Icos_pt_sound' 60 8 2 (1288 / 100)
  obtain ⟨b1, b2⟩ := Icos_pt_1288_bounds
  have c1 : ((9512 / 10000 : ℚ) : ℝ) ≤ ((Icos_pt 60 8 2 (1288 / 100)).ilo : ℝ) := by
    exact_mod_cast b1
  have c2 : ((Icos_pt 60 8 2 (1288 / 100)).ihi : ℝ) ≤ ((9513 / 10000 : ℚ) : ℝ) := by
    exact_mod_cast b2
  have e : (((1288 / 100 : ℚ)) : ℝ) = 12.88 := by norm_num
  rw [e] at h
  push_cast at c1 c2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end TDLean.Spectral.IntervalCos
