/-
  TDLean.Spectral.ZetaDerivBound

  ORACLE: spectral-theory/ZetaDerivBound.v

  WHAT IS PROVED. A `log²` bound on `|ζ′|` in the strip `1 ≤ Re s ≤ 2`, away from the real
  axis: for `1 ≤ Re s ≤ 2` and `|Im s| ≥ 2`,
      `|zDF s| ≤ 10 (log |Im s| + 3)²`                          (`zeta_deriv_log_bound`),
  with `zDF` the total ζ′ of wave 11's `ZetaDeriv` (`= deriv TDLean.Zeta.zetaCont s` there).
  The proof re-estimates the derivative series `ζ′(s) = −1/(s−1)² + ∑ dgtermC s n`
  (wave 6 `CZetaDeriv2`, wave 7 `CZetaDeriv3`), split at `N ≈ |Im s|`, as `ZetaLogBound` does
  for ζ:
  * the sharp log tail by telescoping (`ln_le_lin`, `ln_div'`, `ln_step_le`, `uterm`,
    `uterm_nonneg`, `uterm_step`, `logtail_tele`):
      `∑_{i≤K} log(N+i+2)/(N+i+1)² ≤ uterm N = (log(N+2) + 3)/N`  (`N ≥ 1`);
  * head per-term bounds for `Re s ≥ 1`, `|Im s| ≥ 2` (`Cmod_opp''`, `dsk_bound`,
    `dsGC_bound`, `dhead_term`): `|dsk s x| ≤ log x / x`,
    `|dsGC s x| ≤ log x/|t| + 1/|t|²`, hence
    `|dgtermC s n| ≤ log(n+1)/(n+1) + 2(log(n+2)/|t| + 1/|t|²)`;
  * `dhead_sum`: the first `m+1` terms sum to at most
    `log(m+1)(log(m+1)+1) + (2/|t|)(m+1) log(m+2) + (2/|t|²)(m+1)`;
  * `ln_shift_gen`: `log(t+k) ≤ log t + 2` for `0 ≤ k ≤ 3`, `t ≥ 2`;
  * `dpsum_bound_N`: every partial sum of `|dgtermC s n|` is `≤ L² + 12L + 35`, `L = log|t|`,
    given a cut `N ≥ 1` with `|t| ≤ N ≤ |t| + 1`;
  * `zeta_deriv_log_bound` (the pole term adds `1/|s−1|² ≤ 1/4`) and
    `zeta_deriv_bound_is_deriv` (`zF` has derivative `zDF s` there, and the bound).
  All 15 Rocq results and the definition `uterm` are ported with their names.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`; `INR (S n)` is `(n : ℝ) + 1`; `sum_f_R0 f m` is
  `∑ n ∈ range (m+1), f n`; Rocq's `ln` on the positive arguments here is `Real.log`
  (`CoqReals.ln_of_pos`); `uterm` is stated with `Real.log`. `dsk`, `dsGC`, `dgtermC` are
  wave 6's `CZetaDeriv2` definitions (with Rocq's `ln` and `Cpw`); `zDF`, `zF`, `is_Cderiv`
  are wave 11's `ZetaDeriv.zDF`, wave 10's `ZetaFn.zF`, wave 1's `Holomorphic.is_Cderiv`.
  `proj1_sig (dgtermC_cv …)` is `∑' n, dgtermC s n` (`CZetaHolo.choose_dgtermC_cv`).
  Rocq's `up` cut is `⌈|t|⌉₊`.

  REPOSITORY / MATHLIB IDENTIFICATIONS. For the repository's ζ, `TDLean.Zeta.zetaCont`:
  `‖deriv zetaCont s‖ ≤ (log|t|)² + 12 log|t| + 36` (`norm_deriv_zetaCont_le`, the bound the
  proof actually gives) and `≤ 10 (log|t| + 3)²` (`norm_deriv_zetaCont_log_bound`), on the
  same region; `HasDerivAt zetaCont (deriv zetaCont s) s` there is wave 9's
  `CZetaHolo.zetaCont_hasDerivAt` (`zetaCont_hasDerivAt_log_bound`). The regular part alone:
  `‖∑' dgtermC s n‖ = ‖(zetaDiffSum)′(s)‖ ≤ L² + 12L + 35` (`norm_tsum_dgtermC_le`). The
  harmonic bound is mathlib's `harmonic_le_one_add_log` (via `ZetaLogBound.harm_sum_le`),
  `ln_le_lin` is `Real.log_le_sub_one_of_pos`, `ln_div'` is `Real.log_div`. This is the
  derivative companion of wave 11's `ZetaLogBound.zetaCont_log_bound` (`|ζ| ≤ log|t| + 10`).

  FINDINGS. All true as stated; nothing vacuous (`s = 1 + 2i` satisfies the hypotheses,
  `ZetaLogBound.zeta_log_bound_nonvacuous`). The constant `10 (L+3)²` is generous: the proof
  gives `L² + 12L + 35¼`. `ln_step_le`'s hypothesis `n ≥ 1` is unnecessary (dropped here:
  stronger). `dpsum_bound_N`'s hypothesis `1 − s ≠ 0` follows from `|Im s| ≥ 2`. The bound
  is only on `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2`; it says nothing about zeros of ζ or ζ′, and
  nothing about `ζ′/ζ`. Rocq: standard-library reals; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaDeriv
import TDLean.Spectral.ZetaLogBound
import TDLean.Spectral.CZetaHolo

namespace TDLean.Spectral.ZetaDerivBound

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.ZetaLogBound
  TDLean.Spectral.Holomorphic

/-! ## A. `log u ≤ u − 1` and the one-step log increment -/

/-- ORACLE: spectral-theory/ZetaDerivBound.v : ln_le_lin. -/
theorem ln_le_lin (u : ℝ) (hu : 0 < u) : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu

/-- ORACLE: spectral-theory/ZetaDerivBound.v : ln_div'. -/
theorem ln_div' (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'

/-- ORACLE: spectral-theory/ZetaDerivBound.v : ln_step_le.
`log(n+3) − log(n+2) ≤ 1/(n+2)` (every `n`; Rocq assumes `n ≥ 1`). -/
theorem ln_step_le (n : ℕ) :
    Real.log ((n : ℝ) + 3) - Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2)⁻¹ := by
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [← ln_div' _ _ (by positivity) h2]
  refine (ln_le_lin _ (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

/-! ## B. The sharp log tail, by telescoping -/

/-- ORACLE: spectral-theory/ZetaDerivBound.v : uterm. `(log(n+2) + 3)/n`. -/
noncomputable def uterm (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 2) + 3) / n

/-- `uterm` with Rocq's `ln`. -/
theorem uterm_coq (n : ℕ) : uterm n = (ln ((n : ℝ) + 2) + 3) / n := by
  rw [uterm, ln_of_pos (by positivity)]

/-- ORACLE: spectral-theory/ZetaDerivBound.v : uterm_nonneg. -/
theorem uterm_nonneg (n : ℕ) (_hn : 1 ≤ n) : 0 ≤ uterm n := by
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  rw [uterm]; positivity

/-- ORACLE: spectral-theory/ZetaDerivBound.v : uterm_step.
`log(n+2)/(n+1)² ≤ uterm n − uterm (n+1)` for `n ≥ 1`. -/
theorem uterm_step (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1)) ≤ uterm n - uterm (n + 1) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log ((n : ℝ) + 2)
  set L' := Real.log ((n : ℝ) + 3)
  have HL : 0 ≤ L := Real.log_nonneg (by linarith)
  have Hstep : L' - L ≤ ((n : ℝ) + 2)⁻¹ := ln_step_le n
  have Hdrift : (n : ℝ) * (L' - L) ≤ 1 := by
    have h1 : (n : ℝ) * (L' - L) ≤ n * ((n : ℝ) + 2)⁻¹ :=
      mul_le_mul_of_nonneg_left Hstep (by linarith)
    have h2 : (n : ℝ) * ((n : ℝ) + 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
    linarith
  have e1 : uterm (n + 1) = (L' + 3) / ((n : ℝ) + 1) := by
    rw [uterm]; push_cast; rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
  have Ediff : uterm n - uterm (n + 1)
      = (L + 3 - (n : ℝ) * (L' - L)) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [e1, uterm]; field_simp; ring
  rw [Ediff, div_le_div_iff₀ (by positivity) (by positivity)]
  have hA : L * ((n : ℝ) * ((n : ℝ) + 1)) ≤ (L + 2) * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
    nlinarith
  have hB : (L + 2) * (((n : ℝ) + 1) * ((n : ℝ) + 1))
      ≤ (L + 3 - (n : ℝ) * (L' - L)) * (((n : ℝ) + 1) * ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- ORACLE: spectral-theory/ZetaDerivBound.v : logtail_tele.
`∑_{i=0}^{K} log(N+i+2)/(N+i+1)² ≤ uterm N = (log(N+2) + 3)/N` for `N ≥ 1`. -/
theorem logtail_tele (N K : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (K + 1), Real.log (((N + i : ℕ) : ℝ) + 2)
        / ((((N + i : ℕ) : ℝ) + 1) * (((N + i : ℕ) : ℝ) + 1)) ≤ uterm N := by
  have hkey : ∀ i ∈ range (K + 1), Real.log (((N + i : ℕ) : ℝ) + 2)
      / ((((N + i : ℕ) : ℝ) + 1) * (((N + i : ℕ) : ℝ) + 1))
        ≤ uterm (N + i) - uterm (N + (i + 1)) := fun i _ => uterm_step (N + i) (by omega)
  refine (sum_le_sum hkey).trans ?_
  rw [sum_range_sub' (fun i => uterm (N + i))]
  simp only [add_zero]
  linarith [uterm_nonneg (N + (K + 1)) (by omega)]

/-! ## C. The head per-term bound for the derivative series -/

/-- ORACLE: spectral-theory/ZetaDerivBound.v : Cmod_opp''. -/
theorem Cmod_opp'' (a : ℂ) : ‖-a‖ = ‖a‖ := norm_neg a

/-- ORACLE: spectral-theory/ZetaDerivBound.v : dsk_bound.
`|dsk s x| = |log x · x^{−s}| ≤ log x / x` for `Re s ≥ 1`, `x ≥ 1`. -/
theorem dsk_bound (s : ℂ) (x : ℝ) (hs : 1 ≤ s.re) (hx : 1 ≤ x) :
    ‖dsk s x‖ ≤ Real.log x / x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [dsk, norm_mul, norm_neg, norm_one, one_mul, norm_mul, Cpw_mod, Complex.norm_real,
    Real.norm_eq_abs, ln_of_pos hx0, abs_of_nonneg hl, neg_re]
  have H4 : Rpower x (-s.re) ≤ x⁻¹ := by
    rw [← Rpower_m1 x hx0]; exact Rpower_exp_le x _ _ hx (by linarith)
  rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left H4 hl

/-- ORACLE: spectral-theory/ZetaDerivBound.v : dsGC_bound.
`|dsGC s x| ≤ log x/|Im s| + 1/|Im s|²` for `Re s ≥ 1`, `|Im s| ≥ 2`, `x ≥ 1`. -/
theorem dsGC_bound (s : ℂ) (x : ℝ) (hs : 1 ≤ s.re) (ht : 2 ≤ |s.im|) (hx : 1 ≤ x) :
    ‖dsGC s x‖ ≤ Real.log x / |s.im| + (|s.im| * |s.im|)⁻¹ := by
  have hT : 0 < |s.im| := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hG := norm_GC_le s x hs hx hT
  have hlow : |s.im| ≤ ‖1 - s‖ := by
    have := Im_le_Cmod (1 - s); simpa [abs_neg] using this
  have hinv : ‖(1 - s)⁻¹‖ ≤ |s.im|⁻¹ := by rw [norm_inv]; exact inv_anti₀ hT hlow
  have e : dsGC s x = ((-Real.log x : ℝ) : ℂ) * GC s x + GC s x * (1 - s)⁻¹ := by
    simp only [dsGC, GC, ln_of_pos hx0]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hl,
    mul_inv]
  apply add_le_add
  · rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hG hl
  · exact mul_le_mul hG hinv (norm_nonneg _) (by positivity)

/-- ORACLE: spectral-theory/ZetaDerivBound.v : dhead_term.
`|dgtermC s n| ≤ log(n+1)/(n+1) + 2(log(n+2)/|Im s| + 1/|Im s|²)` for `Re s ≥ 1`,
`|Im s| ≥ 2`. -/
theorem dhead_term (s : ℂ) (n : ℕ) (hs : 1 ≤ s.re) (ht : 2 ≤ |s.im|) :
    ‖dgtermC s n‖ ≤ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
      + 2 * (Real.log ((n : ℝ) + 2) / |s.im| + (|s.im| * |s.im|)⁻¹) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have hT : 0 < |s.im| := by linarith
  have Hmono : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have H1 := dsk_bound s _ hs hx
  have A := dsGC_bound s ((n : ℝ) + 2) hs ht (by linarith)
  have B := dsGC_bound s ((n : ℝ) + 1) hs ht hx
  have Hd : Real.log ((n : ℝ) + 1) / |s.im| ≤ Real.log ((n : ℝ) + 2) / |s.im| :=
    div_le_div_of_nonneg_right Hmono hT.le
  rw [dgtermC]
  refine (Cmod_sub_le _ _).trans ?_
  have := Cmod_sub_le (dsGC s ((n : ℝ) + 2)) (dsGC s ((n : ℝ) + 1))
  linarith

/-! ## D. The partial sums of the derivative series -/

/-- ORACLE: spectral-theory/ZetaDerivBound.v : dhead_sum.
`∑_{n≤m} |dgtermC s n| ≤ log(m+1)(log(m+1)+1) + (2/|t|)(m+1) log(m+2) + (2/|t|²)(m+1)`. -/
theorem dhead_sum (s : ℂ) (m : ℕ) (hs : 1 ≤ s.re) (ht : 2 ≤ |s.im|) :
    ∑ n ∈ range (m + 1), ‖dgtermC s n‖
      ≤ Real.log ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) + 1)
        + 2 / |s.im| * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 2))
        + 2 / (|s.im| * |s.im|) * ((m : ℝ) + 1) := by
  have hT : 0 < |s.im| := by linarith
  set Lm := Real.log ((m : ℝ) + 1)
  set Lm2 := Real.log ((m : ℝ) + 2)
  have HL : 0 ≤ Lm := Real.log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])
  have hterm : ∀ n ∈ range (m + 1), ‖dgtermC s n‖
      ≤ Lm * ((n : ℝ) + 1)⁻¹ + (2 / |s.im| * Lm2 + 2 / (|s.im| * |s.im|)) := by
    intro n hn
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
    have h1 : Real.log ((n : ℝ) + 1) ≤ Lm := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log ((n : ℝ) + 2) ≤ Lm2 := Real.log_le_log (by positivity) (by linarith)
    have hp : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have H := dhead_term s n hs ht
    have e1 : Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
        = ((n : ℝ) + 1)⁻¹ * Real.log ((n : ℝ) + 1) := by rw [div_eq_inv_mul]
    have e2 : 2 * (Real.log ((n : ℝ) + 2) / |s.im| + (|s.im| * |s.im|)⁻¹)
        = 2 / |s.im| * Real.log ((n : ℝ) + 2) + 2 / (|s.im| * |s.im|) := by ring
    have i1 : ((n : ℝ) + 1)⁻¹ * Real.log ((n : ℝ) + 1) ≤ Lm * ((n : ℝ) + 1)⁻¹ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hp.le
    have i2 : 2 / |s.im| * Real.log ((n : ℝ) + 2) ≤ 2 / |s.im| * Lm2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [e1, e2] at H
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hh := harm_sum_le m
  have : Lm * ∑ n ∈ range (m + 1), ((n : ℝ) + 1)⁻¹ ≤ Lm * (Lm + 1) :=
    mul_le_mul_of_nonneg_left hh HL
  push_cast
  nlinarith

/-! ## E. The derivative bound -/

/-- ORACLE: spectral-theory/ZetaDerivBound.v : ln_shift_gen.
`log(t+k) ≤ log t + 2` for `0 ≤ k ≤ 3`, `t ≥ 2`. -/
theorem ln_shift_gen (k t : ℝ) (hk0 : 0 ≤ k) (hk3 : k ≤ 3) (ht : 2 ≤ t) :
    Real.log (t + k) ≤ Real.log t + 2 := by
  have h1 : Real.log (t + k) ≤ Real.log (5 / 2 * t) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have h2 : Real.log (5 / 2) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 2 by norm_num); linarith
  linarith

/-- The tail per-term bound: `|dgtermC s n| ≤ 2/(n+1)² + 2|s| log(n+2)/(n+1)²` for
`Re s ≥ 1`, `s ≠ 1` (from `CZetaDeriv3.Cmod_dgtermC_bound`). -/
theorem dtail_term (s : ℂ) (n : ℕ) (hs : 1 ≤ s.re) (hne : 1 - s ≠ 0) :
    ‖dgtermC s n‖ ≤ 2 * ((((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1))⁻¹)
      + 2 * ‖s‖ * (Real.log ((n : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1))) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have HB := CZetaDeriv3.Cmod_dgtermC_bound s n (by linarith) hne
  rw [CZetaDeriv3.dbound1] at HB
  have Hp : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ := by
    rw [← Rpower_m2 _ (by linarith), ← Rpower_eq_rpow (by linarith)]
    exact Rpower_exp_le _ _ _ hx (by linarith)
  have Hl : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have Hc : 0 ≤ 1 + Real.log ((n : ℝ) + 2) * ‖s‖ := by positivity
  have := mul_le_mul_of_nonneg_left Hp Hc
  rw [← mul_inv]
  calc ‖dgtermC s n‖ ≤ 2 * ((1 + Real.log ((n : ℝ) + 2) * ‖s‖) * ((n : ℝ) + 1) ^ (-s.re - 1))
        := HB
    _ ≤ 2 * ((1 + Real.log ((n : ℝ) + 2) * ‖s‖) * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹) := by
        linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- ORACLE: spectral-theory/ZetaDerivBound.v : dpsum_bound_N.
Every partial sum `∑_{n≤M} |dgtermC s n|` is `≤ L² + 12L + 35`, `L = log|Im s|`, for
`1 ≤ Re s ≤ 2`, `|Im s| ≥ 2`, given a cut `N ≥ 1` with `|Im s| ≤ N ≤ |Im s| + 1`. -/
theorem dpsum_bound_N (s : ℂ) (N M : ℕ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|)
    (hne : 1 - s ≠ 0) (hN : 1 ≤ N) (Nlo : |s.im| ≤ N) (Nhi : (N : ℝ) ≤ |s.im| + 1) :
    ∑ n ∈ range (M + 1), ‖dgtermC s n‖
      ≤ Real.log |s.im| ^ 2 + 12 * Real.log |s.im| + 35 := by
  set T := |s.im| with hTdef
  set L := Real.log T with hLdef
  have hT0 : 0 < T := by linarith
  have HL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hTi : T⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) ht
  -- the head estimate at any cut `m` with `m + 1 ≤ N`
  have Hhead : ∀ m : ℕ, (m : ℝ) + 1 ≤ N →
      ∑ n ∈ range (m + 1), ‖dgtermC s n‖ ≤ L ^ 2 + 8 * L + 14 := by
    intro m hm
    have HS := dhead_sum s m hs1 ht
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have Hl1 : Real.log ((m : ℝ) + 1) ≤ L + 2 :=
      (Real.log_le_log (by positivity) (by linarith : (m : ℝ) + 1 ≤ T + 1)).trans
        (ln_shift_gen 1 T (by norm_num) (by norm_num) ht)
    have Hl2 : Real.log ((m : ℝ) + 2) ≤ L + 2 :=
      (Real.log_le_log (by positivity) (by linarith : (m : ℝ) + 2 ≤ T + 2)).trans
        (ln_shift_gen 2 T (by norm_num) (by norm_num) ht)
    have Hl1p : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
    have Hl2p : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
    have A1 : Real.log ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) + 1) ≤ (L + 2) * (L + 3) :=
      mul_le_mul Hl1 (by linarith) (by linarith) (by linarith)
    have A2 : 2 / T * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 2)) ≤ 3 * (L + 2) := by
      have Hp : ((m : ℝ) + 1) * Real.log ((m : ℝ) + 2) ≤ (T + 1) * (L + 2) :=
        mul_le_mul (by linarith) Hl2 Hl2p (by linarith)
      have Hr : 2 / T * (T + 1) ≤ 3 := by
        have : 2 / T * (T + 1) = 2 + 2 * T⁻¹ := by field_simp
        linarith
      calc 2 / T * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 2))
          ≤ 2 / T * ((T + 1) * (L + 2)) := mul_le_mul_of_nonneg_left Hp (by positivity)
        _ = 2 / T * (T + 1) * (L + 2) := by ring
        _ ≤ 3 * (L + 2) := mul_le_mul_of_nonneg_right Hr (by linarith)
    have A3 : 2 / (T * T) * ((m : ℝ) + 1) ≤ 2 := by
      have E : 2 / (T * T) * ((m : ℝ) + 1) ≤ 2 / (T * T) * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have E2 : 2 / (T * T) * (T + 1) = 2 * T⁻¹ + 2 * T⁻¹ * T⁻¹ := by field_simp
      have : T⁻¹ * T⁻¹ ≤ 2⁻¹ * 2⁻¹ := mul_le_mul hTi hTi (by positivity) (by norm_num)
      linarith
    nlinarith
  have Hsmod : ‖s‖ ≤ 2 + T := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]; linarith
  rcases Nat.lt_or_ge M N with hlt | hge
  · have := Hhead M (by exact_mod_cast hlt)
    nlinarith
  · obtain ⟨K, rfl⟩ : ∃ K, M = N + K := ⟨M - N, by omega⟩
    have hsplit : ∑ n ∈ range (N + K + 1), ‖dgtermC s n‖
        = ∑ n ∈ range N, ‖dgtermC s n‖ + ∑ i ∈ range (K + 1), ‖dgtermC s (N + i)‖ := by
      rw [show N + K + 1 = N + (K + 1) by ring, sum_range_add]
    rw [hsplit]
    obtain ⟨Nm1, rfl⟩ : ∃ Nm1, N = Nm1 + 1 := ⟨N - 1, by omega⟩
    have Hh := Hhead Nm1 (by push_cast; linarith)
    set N' := Nm1 + 1 with hN'
    have hN'0 : (0 : ℝ) < (N' : ℝ) := by positivity
    -- the tail
    have Htail : ∑ i ∈ range (K + 1), ‖dgtermC s (N' + i)‖
        ≤ 2 * (N' : ℝ)⁻¹ + 2 * ‖s‖ * uterm N' := by
      refine (sum_le_sum fun i _ => dtail_term s (N' + i) hs1 hne).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have T1 := tail_tele N' K (by omega)
      have T2 := logtail_tele N' K (by omega)
      have := mul_le_mul_of_nonneg_left T2 (by positivity : (0 : ℝ) ≤ 2 * ‖s‖)
      linarith
    -- size of the tail
    have hNinv : (N' : ℝ)⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 Nlo
    have Hut : uterm N' ≤ (L + 5) * T⁻¹ := by
      have HSS : (N' : ℝ) + 2 ≤ T + 3 := by linarith
      have Hl3 : Real.log ((N' : ℝ) + 2) ≤ L + 2 :=
        (Real.log_le_log (by positivity) HSS).trans
          (ln_shift_gen 3 T (by norm_num) (by norm_num) ht)
      have Hnum : 0 ≤ Real.log ((N' : ℝ) + 2) + 3 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (N' : ℝ) + 2 by linarith); linarith
      rw [uterm, div_eq_mul_inv]
      exact mul_le_mul (by linarith) hNinv (by positivity) (by linarith)
    have Hnum2 : 2 * (N' : ℝ)⁻¹ + 2 * ‖s‖ * uterm N' ≤ 4 * L + 21 := by
      have D1 : 2 * (N' : ℝ)⁻¹ ≤ 1 := by linarith
      have Hu0 : 0 ≤ uterm N' := uterm_nonneg N' (by omega)
      have D2 : 2 * ‖s‖ * uterm N' ≤ 2 * (2 + T) * ((L + 5) * T⁻¹) :=
        mul_le_mul (by linarith) Hut Hu0 (by linarith)
      have D3 : 2 * (2 + T) * ((L + 5) * T⁻¹) = (4 * T⁻¹ + 2) * (L + 5) := by
        field_simp; ring
      have D4 : (4 * T⁻¹ + 2) * (L + 5) ≤ 4 * (L + 5) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hh : (Nm1 : ℝ) + 1 ≤ (N' : ℝ) := by rw [hN']; push_cast; rfl
    nlinarith

/-- The regular part: `‖∑' dgtermC s n‖ ≤ L² + 12L + 35` on the same region. -/
theorem norm_tsum_dgtermC_le (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖∑' n, dgtermC s n‖ ≤ Real.log |s.im| ^ 2 + 12 * Real.log |s.im| + 35 := by
  have H0 : 0 < s.re := by linarith
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  set T := |s.im|
  set N : ℕ := ⌈T⌉₊
  have Nlo : T ≤ N := Nat.le_ceil T
  have Nhi : (N : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have HN : 1 ≤ N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have HL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hg := (CZetaDeriv3.summable_dgtermC s H0 Hne).hasSum
  have hlim := (hg.tendsto_sum_nat).norm
  refine le_of_tendsto' hlim fun M => ?_
  refine (norm_sum_le _ _).trans ?_
  rcases M with _ | M
  · simp only [range_zero, sum_empty]; positivity
  · exact dpsum_bound_N s N M hs1 hs2 ht Hne HN Nlo Nhi

/-- `‖ζ′(s)‖ ≤ (log|t|)² + 12 log|t| + 36` for the repository's `TDLean.Zeta.zetaCont`, on
`1 ≤ Re s ≤ 2`, `|Im s| ≥ 2` (the bound the Rocq proof gives, before rounding up). -/
theorem norm_deriv_zetaCont_le (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖deriv TDLean.Zeta.zetaCont s‖ ≤ Real.log |s.im| ^ 2 + 12 * Real.log |s.im| + 36 := by
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [CZetaDeriv3.deriv_zetaCont s (by linarith) Hne]
  refine (norm_add_le _ _).trans ?_
  have hlow : |s.im| ≤ ‖s - 1‖ := by
    have := Im_le_Cmod (s - 1); simpa using this
  have hpole : ‖-((s - 1) ^ 2)⁻¹‖ ≤ 4⁻¹ := by
    rw [norm_neg, norm_inv, norm_pow]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  linarith [norm_tsum_dgtermC_le s hs1 hs2 ht]

/-- ORACLE: spectral-theory/ZetaDerivBound.v : zeta_deriv_log_bound.
`|ζ′(s)| = |zDF s| ≤ 10 (log|Im s| + 3)²` for `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2`. -/
theorem zeta_deriv_log_bound (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖ZetaDeriv.zDF s‖ ≤ 10 * (Real.log |s.im| + 3) ^ 2 := by
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [ZetaDeriv.zDF_eq_deriv ⟨by linarith, Hne⟩]
  have HL0 : 0 ≤ Real.log |s.im| := Real.log_nonneg (by linarith)
  nlinarith [norm_deriv_zetaCont_le s hs1 hs2 ht]

/-- `zeta_deriv_log_bound` for the repository's ζ: `‖ζ′(s)‖ ≤ 10 (log|t| + 3)²`. -/
theorem norm_deriv_zetaCont_log_bound (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2)
    (ht : 2 ≤ |s.im|) :
    ‖deriv TDLean.Zeta.zetaCont s‖ ≤ 10 * (Real.log |s.im| + 3) ^ 2 := by
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [← ZetaDeriv.zDF_eq_deriv ⟨by linarith, Hne⟩]
  exact zeta_deriv_log_bound s hs1 hs2 ht

/-- ORACLE: spectral-theory/ZetaDerivBound.v : zeta_deriv_bound_is_deriv.
The bound is on the actual derivative: `zF` has derivative `zDF s` at `s`, and
`|zDF s| ≤ 10 (log|Im s| + 3)²`. -/
theorem zeta_deriv_bound_is_deriv (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2)
    (ht : 2 ≤ |s.im|) :
    is_Cderiv ZetaFn.zF s (ZetaDeriv.zDF s) ∧
      ‖ZetaDeriv.zDF s‖ ≤ 10 * (Real.log |s.im| + 3) ^ 2 :=
  ⟨ZetaDeriv.zF_deriv s ⟨by linarith, one_sub_ne_zero_of_im s ht⟩,
    zeta_deriv_log_bound s hs1 hs2 ht⟩

/-- The same for `TDLean.Zeta.zetaCont` in mathlib's form, through wave 9's
`CZetaHolo.zetaCont_hasDerivAt`: the derivative `−1/(s−1)² + ∑' dgtermC s n` has norm at most
`10 (log|t| + 3)²`. -/
theorem zetaCont_hasDerivAt_log_bound (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2)
    (ht : 2 ≤ |s.im|) :
    HasDerivAt TDLean.Zeta.zetaCont (-((s - 1) ^ 2)⁻¹ + ∑' n, dgtermC s n) s ∧
      ‖-((s - 1) ^ 2)⁻¹ + ∑' n, dgtermC s n‖ ≤ 10 * (Real.log |s.im| + 3) ^ 2 := by
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  have h := CZetaHolo.zetaCont_hasDerivAt s (by linarith) Hne
  refine ⟨h, ?_⟩
  rw [← h.deriv]
  exact norm_deriv_zetaCont_log_bound s hs1 hs2 ht

end TDLean.Spectral.ZetaDerivBound
