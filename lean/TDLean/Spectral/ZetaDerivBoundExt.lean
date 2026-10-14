/-
  TDLean.Spectral.ZetaDerivBoundExt

  ORACLE: spectral-theory/ZetaDerivBoundExt.v

  WHAT IS PROVED. Wave 12's `ZetaDerivBound` (the `log²` bound on `|ζ′|` on `1 ≤ Re s ≤ 2`)
  extended a little to the left of `Re s = 1`. For `0 < d ≤ 1/4`, `1 − d ≤ Re s ≤ 2`,
  `|Im s| ≥ 2`, `B ≥ 1` with `(|Im s| + 3)^d ≤ B`, and `L = log|Im s|`:
      `‖zDF s‖ ≤ B (L + 4)² + 3B + 16 B²/(d e)`               (`zeta_deriv_log_bound_ext`),
  and with `d = 1/L`, `B = e²` (`zeta_deriv_log_bound_below`): for `log|Im s| ≥ 4` and
  `1 − 1/log|Im s| ≤ Re s ≤ 2`,
      `‖zDF s‖ ≤ e² (L + 4)² + 3e² + 16 e² e² L / e`.
  `zDF` is wave 11's `ZetaDeriv.zDF`, which is `deriv TDLean.Zeta.zetaCont s` here.
  The proof is the `ZetaDerivBound` split at `N ≈ |Im s|` with the factor `x^d ≤ B` in every
  head term (`dsk_bound_ext`, `dsGC_bound_ext`, `dhead_term_ext`, `dterm_sum_bound`,
  `dhead_sum_ext`), and in the tail wave 4's `RPowerTail.ptail_delta` for the plain part and
  wave 12's `RPowerLogTail.logptail_ub` for the log-weighted part (`dtail_term_ext`,
  `dpsum_bound_ext`). All 9 Rocq results are ported with their names.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`; `INR (S n)` is `(n : ℝ) + 1`; `sum_f_R0 f m` is
  `∑ n ∈ range (m+1), f n`; Rocq's `ln` on the positive arguments here is `Real.log`;
  `Rpower x d` (always with `x ≥ 1`) is `x ^ d` (`CoqReals.Rpower_eq_rpow`;
  `zeta_deriv_log_bound_ext_coq` keeps the Rocq `Rpower` hypothesis). `dsk`, `dsGC`,
  `dgtermC` are wave 6's `CZetaDeriv2` definitions; `proj1_sig (dgtermC_cv …)` is
  `∑' n, dgtermC s n`; Rocq's `up` cut is `⌈|Im s|⌉₊`.

  REPOSITORY / MATHLIB IDENTIFICATIONS. `norm_deriv_zetaCont_le_ext`,
  `norm_deriv_zetaCont_le_below` state the bounds for `deriv TDLean.Zeta.zetaCont`; the
  latter in simplified form `e²(L+4)² + 3e² + 16 e³ L` (`e²e²/e = e³`). The regular part
  alone: `‖∑' dgtermC s n‖ ≤ B(L+4)² + 2B + 16B²/(de)` (`norm_tsum_dgtermC_le_ext`).
  At `d → 0` this is not wave 12's bound: there the log tail is telescoped (no `1/(de)`).

  FINDINGS. All true as stated; none vacuous (`zeta_deriv_log_bound_below_nonvacuous`:
  `s = 3/4 + e⁴ i` satisfies the corollary's hypotheses, `Re s < 1`). Redundant hypotheses:
  `0 ≤ d` beside `0 < d` (`dpsum_bound_ext`); `1 − s ≠ 0` follows from `|Im s| ≥ 2`;
  `3 ≤ |Im s|` in the corollary follows from `4 ≤ log|Im s|` (`|Im s| ≥ e⁴ > 54`; dropped in
  `norm_deriv_zetaCont_le_below`); `d ≤ 1/4` is unused in `dtail_term_ext`. The region is
  `1 − d ≤ Re s ≤ 2`, `|Im s| ≥ 2` — a strip of width `1/log|t|` left of `Re s = 1`, where
  `|ζ′| = O(log²|t|)`. Nothing about zeros of ζ or ζ′ is proved, nor anything about `ζ′/ζ`.
  Rocq: standard-library reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaDerivBound
import TDLean.Spectral.RPowerLogTail

namespace TDLean.Spectral.ZetaDerivBoundExt

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.ZetaLogBound

/-! ## A. The two atoms, with the factor `x^d ≤ B` -/

/-- `‖GC s x‖ ≤ B / |Im s|` for `1 − d ≤ Re s`, `x ≥ 1`, `x^d ≤ B`. -/
theorem norm_GC_le_ext (s : ℂ) (d B x : ℝ) (hs : 1 - d ≤ s.re) (hx : 1 ≤ x)
    (ht : 0 < |s.im|) (hB : x ^ d ≤ B) : ‖GC s x‖ ≤ B * |s.im|⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hlow : |s.im| ≤ ‖1 - s‖ := by
    have := Im_le_Cmod (1 - s); simpa [abs_neg] using this
  rw [GC, norm_mul, norm_inv, Cpw_mod, sub_re, one_re, Rpower_eq_rpow hx0]
  have h1 : x ^ (1 - s.re) ≤ B :=
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans hB
  exact mul_le_mul h1 (inv_anti₀ ht hlow) (by positivity)
    ((Real.rpow_nonneg hx0.le _).trans h1)

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dsk_bound_ext.
`‖dsk s x‖ = log x · x^{−Re s} ≤ B · log x / x` for `1 − d ≤ Re s`, `x ≥ 1`, `x^d ≤ B`. -/
theorem dsk_bound_ext (s : ℂ) (d B x : ℝ) (_hd : 0 ≤ d) (hs : 1 - d ≤ s.re) (hx : 1 ≤ x)
    (hB : x ^ d ≤ B) : ‖dsk s x‖ ≤ B * (Real.log x / x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [dsk, norm_mul, norm_neg, norm_one, one_mul, norm_mul, Cpw_mod, Complex.norm_real,
    Real.norm_eq_abs, ln_of_pos hx0, abs_of_nonneg hl, neg_re]
  have H1 : Rpower x (-s.re) ≤ x⁻¹ * x ^ d := by
    rw [Rpower_eq_rpow hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have H2 : x⁻¹ * x ^ d ≤ x⁻¹ * B := mul_le_mul_of_nonneg_left hB (by positivity)
  calc Real.log x * Rpower x (-s.re) ≤ Real.log x * (x⁻¹ * B) :=
        mul_le_mul_of_nonneg_left (H1.trans H2) hl
    _ = B * (Real.log x / x) := by ring

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dsGC_bound_ext.
`‖dsGC s x‖ ≤ B (log x/|Im s| + 1/|Im s|²)` for `1 − d ≤ Re s`, `|Im s| ≥ 2`, `x ≥ 1`,
`x^d ≤ B`. -/
theorem dsGC_bound_ext (s : ℂ) (d B x : ℝ) (_hd : 0 ≤ d) (hs : 1 - d ≤ s.re)
    (ht : 2 ≤ |s.im|) (hx : 1 ≤ x) (hB : x ^ d ≤ B) :
    ‖dsGC s x‖ ≤ B * (Real.log x / |s.im| + (|s.im| * |s.im|)⁻¹) := by
  have hT : 0 < |s.im| := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hG := norm_GC_le_ext s d B x hs hx hT hB
  have hlow : |s.im| ≤ ‖1 - s‖ := by
    have := Im_le_Cmod (1 - s); simpa [abs_neg] using this
  have hinv : ‖(1 - s)⁻¹‖ ≤ |s.im|⁻¹ := by rw [norm_inv]; exact inv_anti₀ hT hlow
  have e : dsGC s x = ((-Real.log x : ℝ) : ℂ) * GC s x + GC s x * (1 - s)⁻¹ := by
    simp only [dsGC, GC, ln_of_pos hx0]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hl]
  have hB0 : 0 ≤ B := (Real.rpow_nonneg hx0.le d).trans hB
  have h1 : Real.log x * ‖GC s x‖ ≤ Real.log x * (B * |s.im|⁻¹) :=
    mul_le_mul_of_nonneg_left hG hl
  have h2 : ‖GC s x‖ * ‖(1 - s)⁻¹‖ ≤ (B * |s.im|⁻¹) * |s.im|⁻¹ :=
    mul_le_mul hG hinv (norm_nonneg _) (by positivity)
  have e2 : B * (Real.log x / |s.im| + (|s.im| * |s.im|)⁻¹)
      = Real.log x * (B * |s.im|⁻¹) + (B * |s.im|⁻¹) * |s.im|⁻¹ := by
    rw [mul_inv]; ring
  rw [e2]; linarith

/-! ## B. The head per-term bound -/

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dhead_term_ext.
`‖dgtermC s n‖ ≤ B (log(n+1)/(n+1) + 2(log(n+2)/|Im s| + 1/|Im s|²))` for `0 ≤ d`,
`1 − d ≤ Re s`, `|Im s| ≥ 2`, `(n+2)^d ≤ B`. -/
theorem dhead_term_ext (s : ℂ) (d B : ℝ) (n : ℕ) (hd : 0 ≤ d) (hs : 1 - d ≤ s.re)
    (ht : 2 ≤ |s.im|) (hB : ((n : ℝ) + 2) ^ d ≤ B) :
    ‖dgtermC s n‖ ≤ B * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
      + 2 * (Real.log ((n : ℝ) + 2) / |s.im| + (|s.im| * |s.im|)⁻¹)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hT : 0 < |s.im| := by linarith
  have hBx : ((n : ℝ) + 1) ^ d ≤ B :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hd).trans hB
  have HB0 : 0 ≤ B := (Real.rpow_nonneg (by linarith) d).trans hB
  have Hmono : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have H1 := dsk_bound_ext s d B _ hd hs hx hBx
  have A := dsGC_bound_ext s d B ((n : ℝ) + 2) hd hs ht (by linarith) hB
  have C := dsGC_bound_ext s d B ((n : ℝ) + 1) hd hs ht hx hBx
  have Hd : Real.log ((n : ℝ) + 1) / |s.im| ≤ Real.log ((n : ℝ) + 2) / |s.im| :=
    div_le_div_of_nonneg_right Hmono hT.le
  have Hd' := mul_le_mul_of_nonneg_left Hd HB0
  rw [dgtermC]
  refine (Cmod_sub_le _ _).trans ?_
  have := Cmod_sub_le (dsGC s ((n : ℝ) + 2)) (dsGC s ((n : ℝ) + 1))
  linarith

/-! ## C. The tail per-term bound at exponent `−(2 − d)` -/

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dtail_term_ext.
`‖dgtermC s n‖ ≤ 2 (n+1)^{−(2−d)} + 2‖s‖ log(n+2) (n+1)^{−(2−d)}` for `0 ≤ d ≤ 1/4`,
`1 − d ≤ Re s`, `s ≠ 1` (`d ≤ 1/4` only gives `Re s ≥ 0`). -/
theorem dtail_term_ext (s : ℂ) (d : ℝ) (n : ℕ) (_hd : 0 ≤ d) (hd4 : d ≤ 4⁻¹)
    (hs : 1 - d ≤ s.re) (hne : 1 - s ≠ 0) :
    ‖dgtermC s n‖ ≤ 2 * ((n : ℝ) + 1) ^ (-(2 - d))
      + 2 * ‖s‖ * (Real.log ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ (-(2 - d))) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have HB := CZetaDeriv3.Cmod_dgtermC_bound s n (by linarith) hne
  rw [CZetaDeriv3.dbound1] at HB
  have Hp : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ ((n : ℝ) + 1) ^ (-(2 - d)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have Hl : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have Hc : 0 ≤ 1 + Real.log ((n : ℝ) + 2) * ‖s‖ := by positivity
  have := mul_le_mul_of_nonneg_left Hp Hc
  calc ‖dgtermC s n‖
      ≤ 2 * ((1 + Real.log ((n : ℝ) + 2) * ‖s‖) * ((n : ℝ) + 1) ^ (-s.re - 1)) := HB
    _ ≤ 2 * ((1 + Real.log ((n : ℝ) + 2) * ‖s‖) * ((n : ℝ) + 1) ^ (-(2 - d))) := by
        linarith
    _ = _ := by ring

/-! ## D. The head sum -/

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dterm_sum_bound.
`∑_{n≤m} (log(n+1)/(n+1) + 2(log(n+2)/T + 1/T²))
  ≤ log(m+1)(log(m+1)+1) + (2/T)(m+1) log(m+2) + (2/T²)(m+1)` for `T ≥ 2`. -/
theorem dterm_sum_bound (T : ℝ) (m : ℕ) (hT : 2 ≤ T) :
    ∑ n ∈ range (m + 1), (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
        + 2 * (Real.log ((n : ℝ) + 2) / T + (T * T)⁻¹))
      ≤ Real.log ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) + 1)
        + 2 / T * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 2))
        + 2 / (T * T) * ((m : ℝ) + 1) := by
  have hT0 : 0 < T := by linarith
  set Lm := Real.log ((m : ℝ) + 1)
  set Lm2 := Real.log ((m : ℝ) + 2)
  have HL : 0 ≤ Lm := Real.log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])
  have hterm : ∀ n ∈ range (m + 1), Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
        + 2 * (Real.log ((n : ℝ) + 2) / T + (T * T)⁻¹)
      ≤ Lm * ((n : ℝ) + 1)⁻¹ + (2 / T * Lm2 + 2 / (T * T)) := by
    intro n hn
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
    have h1 : Real.log ((n : ℝ) + 1) ≤ Lm := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log ((n : ℝ) + 2) ≤ Lm2 := Real.log_le_log (by positivity) (by linarith)
    have hp : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have e1 : Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
        = ((n : ℝ) + 1)⁻¹ * Real.log ((n : ℝ) + 1) := by rw [div_eq_inv_mul]
    have e2 : 2 * (Real.log ((n : ℝ) + 2) / T + (T * T)⁻¹)
        = 2 / T * Real.log ((n : ℝ) + 2) + 2 / (T * T) := by ring
    have i1 : ((n : ℝ) + 1)⁻¹ * Real.log ((n : ℝ) + 1) ≤ Lm * ((n : ℝ) + 1)⁻¹ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hp.le
    have i2 : 2 / T * Real.log ((n : ℝ) + 2) ≤ 2 / T * Lm2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [e1, e2]
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hh := harm_sum_le m
  have : Lm * ∑ n ∈ range (m + 1), ((n : ℝ) + 1)⁻¹ ≤ Lm * (Lm + 1) :=
    mul_le_mul_of_nonneg_left hh HL
  push_cast
  nlinarith

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dhead_sum_ext.
`∑_{n≤m} ‖dgtermC s n‖ ≤ B (log(m+1)(log(m+1)+1) + (2/|t|)(m+1) log(m+2) + (2/|t|²)(m+1))`
for `0 ≤ d`, `1 − d ≤ Re s`, `|Im s| ≥ 2`, `(m+2)^d ≤ B`. -/
theorem dhead_sum_ext (s : ℂ) (d B : ℝ) (m : ℕ) (hd : 0 ≤ d) (hs : 1 - d ≤ s.re)
    (ht : 2 ≤ |s.im|) (hB : ((m : ℝ) + 2) ^ d ≤ B) :
    ∑ n ∈ range (m + 1), ‖dgtermC s n‖
      ≤ B * (Real.log ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) + 1)
        + 2 / |s.im| * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 2))
        + 2 / (|s.im| * |s.im|) * ((m : ℝ) + 1)) := by
  have HB0 : 0 ≤ B := (Real.rpow_nonneg (by positivity) d).trans hB
  have hterm : ∀ n ∈ range (m + 1), ‖dgtermC s n‖
      ≤ B * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
        + 2 * (Real.log ((n : ℝ) + 2) / |s.im| + (|s.im| * |s.im|)⁻¹)) := by
    intro n hn
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
    exact dhead_term_ext s d B n hd hs ht
      ((Real.rpow_le_rpow (by positivity) (by linarith) hd).trans hB)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (dterm_sum_bound _ m ht) HB0

/-! ## E. The partial sums, split at `N ≈ |Im s|` -/

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : dpsum_bound_ext.
Every partial sum `∑_{n≤M} ‖dgtermC s n‖ ≤ B (L+4)² + 2B + 16 B²/(d e)`, `L = log|Im s|`,
for `0 < d ≤ 1/4`, `1 − d ≤ Re s ≤ 2`, `|Im s| ≥ 2`, `B ≥ 1`, `(|Im s| + 3)^d ≤ B`, given a
cut `N ≥ 1` with `|Im s| ≤ N ≤ |Im s| + 1`. -/
theorem dpsum_bound_ext (s : ℂ) (d B : ℝ) (N M : ℕ) (hd : 0 ≤ d) (hd4 : d ≤ 4⁻¹)
    (hd0 : 0 < d) (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hne : 1 - s ≠ 0)
    (hN : 1 ≤ N) (hB1 : 1 ≤ B) (Nlo : |s.im| ≤ N) (Nhi : (N : ℝ) ≤ |s.im| + 1)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ∑ n ∈ range (M + 1), ‖dgtermC s n‖
      ≤ B * (Real.log |s.im| + 4) ^ 2 + 2 * B + 16 * B * B / (d * Real.exp 1) := by
  set T := |s.im| with hTdef
  set L := Real.log T with hLdef
  have hT0 : 0 < T := by linarith
  have HL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hTi : T⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) ht
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hde : 0 < d * Real.exp 1 := mul_pos hd0 he
  have HB0 : 0 ≤ B := by linarith
  have Hbase : ∀ x : ℝ, 1 ≤ x → x ≤ T + 3 → x ^ d ≤ B := fun x h1 h3 =>
    (Real.rpow_le_rpow (by linarith) h3 hd).trans hB
  have Hq0 : 0 ≤ 16 * B * B / (d * Real.exp 1) := by positivity
  -- the head at any cut `m` with `m + 1 ≤ N`
  have Hhead : ∀ m : ℕ, (m : ℝ) + 1 ≤ N →
      ∑ n ∈ range (m + 1), ‖dgtermC s n‖ ≤ B * (L + 4) ^ 2 := by
    intro m hm
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have HS := dhead_sum_ext s d B m hd hs1 ht (Hbase _ (by linarith) (by linarith))
    have Hl1 : Real.log ((m : ℝ) + 1) ≤ L + 2 :=
      (Real.log_le_log (by positivity) (by linarith : (m : ℝ) + 1 ≤ T + 1)).trans
        (ZetaDerivBound.ln_shift_gen 1 T (by norm_num) (by norm_num) ht)
    have Hl2 : Real.log ((m : ℝ) + 2) ≤ L + 2 :=
      (Real.log_le_log (by positivity) (by linarith : (m : ℝ) + 2 ≤ T + 2)).trans
        (ZetaDerivBound.ln_shift_gen 2 T (by norm_num) (by norm_num) ht)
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
    have Hin : Real.log ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) + 1)
        + 2 / T * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 2))
        + 2 / (T * T) * ((m : ℝ) + 1) ≤ (L + 4) ^ 2 := by nlinarith
    exact HS.trans (mul_le_mul_of_nonneg_left Hin HB0)
  have Hsmod : ‖s‖ ≤ 2 + T := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]; linarith
  rcases Nat.lt_or_ge M N with hlt | hge
  · have := Hhead M (by exact_mod_cast hlt)
    linarith
  · obtain ⟨K, rfl⟩ : ∃ K, M = N + K := ⟨M - N, by omega⟩
    have hsplit : ∑ n ∈ range (N + K + 1), ‖dgtermC s n‖
        = ∑ n ∈ range N, ‖dgtermC s n‖ + ∑ i ∈ range (K + 1), ‖dgtermC s (N + i)‖ := by
      rw [show N + K + 1 = N + (K + 1) by ring, sum_range_add]
    rw [hsplit]
    obtain ⟨Nm1, rfl⟩ : ∃ Nm1, N = Nm1 + 1 := ⟨N - 1, by omega⟩
    have Hh := Hhead Nm1 (by push_cast; linarith)
    set N' := Nm1 + 1 with hN'
    have hN'0 : (0 : ℝ) < (N' : ℝ) := by positivity
    have hN'1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN
    set c := 4 / (d * Real.exp 1) with hc
    have hc0 : 0 < c := div_pos (by norm_num) hde
    -- the tail
    have Htail : ∑ i ∈ range (K + 1), ‖dgtermC s (N' + i)‖
        ≤ 2 * (2 * (N' : ℝ) ^ (-(1 - d))) + 2 * ‖s‖ * (c * (N' : ℝ) ^ (-(1 - 2 * d))) := by
      refine (sum_le_sum fun i _ => dtail_term_ext s d (N' + i) hd hd4 hs1 hne).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have T1 := RPowerTail.ptail_delta d N' K hd (by linarith) hN
      have T2 := RPowerLogTail.logptail_ub d N' K hd0 hd4 hN
      have := mul_le_mul_of_nonneg_left T2 (by positivity : (0 : ℝ) ≤ 2 * ‖s‖)
      linarith
    -- size of the two tails
    have hNinv : (N' : ℝ)⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 Nlo
    have HNd : (N' : ℝ) ^ d ≤ B := Hbase _ hN'1 (by linarith)
    have HNd0 : 0 ≤ (N' : ℝ) ^ d := Real.rpow_nonneg hN'0.le d
    have Hr1 : (N' : ℝ) ^ (-(1 - d)) ≤ T⁻¹ * B := by
      rw [show -(1 - d) = -1 + d by ring, Real.rpow_add hN'0, Real.rpow_neg_one]
      exact mul_le_mul hNinv HNd HNd0 (by positivity)
    have Hr2 : (N' : ℝ) ^ (-(1 - 2 * d)) ≤ T⁻¹ * (B * B) := by
      rw [show -(1 - 2 * d) = -1 + (d + d) by ring, Real.rpow_add hN'0, Real.rpow_add hN'0,
        Real.rpow_neg_one]
      exact mul_le_mul hNinv (mul_le_mul HNd HNd HNd0 HB0) (by positivity) (by positivity)
    have Hnum1 : 2 * (2 * (N' : ℝ) ^ (-(1 - d))) ≤ 2 * B := by
      have : T⁻¹ * B ≤ 2⁻¹ * B := mul_le_mul_of_nonneg_right hTi HB0
      linarith
    have Hnum2 : 2 * ‖s‖ * (c * (N' : ℝ) ^ (-(1 - 2 * d)))
        ≤ 16 * B * B / (d * Real.exp 1) := by
      have D1 : 2 * ‖s‖ * (c * (N' : ℝ) ^ (-(1 - 2 * d)))
          ≤ 2 * (2 + T) * (c * (T⁻¹ * (B * B))) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left Hr2 hc0.le)
          (by positivity) (by positivity)
      have D2 : 2 * (2 + T) * (c * (T⁻¹ * (B * B)))
          = (4 * T⁻¹ + 2 * (T * T⁻¹)) * (c * (B * B)) := by ring
      rw [mul_inv_cancel₀ hT0.ne'] at D2
      have D3 : (4 * T⁻¹ + 2 * 1) * (c * (B * B)) ≤ 4 * (c * (B * B)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have D4 : 4 * (c * (B * B)) = 16 * B * B / (d * Real.exp 1) := by
        rw [hc]; ring
      linarith
    have hh : (Nm1 : ℝ) + 1 ≤ (N' : ℝ) := by rw [hN']; push_cast; rfl
    linarith

/-! ## F. The extended derivative bound -/

/-- The regular part: `‖∑' dgtermC s n‖ ≤ B(L+4)² + 2B + 16B²/(de)` on the same region. -/
theorem norm_tsum_dgtermC_le_ext (s : ℂ) (d B : ℝ) (hd0 : 0 < d) (hd4 : d ≤ 4⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ‖∑' n, dgtermC s n‖
      ≤ B * (Real.log |s.im| + 4) ^ 2 + 2 * B + 16 * B * B / (d * Real.exp 1) := by
  have H0 : 0 < s.re := by linarith
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  set T := |s.im|
  set N : ℕ := ⌈T⌉₊
  have Nlo : T ≤ N := Nat.le_ceil T
  have Nhi : (N : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have HN : 1 ≤ N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hP : ∀ M : ℕ, ∑ n ∈ range (M + 1), ‖dgtermC s n‖
      ≤ B * (Real.log T + 4) ^ 2 + 2 * B + 16 * B * B / (d * Real.exp 1) := fun M =>
    dpsum_bound_ext s d B N M hd0.le hd4 hd0 hs1 hs2 ht Hne HN hB1 Nlo Nhi hB
  have hg := (CZetaDeriv3.summable_dgtermC s H0 Hne).hasSum
  have hlim := (hg.tendsto_sum_nat).norm
  refine le_of_tendsto' hlim fun M => ?_
  refine (norm_sum_le _ _).trans ?_
  rcases M with _ | M
  · simp only [range_zero, sum_empty]
    exact (sum_nonneg fun _ _ => norm_nonneg _).trans (hP 0)
  · exact hP M

/-- `‖ζ′(s)‖ ≤ B(L+4)² + 3B + 16B²/(de)`, `L = log|Im s|`, for the repository's
`TDLean.Zeta.zetaCont`, on `0 < d ≤ 1/4`, `1 − d ≤ Re s ≤ 2`, `|Im s| ≥ 2`, `B ≥ 1`,
`(|Im s| + 3)^d ≤ B`. -/
theorem norm_deriv_zetaCont_le_ext (s : ℂ) (d B : ℝ) (hd0 : 0 < d) (hd4 : d ≤ 4⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ‖deriv TDLean.Zeta.zetaCont s‖
      ≤ B * (Real.log |s.im| + 4) ^ 2 + 3 * B + 16 * B * B / (d * Real.exp 1) := by
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [CZetaDeriv3.deriv_zetaCont s (by linarith) Hne]
  refine (norm_add_le _ _).trans ?_
  have hlow : |s.im| ≤ ‖s - 1‖ := by
    have := Im_le_Cmod (s - 1); simpa using this
  have hpole : ‖-((s - 1) ^ 2)⁻¹‖ ≤ 4⁻¹ := by
    rw [norm_neg, norm_inv, norm_pow]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  linarith [norm_tsum_dgtermC_le_ext s d B hd0 hd4 hs1 hs2 ht hB1 hB]

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : zeta_deriv_log_bound_ext.
`‖zDF s‖ ≤ B (log|Im s| + 4)² + 3B + 16 B²/(d e)` for `0 < d ≤ 1/4`, `1 − d ≤ Re s ≤ 2`,
`|Im s| ≥ 2`, `B ≥ 1`, `(|Im s| + 3)^d ≤ B`. -/
theorem zeta_deriv_log_bound_ext (s : ℂ) (d B : ℝ) (hd0 : 0 < d) (hd4 : d ≤ 4⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ‖ZetaDeriv.zDF s‖
      ≤ B * (Real.log |s.im| + 4) ^ 2 + 3 * B + 16 * B * B / (d * Real.exp 1) := by
  rw [ZetaDeriv.zDF_eq_deriv ⟨by linarith, one_sub_ne_zero_of_im s ht⟩]
  exact norm_deriv_zetaCont_le_ext s d B hd0 hd4 hs1 hs2 ht hB1 hB

/-- `zeta_deriv_log_bound_ext` with Rocq's `ln` and `Rpower` hypothesis. -/
theorem zeta_deriv_log_bound_ext_coq (s : ℂ) (d B : ℝ) (hd0 : 0 < d) (hd4 : d ≤ 4⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : Rpower (|s.im| + 3) d ≤ B) :
    ‖ZetaDeriv.zDF s‖
      ≤ B * (ln |s.im| + 4) ^ 2 + 3 * B + 16 * B * B / (d * Real.exp 1) := by
  rw [Rpower_eq_rpow (by linarith)] at hB
  rw [ln_of_pos (by linarith)]
  exact zeta_deriv_log_bound_ext s d B hd0 hd4 hs1 hs2 ht hB1 hB

/-- The choice `d = 1/log|Im s|`, `B = e²` is admissible once `log|Im s| ≥ 4`, `|Im s| ≥ 3`:
`(|Im s| + 3)^{1/log|Im s|} ≤ e²`. -/
theorem rpow_inv_log_le_exp_two (T : ℝ) (h3 : 3 ≤ T) (hln : 4 ≤ Real.log T) :
    (T + 3) ^ (Real.log T)⁻¹ ≤ Real.exp 2 := by
  have hL : 0 < Real.log T := by linarith
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.2
  have Hle : Real.log (T + 3) ≤ 2 * Real.log T := by
    have Hsq : T + 3 ≤ T * T := by nlinarith
    calc Real.log (T + 3) ≤ Real.log (T * T) := Real.log_le_log (by linarith) Hsq
      _ = 2 * Real.log T := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  calc Real.log (T + 3) * (Real.log T)⁻¹ ≤ 2 * Real.log T * (Real.log T)⁻¹ :=
        mul_le_mul_of_nonneg_right Hle (inv_nonneg.2 hL.le)
    _ = 2 := by field_simp

/-- ORACLE: spectral-theory/ZetaDerivBoundExt.v : zeta_deriv_log_bound_below.
For `|Im s| ≥ 3`, `log|Im s| ≥ 4`, `1 − 1/log|Im s| ≤ Re s ≤ 2`:
`‖zDF s‖ ≤ e² (L + 4)² + 3e² + 16 e² e² L / e`, `L = log|Im s|`. -/
theorem zeta_deriv_log_bound_below (s : ℂ) (h3 : 3 ≤ |s.im|) (hln : 4 ≤ Real.log |s.im|)
    (hs1 : 1 - (Real.log |s.im|)⁻¹ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖ZetaDeriv.zDF s‖ ≤ Real.exp 2 * (Real.log |s.im| + 4) ^ 2 + 3 * Real.exp 2
      + 16 * Real.exp 2 * Real.exp 2 * Real.log |s.im| / Real.exp 1 := by
  have hL : 0 < Real.log |s.im| := by linarith
  have Hd0 : 0 < (Real.log |s.im|)⁻¹ := inv_pos.2 hL
  have Hd4 : (Real.log |s.im|)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hln
  have HB1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have H := zeta_deriv_log_bound_ext s _ _ Hd0 Hd4 hs1 hs2 (by linarith) HB1
    (rpow_inv_log_le_exp_two _ h3 hln)
  have E : 16 * Real.exp 2 * Real.exp 2 / ((Real.log |s.im|)⁻¹ * Real.exp 1)
      = 16 * Real.exp 2 * Real.exp 2 * Real.log |s.im| / Real.exp 1 := by
    field_simp
  rwa [E] at H

/-- The corollary for the repository's ζ, simplified: `3 ≤ |Im s|` dropped (it follows from
`log|Im s| ≥ 4`) and `e²e²/e = e³`. For `log|Im s| ≥ 4`, `1 − 1/log|Im s| ≤ Re s ≤ 2`:
`‖ζ′(s)‖ ≤ e² (L + 4)² + 3e² + 16 e³ L`. -/
theorem norm_deriv_zetaCont_le_below (s : ℂ) (hln : 4 ≤ Real.log |s.im|)
    (hs1 : 1 - (Real.log |s.im|)⁻¹ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv TDLean.Zeta.zetaCont s‖ ≤ Real.exp 2 * (Real.log |s.im| + 4) ^ 2
      + 3 * Real.exp 2 + 16 * Real.exp 3 * Real.log |s.im| := by
  have hT0 : 0 < |s.im| := by
    rcases (abs_nonneg s.im).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hln; norm_num at hln
  have h3 : 3 ≤ |s.im| := by
    have h4 : Real.exp 4 ≤ |s.im| := (Real.le_log_iff_exp_le hT0).1 hln
    have := Real.add_one_le_exp 4
    linarith
  have hL : 0 < Real.log |s.im| := by linarith
  have H := zeta_deriv_log_bound_below s h3 hln hs1 hs2
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s (by linarith)
  have Hre : 0 < s.re := by
    have : (Real.log |s.im|)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hln
    linarith
  rw [ZetaDeriv.zDF_eq_deriv ⟨Hre, Hne⟩] at H
  have E : 16 * Real.exp 2 * Real.exp 2 * Real.log |s.im| / Real.exp 1
      = 16 * Real.exp 3 * Real.log |s.im| := by
    have e3 : Real.exp 3 * Real.exp 1 = Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [div_eq_iff (Real.exp_pos 1).ne']
    linear_combination (-16 * Real.log |s.im|) * e3
  linarith

/-- Non-vacuity, with `Re s < 1`: `s = 3/4 + e⁴ i` satisfies the corollary's hypotheses
(`|Im s| = e⁴`, `log|Im s| = 4`, `1 − 1/4 = Re s`). -/
theorem zeta_deriv_log_bound_below_nonvacuous :
    let s : ℂ := 3 / 4 + (Real.exp 4 : ℂ) * I
    3 ≤ |s.im| ∧ 4 ≤ Real.log |s.im| ∧ 1 - (Real.log |s.im|)⁻¹ ≤ s.re ∧ s.re ≤ 2 ∧
      s.re < 1 := by
  intro s
  have him : s.im = Real.exp 4 := by
    simp only [s, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; norm_num
  have hre : s.re = 3 / 4 := by
    simp only [s, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; norm_num
  have habs : |s.im| = Real.exp 4 := by rw [him, abs_of_pos (Real.exp_pos 4)]
  rw [habs, Real.log_exp, hre]
  refine ⟨?_, le_rfl, by norm_num, by norm_num, by norm_num⟩
  have := Real.add_one_le_exp 4
  linarith

end TDLean.Spectral.ZetaDerivBoundExt
