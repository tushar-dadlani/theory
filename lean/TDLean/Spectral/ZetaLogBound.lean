/-
  TDLean.Spectral.ZetaLogBound

  ORACLE: spectral-theory/ZetaLogBound.v

  WHAT IS PROVED. A logarithmic bound on `|ζ|` (not on `log ζ`, and not on `ζ'/ζ`): for
  `1 ≤ Re s ≤ 2` and `|Im s| ≥ 2`,
      `|zF s| ≤ log |Im s| + 10`                                   (`zeta_log_bound`),
  with `zF` the total ζ of `ZetaFn` (here `= TDLean.Zeta.zetaCont s`, `zetaCont_log_bound`).
  The proof re-estimates the first-order Euler–Maclaurin series `ζ(s) = 1/(s−1) + ∑ gtermC s n`
  (wave 3 `CZetaTerm`, wave 8 `CZeta`), split at `N ≈ |Im s|`:
  * head (`head_term`, `head_sum`): `|gtermC s n| ≤ 1/(n+1) + 2/|Im s|` for `Re s ≥ 1`,
    since `|1 − s| ≥ |Im s|` bounds the antiderivative term; the first `m+1` terms sum to at
    most `log(m+1) + 1 + 2(m+1)/|Im s|` (`harm_sum_le`: `∑_{n≤m} 1/(n+1) ≤ log(m+1) + 1`);
  * tail (`tail_term`, `tail_tele`): `|gtermC s n| ≤ 2|s|/(n+1)²` for `Re s ≥ 1`, and
    `∑_{i≤K} 1/(N+i+1)² ≤ 1/N`;
  * `psum_bound_N`: every partial sum of `|gtermC s n|` is `≤ log|Im s| + 9` when the cut
    `N ≥ 1` has `|Im s| ≤ N ≤ |Im s| + 1`;
  * `zeta_log_bound`: the pole term adds `1/|s−1| ≤ 1/2`.
  Helpers `ln_nonneg`, `Rpower_exp_le`, `Rpower_m1`, `Rpower_0'`, `Rpower_m2`, `Cmod_sub_le`,
  `Im_le_Cmod`, `ln_le'`, `ln_shift`. All 16 Rocq results are ported with their names.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`; Rocq's `ln` on positive arguments is
  `Real.log` (`CoqReals.ln_of_pos`; every `ln` here has a positive argument, and `ln_nonneg`,
  `ln_le'` are stated for `Real.log` under the same positivity hypotheses); `Rpower` is
  `CoqReals.Rpower` (`= rpow` for positive bases); `INR (S n)` is `(n : ℝ) + 1`;
  `sum_f_R0 f m` is `∑ n ∈ range (m+1), f n`; `Cpsum` likewise (`CSeries.Cpsum_eq`);
  `proj1_sig (gtermC_cv …)` is `Classical.choose`, `= TDLean.Zeta.zetaDiffSum s`.

  REPOSITORY / MATHLIB IDENTIFICATIONS. `harm_sum_le` is mathlib's
  `harmonic_le_one_add_log` (`harmonic (m+1)`); `zeta_log_bound` is stated for the
  repository's `TDLean.Zeta.zetaCont` as `zetaCont_log_bound`, and for its regular part
  `‖zetaDiffSum s‖ ≤ log|Im s| + 9` (`norm_zetaDiffSum_log_bound`). It sharpens wave 9's
  polynomial bound `ZetaStripBound.norm_zetaCont_le_sharp` (`O(|s|)`) to `O(log |t|)` on the
  strip `1 ≤ σ ≤ 2`.

  FINDINGS. All true as stated; nothing vacuous (the region `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2` is
  nonempty, e.g. `s = 1 + 2i`). The hypothesis `Re s ≤ 2` is used only to bound
  `|s| ≤ 2 + |Im s|`. The header's motivation (zero-free regions of width `~ ln⁻⁹ t`, the
  numerical comparison at `t = 10⁴`) is not a theorem of the file; nothing about zeros of ζ is
  proved, and there is no bound on `log ζ` or `ζ'/ζ` here. Rocq: standard-library reals;
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.ZetaStripBound
import TDLean.Spectral.HarmonicSum

namespace TDLean.Spectral.ZetaLogBound

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZeta

/-! ## A. `Rpower` helpers -/

/-- ORACLE: spectral-theory/ZetaLogBound.v : ln_nonneg. -/
theorem ln_nonneg (x : ℝ) (hx : 1 ≤ x) : 0 ≤ Real.log x := Real.log_nonneg hx

/-- ORACLE: spectral-theory/ZetaLogBound.v : Rpower_exp_le. -/
theorem Rpower_exp_le (x a b : ℝ) (hx : 1 ≤ x) (hab : a ≤ b) : Rpower x a ≤ Rpower x b := by
  rw [Rpower_eq_rpow (by linarith), Rpower_eq_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hx hab

/-- ORACLE: spectral-theory/ZetaLogBound.v : Rpower_m1. -/
theorem Rpower_m1 (x : ℝ) (hx : 0 < x) : Rpower x (-1) = x⁻¹ := by
  rw [Rpower_eq_rpow hx, Real.rpow_neg_one]

/-- ORACLE: spectral-theory/ZetaLogBound.v : Rpower_0'. (Every base.) -/
theorem Rpower_0' (x : ℝ) : Rpower x 0 = 1 := by simp [Rpower]

/-- ORACLE: spectral-theory/ZetaLogBound.v : Rpower_m2. -/
theorem Rpower_m2 (x : ℝ) (hx : 0 < x) : Rpower x (-2) = (x * x)⁻¹ := by
  rw [Rpower_eq_rpow hx, Real.rpow_neg hx.le, ← sq, ← Real.rpow_natCast]; norm_num

/-! ## B. Norm helpers -/

/-- ORACLE: spectral-theory/ZetaLogBound.v : Cmod_sub_le. -/
theorem Cmod_sub_le (a b : ℂ) : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b

/-- ORACLE: spectral-theory/ZetaLogBound.v : Im_le_Cmod. -/
theorem Im_le_Cmod (w : ℂ) : |w.im| ≤ ‖w‖ := abs_im_le_norm w

/-! ## C. The harmonic bound -/

/-- ORACLE: spectral-theory/ZetaLogBound.v : harm_sum_le.
`∑_{n=0}^{m} 1/(n+1) ≤ log(m+1) + 1` (mathlib's `harmonic_le_one_add_log`). -/
theorem harm_sum_le (m : ℕ) :
    ∑ n ∈ range (m + 1), ((n : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) + 1 := by
  have h := harmonic_le_one_add_log (m + 1)
  have e : ((harmonic (m + 1) : ℚ) : ℝ) = ∑ n ∈ range (m + 1), ((n : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  push_cast at h
  rw [← e]; linarith

/-! ## D. The telescoping tail -/

/-- ORACLE: spectral-theory/ZetaLogBound.v : tail_tele.
`∑_{i=0}^{K} 1/(N+i+1)² ≤ 1/N` for `N ≥ 1`. -/
theorem tail_tele (N K : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (K + 1), (((N + i : ℕ) : ℝ) + 1)⁻¹ * (((N + i : ℕ) : ℝ) + 1)⁻¹ ≤ (N : ℝ)⁻¹ := by
  have hkey : ∀ i : ℕ, (((N + i : ℕ) : ℝ) + 1)⁻¹ * (((N + i : ℕ) : ℝ) + 1)⁻¹
      ≤ ((N + i : ℕ) : ℝ)⁻¹ - ((N + (i + 1) : ℕ) : ℝ)⁻¹ := by
    intro i
    have h1 : (0 : ℝ) < ((N + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + i)
    have e : ((N + (i + 1) : ℕ) : ℝ) = ((N + i : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    set a : ℝ := ((N + i : ℕ) : ℝ)
    rw [← mul_inv, inv_sub_inv h1.ne' (by positivity)]
    rw [div_eq_mul_inv, show a + 1 - a = 1 by ring, one_mul]
    exact inv_anti₀ (by positivity) (by nlinarith)
  refine (sum_le_sum fun i _ => hkey i).trans ?_
  rw [sum_range_sub' (fun i => ((N + i : ℕ) : ℝ)⁻¹)]
  simp only [add_zero]
  have : (0 : ℝ) ≤ ((N + (K + 1) : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-! ## E. The head per-term bound -/

theorem norm_GC_le (s : ℂ) (x : ℝ) (hs : 1 ≤ s.re) (hx : 1 ≤ x) (ht : 0 < |s.im|) :
    ‖GC s x‖ ≤ |s.im|⁻¹ := by
  have hlow : |s.im| ≤ ‖1 - s‖ := by
    have := Im_le_Cmod (1 - s); simpa [abs_neg] using this
  rw [GC, norm_mul, norm_inv, Cpw_mod]
  have h1 : Rpower x (1 - s).re ≤ 1 := by
    have := Rpower_exp_le x (1 - s).re 0 hx (by simp; linarith)
    rwa [Rpower_0'] at this
  have h2 : 0 < Rpower x (1 - s).re := Real.exp_pos _
  have h3 : ‖1 - s‖⁻¹ ≤ |s.im|⁻¹ := inv_anti₀ ht hlow
  have h4 : 0 ≤ ‖1 - s‖⁻¹ := by positivity
  nlinarith

/-- ORACLE: spectral-theory/ZetaLogBound.v : head_term.
`|gtermC s n| ≤ 1/(n+1) + 2/|Im s|` for `Re s ≥ 1`, `|Im s| ≥ 2`. -/
theorem head_term (s : ℂ) (n : ℕ) (hs : 1 ≤ s.re) (ht : 2 ≤ |s.im|) :
    ‖gtermC s n‖ ≤ ((n : ℝ) + 1)⁻¹ + 2 / |s.im| := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hT : 0 < |s.im| := by linarith
  have hg : ‖gC s ((n : ℝ) + 1)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    rw [gC, Cpw_mod, ← Rpower_m1 _ (by linarith)]
    exact Rpower_exp_le _ _ _ hx (by simp; linarith)
  have hG1 := norm_GC_le s ((n : ℝ) + 1) hs hx hT
  have hG2 := norm_GC_le s ((n : ℝ) + 2) hs (by linarith) hT
  rw [gtermC]
  refine (Cmod_sub_le _ _).trans ?_
  have := Cmod_sub_le (GC s ((n : ℝ) + 2)) (GC s ((n : ℝ) + 1))
  rw [show 2 / |s.im| = |s.im|⁻¹ + |s.im|⁻¹ by ring]
  linarith

/-! ## F. The tail per-term bound -/

/-- ORACLE: spectral-theory/ZetaLogBound.v : tail_term.
`|gtermC s n| ≤ 2|s|/(n+1)²` for `Re s ≥ 1`, `s ≠ 1`. -/
theorem tail_term (s : ℂ) (n : ℕ) (hs : 1 ≤ s.re) (hne : 1 - s ≠ 0) :
    ‖gtermC s n‖ ≤ 2 * ‖s‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have HB := Cmod_gtermC_bound s n (by linarith) hne
  have Hp : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ := by
    rw [← Rpower_m2 _ (by linarith), ← Rpower_eq_rpow (by linarith)]
    exact Rpower_exp_le _ _ _ hx (by linarith)
  have := norm_nonneg s
  nlinarith

/-! ## G. The partial sums, split at `N ≈ |Im s|` -/

/-- ORACLE: spectral-theory/ZetaLogBound.v : ln_le'. -/
theorem ln_le' (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- ORACLE: spectral-theory/ZetaLogBound.v : ln_shift. `log(t+1) ≤ log t + 1` for `t ≥ 2`. -/
theorem ln_shift (t : ℝ) (ht : 2 ≤ t) : Real.log (t + 1) ≤ Real.log t + 1 := by
  have h1 : Real.log (t + 1) ≤ Real.log (3 / 2 * t) := ln_le' _ _ (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have h2 : Real.log (3 / 2) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num); linarith
  linarith

/-- ORACLE: spectral-theory/ZetaLogBound.v : head_sum.
`∑_{n≤m} |gtermC s n| ≤ log(m+1) + 1 + (2/|Im s|)(m+1)`. -/
theorem head_sum (s : ℂ) (m : ℕ) (hs : 1 ≤ s.re) (ht : 2 ≤ |s.im|) :
    ∑ n ∈ range (m + 1), ‖gtermC s n‖
      ≤ Real.log ((m : ℝ) + 1) + 1 + 2 / |s.im| * ((m : ℝ) + 1) := by
  refine (sum_le_sum fun n _ => head_term s n hs ht).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have := harm_sum_le m
  push_cast
  linarith

/-- ORACLE: spectral-theory/ZetaLogBound.v : psum_bound_N.
Every partial sum `∑_{n≤M} |gtermC s n|` is `≤ log|Im s| + 9`, for `1 ≤ Re s ≤ 2`,
`|Im s| ≥ 2`, given a cut `N ≥ 1` with `|Im s| ≤ N ≤ |Im s| + 1`. -/
theorem psum_bound_N (s : ℂ) (N M : ℕ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|)
    (hne : 1 - s ≠ 0) (hN : 1 ≤ N) (Nlo : |s.im| ≤ N) (Nhi : (N : ℝ) ≤ |s.im| + 1) :
    ∑ n ∈ range (M + 1), ‖gtermC s n‖ ≤ Real.log |s.im| + 9 := by
  set T := |s.im| with hTdef
  have hT0 : 0 < T := by linarith
  -- the head estimate at any cut `m` with `m + 1 ≤ N`
  have Hhead : ∀ m : ℕ, (m : ℝ) + 1 ≤ N →
      ∑ n ∈ range (m + 1), ‖gtermC s n‖ ≤ Real.log T + 5 := by
    intro m hm
    have HS := head_sum s m hs1 ht
    have Hl1 : Real.log ((m : ℝ) + 1) ≤ Real.log (T + 1) := ln_le' _ _ (by positivity) (by linarith)
    have Hl2 := ln_shift T ht
    have Hlin : 2 / T * ((m : ℝ) + 1) ≤ 3 := by
      have H1 : 2 / T * ((m : ℝ) + 1) ≤ 2 / T * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have H2 : 2 / T * (T + 1) = 2 + 2 / T := by field_simp
      have H3 : 2 / T ≤ 1 := by rw [div_le_one hT0]; linarith
      linarith
    linarith
  have Hsmod : ‖s‖ ≤ 2 + T := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]; linarith
  rcases Nat.lt_or_ge M N with hlt | hge
  · -- all head
    have := Hhead M (by exact_mod_cast hlt)
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ T by linarith)]
  · -- split at `N`
    obtain ⟨K, rfl⟩ : ∃ K, M = N + K := ⟨M - N, by omega⟩
    have hsplit : ∑ n ∈ range (N + K + 1), ‖gtermC s n‖
        = ∑ n ∈ range N, ‖gtermC s n‖ + ∑ i ∈ range (K + 1), ‖gtermC s (N + i)‖ := by
      rw [show N + K + 1 = N + (K + 1) by ring, sum_range_add]
    rw [hsplit]
    obtain ⟨Nm1, rfl⟩ : ∃ Nm1, N = Nm1 + 1 := ⟨N - 1, by omega⟩
    have Hh := Hhead Nm1 (by push_cast; linarith)
    have Htail : ∑ i ∈ range (K + 1), ‖gtermC s (Nm1 + 1 + i)‖
        ≤ 2 * ‖s‖ * ((Nm1 + 1 : ℕ) : ℝ)⁻¹ := by
      refine (sum_le_sum fun i _ => tail_term s (Nm1 + 1 + i) hs1 hne).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_of_eq_of_le ?_ (tail_tele (Nm1 + 1) K (by omega))
      refine sum_congr rfl fun i _ => ?_
      rw [mul_inv]
    have Hnum : 2 * ‖s‖ * ((Nm1 + 1 : ℕ) : ℝ)⁻¹ ≤ 4 := by
      have H2 : ((Nm1 + 1 : ℕ) : ℝ)⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 Nlo
      have H3 : 0 ≤ ((Nm1 + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have H4 : 2 * ‖s‖ * ((Nm1 + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (2 + T) * T⁻¹ :=
        mul_le_mul (by linarith) H2 H3 (by linarith)
      have H5 : 2 * (2 + T) * T⁻¹ = 2 + 4 / T := by field_simp; ring
      have H6 : 4 / T ≤ 2 := by rw [div_le_iff₀ hT0]; linarith
      linarith
    linarith

/-! ## H. The logarithmic bound -/

theorem one_sub_ne_zero_of_im (s : ℂ) (ht : 2 ≤ |s.im|) : 1 - s ≠ 0 := by
  intro h
  have : s.im = 0 := by
    have := congrArg Complex.im h
    simpa [sub_im, neg_eq_zero] using this
  rw [this, abs_zero] at ht; linarith

/-- `‖ζ(s) − 1/(s−1)‖ ≤ log|Im s| + 9` on `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2`. -/
theorem norm_zetaDiffSum_log_bound (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2)
    (ht : 2 ≤ |s.im|) : ‖TDLean.Zeta.zetaDiffSum s‖ ≤ Real.log |s.im| + 9 := by
  have H0 : 0 < s.re := by linarith
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  set T := |s.im|
  set N : ℕ := ⌈T⌉₊
  have Nlo : T ≤ N := Nat.le_ceil T
  have Nhi : (N : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have HN : 1 ≤ N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hg := gtermC_hasSum s H0 Hne
  have hlim := (hg.tendsto_sum_nat).norm
  refine le_of_tendsto' hlim fun M => ?_
  refine (norm_sum_le _ _).trans ?_
  rcases M with _ | M
  · simp only [range_zero, sum_empty]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ T by linarith)]
  · exact psum_bound_N s N M hs1 hs2 ht Hne HN Nlo Nhi

/-- ORACLE: spectral-theory/ZetaLogBound.v : zeta_log_bound.
`|ζ(s)| ≤ log|Im s| + 10` for `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2` (`zF` the total ζ of `ZetaFn`). -/
theorem zeta_log_bound (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖ZetaFn.zF s‖ ≤ Real.log |s.im| + 10 := by
  have H0 : 0 < s.re := by linarith
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [ZetaFn.zF_eq_zetaCont ⟨H0, Hne⟩, TDLean.Zeta.zetaCont]
  refine (norm_add_le _ _).trans ?_
  have hlow : |s.im| ≤ ‖s - 1‖ := by
    have := Im_le_Cmod (s - 1); simpa using this
  have hpole : ‖1 / (s - 1)‖ ≤ 2⁻¹ := by
    rw [one_div, norm_inv]; exact inv_anti₀ (by norm_num) (by linarith)
  linarith [norm_zetaDiffSum_log_bound s hs1 hs2 ht]

/-- `zeta_log_bound` for the repository's ζ, `TDLean.Zeta.zetaCont`. -/
theorem zetaCont_log_bound (s : ℂ) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) :
    ‖TDLean.Zeta.zetaCont s‖ ≤ Real.log |s.im| + 10 := by
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [← ZetaFn.zF_eq_zetaCont ⟨by linarith, Hne⟩]
  exact zeta_log_bound s hs1 hs2 ht

/-- The hypotheses are satisfiable: `s = 1 + 2i`. -/
theorem zeta_log_bound_nonvacuous :
    1 ≤ (1 + 2 * I).re ∧ (1 + 2 * I).re ≤ 2 ∧ 2 ≤ |(1 + 2 * I).im| := by
  simp

end TDLean.Spectral.ZetaLogBound
