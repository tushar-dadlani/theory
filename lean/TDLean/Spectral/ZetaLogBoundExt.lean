/-
  TDLean.Spectral.ZetaLogBoundExt

  ORACLE: spectral-theory/ZetaLogBoundExt.v

  WHAT IS PROVED. Wave 11's logarithmic bound on `|ζ|` (`ZetaLogBound.zeta_log_bound`, on
  `1 ≤ Re s ≤ 2`) extended to a strip reaching *below* `Re s = 1`: for `0 ≤ d ≤ 1/2`,
  `1 − d ≤ Re s ≤ 2`, `|Im s| ≥ 2`, `B ≥ 1` and `(|Im s| + 3)^d ≤ B`,
      `|zF s| ≤ B · (log |Im s| + 15)`                         (`zeta_log_bound_ext`),
  and the instantiation `d = 1/log|t|`, `B = e²`: for `|Im s| ≥ 3`, `log|Im s| ≥ 2`,
  `1 − 1/log|Im s| ≤ Re s ≤ 2`,
      `|zF s| ≤ e² · (log |Im s| + 15)`                         (`zeta_log_bound_below`).
  The proof is wave 11's, re-estimated with the extra factor `x^d ≤ B` in the head
  (`head_term_ext`, `head_sum_ext`: `|gtermC s n| ≤ B(1/(n+1) + 2/|Im s|)`), and the tail at
  exponent `−(2−d)` (`tail_term_ext`) summed by `RPowerTail.ptail_delta` instead of
  telescoping; the partial sums are `≤ B(log|Im s| + 13)` (`psum_bound_ext`), the pole adds
  `1/|s−1| ≤ 1/2`. All 6 Rocq results are ported with their names.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `zF` is `ZetaFn.zF`; Rocq's `ln` on positive
  arguments is `Real.log`; `Rpower x d` with `x > 0` is `x ^ d` (`CoqReals.Rpower_eq_rpow`,
  exact for positive bases — every base here is `≥ 1`), so hypotheses are stated with `rpow`;
  `INR (S n)` is `(n : ℝ) + 1`; `sum_f_R0 f m` is `∑ n ∈ range (m+1), f n`; `/ 2` is `2⁻¹`;
  `Cminus C1 s <> C0` is `1 − s ≠ 0`.

  REPOSITORY IDENTIFICATIONS. `zF s = TDLean.Zeta.zetaCont s` on the region
  (`ZetaFn.zF_eq_zetaCont`), so the results are stated for the repository's ζ as
  `zetaCont_log_bound_ext`, `zetaCont_log_bound_below`, and for its regular part
  `‖zetaDiffSum s‖ ≤ B(log|Im s| + 13)` (`norm_zetaDiffSum_log_bound_ext`). At `d = 0, B = 1`
  this recovers wave 11's region with constant `15` (wave 11 has `10`).

  FINDINGS. All true as stated; nothing vacuous: `s = 1 + 10i` satisfies the hypotheses of
  `zeta_log_bound_below` (`log 10 ≥ 2`, `zeta_log_bound_below_nonvacuous`), and for
  `d = 1/2` the strip reaches `Re s = 1/2`. In `zeta_log_bound_ext` the hypothesis `1 ≤ B` is
  implied by `(|Im s| + 3)^d ≤ B` (the left side is `≥ 1`); in `zeta_log_bound_below` the
  hypothesis `3 ≤ |Im s|` is implied by `2 ≤ log|Im s|` (`|Im s| ≥ e² > 7`); in
  `tail_term_ext` the hypotheses `0 ≤ d`, `d ≤ 1/2` are not needed. The header's
  motivation (the mean value segment from a zero `β < 1`, "Tier B link [4]") is not a theorem
  of the file: nothing about zeros of ζ is proved. Axioms `[propext, Classical.choice,
  Quot.sound]` (Rocq: "Axiom-clean" over the standard-library reals).
-/
import TDLean.Spectral.ZetaLogBound
import TDLean.Spectral.RPowerTail
import TDLean.Spectral.RPowerLogTail

namespace TDLean.Spectral.ZetaLogBoundExt

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZeta TDLean.Spectral.ZetaLogBound

/-! ## A. The head per-term bound, with the `x^d` factor -/

/-- `x^{-1+d} = x⁻¹ · x^d` for `x > 0`. -/
theorem rpow_neg_one_add {x : ℝ} (hx : 0 < x) (d : ℝ) : x ^ (-1 + d) = x⁻¹ * x ^ d := by
  rw [Real.rpow_add hx, Real.rpow_neg_one]

/-- `‖GC s x‖ ≤ B/|Im s|` when `x ≥ 1`, `x^d ≤ B`, `1 − d ≤ Re s`. -/
theorem norm_GC_le_ext (s : ℂ) (d B x : ℝ) (_hd : 0 ≤ d) (hs : 1 - d ≤ s.re) (hx : 1 ≤ x)
    (hBx : x ^ d ≤ B) (ht : 0 < |s.im|) : ‖GC s x‖ ≤ B * |s.im|⁻¹ := by
  have hlow : |s.im| ≤ ‖1 - s‖ := by
    have := Im_le_Cmod (1 - s); simpa [abs_neg] using this
  rw [GC, norm_mul, norm_inv, Cpw_mod, Rpower_eq_rpow (by linarith)]
  have h1 : x ^ (1 - s).re ≤ B :=
    (Real.rpow_le_rpow_of_exponent_le hx (by simp; linarith)).trans hBx
  have h2 : 0 < x ^ (1 - s).re := Real.rpow_pos_of_pos (by linarith) _
  have h3 : ‖1 - s‖⁻¹ ≤ |s.im|⁻¹ := inv_anti₀ ht hlow
  have h4 : 0 ≤ ‖1 - s‖⁻¹ := by positivity
  exact mul_le_mul h1 h3 h4 (h2.le.trans h1)

/-- ORACLE: spectral-theory/ZetaLogBoundExt.v : head_term_ext.
`|gtermC s n| ≤ B (1/(n+1) + 2/|Im s|)` for `0 ≤ d`, `1 − d ≤ Re s`, `|Im s| ≥ 2`,
`(n+2)^d ≤ B`. -/
theorem head_term_ext (s : ℂ) (d B : ℝ) (n : ℕ) (hd : 0 ≤ d) (hs : 1 - d ≤ s.re)
    (ht : 2 ≤ |s.im|) (hB : ((n : ℝ) + 2) ^ d ≤ B) :
    ‖gtermC s n‖ ≤ B * (((n : ℝ) + 1)⁻¹ + 2 / |s.im|) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hT : 0 < |s.im| := by linarith
  have hBx : ((n : ℝ) + 1) ^ d ≤ B :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hd).trans hB
  have hg : ‖gC s ((n : ℝ) + 1)‖ ≤ B * ((n : ℝ) + 1)⁻¹ := by
    rw [gC, Cpw_mod, Rpower_eq_rpow (by linarith)]
    have h1 : ((n : ℝ) + 1) ^ (-s).re ≤ ((n : ℝ) + 1) ^ (-1 + d) :=
      Real.rpow_le_rpow_of_exponent_le hx (by simp; linarith)
    rw [rpow_neg_one_add (by linarith)] at h1
    have h3 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  have hG1 := norm_GC_le_ext s d B ((n : ℝ) + 1) hd hs hx hBx hT
  have hG2 := norm_GC_le_ext s d B ((n : ℝ) + 2) hd hs (by linarith) hB hT
  rw [gtermC]
  refine (Cmod_sub_le _ _).trans ?_
  have := Cmod_sub_le (GC s ((n : ℝ) + 2)) (GC s ((n : ℝ) + 1))
  have e : B * (((n : ℝ) + 1)⁻¹ + 2 / |s.im|)
      = B * ((n : ℝ) + 1)⁻¹ + (B * |s.im|⁻¹ + B * |s.im|⁻¹) := by ring
  rw [e]
  linarith

/-! ## B. The tail per-term bound, at exponent `−(2−d)` -/

/-- ORACLE: spectral-theory/ZetaLogBoundExt.v : tail_term_ext.
`|gtermC s n| ≤ 2|s| (n+1)^{−(2−d)}` for `0 ≤ d ≤ 1/2`, `1 − d ≤ Re s`, `s ≠ 1`. -/
theorem tail_term_ext (s : ℂ) (d : ℝ) (n : ℕ) (_hd : 0 ≤ d) (hd2 : d ≤ 2⁻¹)
    (hs : 1 - d ≤ s.re) (hne : 1 - s ≠ 0) :
    ‖gtermC s n‖ ≤ 2 * ‖s‖ * ((n : ℝ) + 1) ^ (-(2 - d)) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have HB := Cmod_gtermC_bound s n (by linarith) hne
  have Hp : ((n : ℝ) + 1) ^ (-s.re - 1) ≤ ((n : ℝ) + 1) ^ (-(2 - d)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have := norm_nonneg s
  nlinarith

/-! ## C. The head sum -/

/-- ORACLE: spectral-theory/ZetaLogBoundExt.v : head_sum_ext.
`∑_{n≤m} |gtermC s n| ≤ B (log(m+1) + 1 + (2/|Im s|)(m+1))` given `(m+2)^d ≤ B`. -/
theorem head_sum_ext (s : ℂ) (d B : ℝ) (m : ℕ) (hd : 0 ≤ d) (hs : 1 - d ≤ s.re)
    (ht : 2 ≤ |s.im|) (hB : ((m : ℝ) + 2) ^ d ≤ B) :
    ∑ n ∈ range (m + 1), ‖gtermC s n‖
      ≤ B * (Real.log ((m : ℝ) + 1) + 1 + 2 / |s.im| * ((m : ℝ) + 1)) := by
  refine (sum_le_sum fun n hn => head_term_ext s d B n hd hs ht ?_).trans ?_
  · have hn' : (n : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
    exact (Real.rpow_le_rpow (by positivity) (by linarith) hd).trans hB
  · have hB0 : 0 ≤ B := (Real.rpow_nonneg (by positivity) _).trans hB
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have := harm_sum_le m
    push_cast
    linarith

/-! ## D. The partial sums, split at `N ≈ |Im s|` -/

/-- ORACLE: spectral-theory/ZetaLogBoundExt.v : psum_bound_ext.
Every partial sum `∑_{n≤M} |gtermC s n|` is `≤ B (log|Im s| + 13)`, for `0 ≤ d ≤ 1/2`,
`1 − d ≤ Re s ≤ 2`, `|Im s| ≥ 2`, `B ≥ 1`, `(|Im s| + 3)^d ≤ B`, given a cut `N ≥ 1` with
`|Im s| ≤ N ≤ |Im s| + 1`. -/
theorem psum_bound_ext (s : ℂ) (d B : ℝ) (N M : ℕ) (hd : 0 ≤ d) (hd2 : d ≤ 2⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hne : 1 - s ≠ 0) (hN : 1 ≤ N)
    (hB1 : 1 ≤ B) (Nlo : |s.im| ≤ N) (Nhi : (N : ℝ) ≤ |s.im| + 1)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ∑ n ∈ range (M + 1), ‖gtermC s n‖ ≤ B * (Real.log |s.im| + 13) := by
  set T := |s.im| with hTdef
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have Hbase : ∀ x : ℝ, 1 ≤ x → x ≤ T + 3 → x ^ d ≤ B := fun x hx1 hx3 =>
    (Real.rpow_le_rpow (by linarith) hx3 hd).trans hB
  have Hhead : ∀ m : ℕ, (m : ℝ) + 1 ≤ N →
      ∑ n ∈ range (m + 1), ‖gtermC s n‖ ≤ B * (Real.log T + 5) := by
    intro m hm
    have HS := head_sum_ext s d B m hd hs1 ht
      (Hbase _ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) (by linarith))
    have Hl1 : Real.log ((m : ℝ) + 1) ≤ Real.log (T + 1) :=
      ln_le' _ _ (by positivity) (by linarith)
    have Hl2 := ln_shift T ht
    have Hlin : 2 / T * ((m : ℝ) + 1) ≤ 3 := by
      have H1 : 2 / T * ((m : ℝ) + 1) ≤ 2 / T * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have H2 : 2 / T * (T + 1) = 2 + 2 / T := by field_simp
      have H3 : 2 / T ≤ 1 := by rw [div_le_one hT0]; linarith
      linarith
    refine HS.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    linarith
  have Hsmod : ‖s‖ ≤ 2 + T := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]; linarith
  rcases Nat.lt_or_ge M N with hlt | hge
  · have := Hhead M (by exact_mod_cast hlt)
    nlinarith
  · obtain ⟨K, rfl⟩ : ∃ K, M = N + K := ⟨M - N, by omega⟩
    have hsplit : ∑ n ∈ range (N + K + 1), ‖gtermC s n‖
        = ∑ n ∈ range N, ‖gtermC s n‖ + ∑ i ∈ range (K + 1), ‖gtermC s (N + i)‖ := by
      rw [show N + K + 1 = N + (K + 1) by ring, sum_range_add]
    rw [hsplit]
    obtain ⟨Nm1, rfl⟩ : ∃ Nm1, N = Nm1 + 1 := ⟨N - 1, by omega⟩
    have Hh := Hhead Nm1 (by push_cast; linarith)
    have Htail : ∑ i ∈ range (K + 1), ‖gtermC s (Nm1 + 1 + i)‖
        ≤ 2 * ‖s‖ * (2 * ((Nm1 + 1 : ℕ) : ℝ) ^ (-(1 - d))) := by
      refine (sum_le_sum fun i _ => tail_term_ext s d (Nm1 + 1 + i) hd hd2 hs1 hne).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_of_eq_of_le ?_ (RPowerTail.ptail_delta d (Nm1 + 1) K hd hd2 (by omega))
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring_nf
    set x : ℝ := ((Nm1 + 1 : ℕ) : ℝ) with hx
    have hx1 : 1 ≤ x := by rw [hx]; push_cast; linarith [(Nm1.cast_nonneg : (0 : ℝ) ≤ Nm1)]
    have Hrp : x ^ (-(1 - d)) ≤ B * T⁻¹ := by
      rw [show -(1 - d) = -1 + d by ring, rpow_neg_one_add (by linarith)]
      have H1 : x ^ d ≤ B := Hbase x hx1 (by linarith)
      have H2 : x⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 Nlo
      have H4 : 0 < x ^ d := Real.rpow_pos_of_pos (by linarith) _
      rw [mul_comm B]
      exact mul_le_mul H2 H1 H4.le (by positivity)
    have Hnum : 2 * ‖s‖ * (2 * x ^ (-(1 - d))) ≤ 8 * B := by
      have Hr0 : 0 ≤ x ^ (-(1 - d)) := Real.rpow_nonneg (by linarith) _
      have D1 : 2 * ‖s‖ * (2 * x ^ (-(1 - d))) ≤ 2 * (2 + T) * (2 * (B * T⁻¹)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have D2 : 2 * (2 + T) * (2 * (B * T⁻¹)) = (4 + 8 / T) * B := by field_simp; ring
      have D3 : 8 / T ≤ 4 := by rw [div_le_iff₀ hT0]; linarith
      nlinarith
    nlinarith

/-! ## E. The extended bound -/

/-- The regular part: `‖ζ(s) − 1/(s−1)‖ ≤ B (log|Im s| + 13)` on the extended strip. -/
theorem norm_zetaDiffSum_log_bound_ext (s : ℂ) (d B : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ‖TDLean.Zeta.zetaDiffSum s‖ ≤ B * (Real.log |s.im| + 13) := by
  have H0 : 0 < s.re := by linarith
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  set T := |s.im|
  set N : ℕ := ⌈T⌉₊
  have Nlo : T ≤ N := Nat.le_ceil T
  have Nhi : (N : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have HN : 1 ≤ N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hlim := ((gtermC_hasSum s H0 Hne).tendsto_sum_nat).norm
  refine le_of_tendsto' hlim fun M => ?_
  refine (norm_sum_le _ _).trans ?_
  rcases M with _ | M
  · simp only [range_zero, sum_empty]
    have := Real.log_nonneg (show (1 : ℝ) ≤ T by linarith)
    positivity
  · exact psum_bound_ext s d B N M hd hd2 hs1 hs2 ht Hne HN hB1 Nlo Nhi hB

/-- ORACLE: spectral-theory/ZetaLogBoundExt.v : zeta_log_bound_ext.
`|ζ(s)| ≤ B (log|Im s| + 15)` for `0 ≤ d ≤ 1/2`, `1 − d ≤ Re s ≤ 2`, `|Im s| ≥ 2`, `B ≥ 1`,
`(|Im s| + 3)^d ≤ B` (`zF` the total ζ of `ZetaFn`). -/
theorem zeta_log_bound_ext (s : ℂ) (d B : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ‖ZetaFn.zF s‖ ≤ B * (Real.log |s.im| + 15) := by
  have H0 : 0 < s.re := by linarith
  have Hne : 1 - s ≠ 0 := one_sub_ne_zero_of_im s ht
  rw [ZetaFn.zF_eq_zetaCont ⟨H0, Hne⟩, TDLean.Zeta.zetaCont]
  refine (norm_add_le _ _).trans ?_
  have hlow : |s.im| ≤ ‖s - 1‖ := by
    have := Im_le_Cmod (s - 1); simpa using this
  have hpole : ‖1 / (s - 1)‖ ≤ 2⁻¹ := by
    rw [one_div, norm_inv]; exact inv_anti₀ (by norm_num) (by linarith)
  linarith [norm_zetaDiffSum_log_bound_ext s d B hd hd2 hs1 hs2 ht hB1 hB]

/-- `zeta_log_bound_ext` for the repository's ζ, `TDLean.Zeta.zetaCont`. -/
theorem zetaCont_log_bound_ext (s : ℂ) (d B : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2⁻¹)
    (hs1 : 1 - d ≤ s.re) (hs2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) (hB1 : 1 ≤ B)
    (hB : (|s.im| + 3) ^ d ≤ B) :
    ‖TDLean.Zeta.zetaCont s‖ ≤ B * (Real.log |s.im| + 15) := by
  rw [← ZetaFn.zF_eq_zetaCont ⟨by linarith, one_sub_ne_zero_of_im s ht⟩]
  exact zeta_log_bound_ext s d B hd hd2 hs1 hs2 ht hB1 hB

/-! ## F. The intended instantiation: `d = 1/log|t|`, `B = e²` -/

/-- ORACLE: spectral-theory/ZetaLogBoundExt.v : zeta_log_bound_below.
`|ζ(s)| ≤ e² (log|Im s| + 15)` for `|Im s| ≥ 3`, `log|Im s| ≥ 2`,
`1 − 1/log|Im s| ≤ Re s ≤ 2`. -/
theorem zeta_log_bound_below (s : ℂ) (h3 : 3 ≤ |s.im|) (hln : 2 ≤ Real.log |s.im|)
    (hs1 : 1 - (Real.log |s.im|)⁻¹ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖ZetaFn.zF s‖ ≤ Real.exp 2 * (Real.log |s.im| + 15) := by
  set T := |s.im| with hTdef
  have HT0 : 0 < T := by linarith
  have HlnT : 0 < Real.log T := by linarith
  have Hd0 : 0 ≤ (Real.log T)⁻¹ := by positivity
  have Hd2 : (Real.log T)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hln
  have HB1 : 1 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have HB : (T + 3) ^ (Real.log T)⁻¹ ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have Hle : Real.log (T + 3) ≤ 2 * Real.log T := by
      have Hsq : T + 3 ≤ T * T := by nlinarith
      calc Real.log (T + 3) ≤ Real.log (T * T) := Real.log_le_log (by linarith) Hsq
        _ = 2 * Real.log T := by rw [Real.log_mul HT0.ne' HT0.ne']; ring
    rw [← div_eq_mul_inv, div_le_iff₀ HlnT]
    exact Hle
  exact zeta_log_bound_ext s (Real.log T)⁻¹ (Real.exp 2) Hd0 Hd2 hs1 hs2 (by linarith) HB1 HB

/-- `zeta_log_bound_below` for the repository's ζ, `TDLean.Zeta.zetaCont`. -/
theorem zetaCont_log_bound_below (s : ℂ) (h3 : 3 ≤ |s.im|) (hln : 2 ≤ Real.log |s.im|)
    (hs1 : 1 - (Real.log |s.im|)⁻¹ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖TDLean.Zeta.zetaCont s‖ ≤ Real.exp 2 * (Real.log |s.im| + 15) := by
  have hT : 0 < Real.log |s.im| := by linarith
  have hre : 0 < s.re := by
    have : (Real.log |s.im|)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hln
    linarith
  rw [← ZetaFn.zF_eq_zetaCont ⟨hre, one_sub_ne_zero_of_im s (by linarith)⟩]
  exact zeta_log_bound_below s h3 hln hs1 hs2

/-- The hypotheses of `zeta_log_bound_below` are satisfiable: `s = 1 + 10i`
(`log 10 ≥ 2` since `e² < 10`). -/
theorem zeta_log_bound_below_nonvacuous :
    3 ≤ |(1 + 10 * I).im| ∧ 2 ≤ Real.log |(1 + 10 * I).im| ∧
      1 - (Real.log |(1 + 10 * I).im|)⁻¹ ≤ (1 + 10 * I).re ∧ (1 + 10 * I).re ≤ 2 := by
  have him : |(1 + 10 * I).im| = 10 := by simp
  have hre : (1 + 10 * I).re = 1 := by simp
  have hlog : 2 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  rw [him, hre]
  refine ⟨by norm_num, hlog, ?_, by norm_num⟩
  have : 0 ≤ (Real.log 10)⁻¹ := inv_nonneg.2 (by linarith)
  linarith

end TDLean.Spectral.ZetaLogBoundExt
