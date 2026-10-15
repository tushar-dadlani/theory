/-
  TDLean.Spectral.EtaZetaStrip

  ORACLE: spectral-theory/EtaZetaStrip.v

  WHAT THE ROCQ FILE PROVES. For REAL `s > 0`, `s ≠ 1`, the even-cutoff alternating sums
  `eta_partial s M = Σ_{i<2M+2} (−1)^i (i+1)^{−s}` tend to `(1 − 2^{1−s})·zeta_cont s`
  (`eta_zeta_cont_strip`), where `zeta_cont s = 1/(s−1) + Σ' gterm s n` is the
  Euler–Maclaurin continuation (`Ell2ZetaCont.zeta_cont`). The proof: the partial-sum
  identity `EtaZeta.eta_partial_id` and `ZetaContinuation.zeta_EM_identity` give
  `eta_partial_decomp`; the divergent pieces leave `int_diff s (2M+2) =
  (2M+4)^{1−s} − (2M+3)^{1−s}`, which tends to `0` (`int_diff_bound`, `consec_Rpow_diff_cv0`).
  Consequences: `(1 − 2^{1−s}) zeta_cont s = 0 ↔ collapses (eta_partial s)`
  (`eta_zero_iff_collapse_strip`) and, if `1 − 2^{1−s} ≠ 0`,
  `collapses (eta_partial s) ↔ zeta_cont s = 0` (`eta_collapse_iff_zeta_zero_strip`).
  All 8 Rocq results and the definition `int_diff` are ported with their names.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)`; `sum_f_R0 f N` is
  `Σ_{i ∈ range (N+1)} f i`; `Rpower (INR (S n)) y` is `((n : ℝ) + 1) ^ y` (positive bases,
  `CoqReals.Rpower_eq_rpow`); `zeta_cont s Hs0 Hs1` is `Ell2ZetaCont.zeta_cont s`;
  `eta_partial`, `collapses` are `ZeroAsLimit`'s.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `eta_zetaCont_strip`: the limit is `(1 − 2^{1−s})·Re ζ(s)`, `ζ = TDLean.Zeta.zetaCont`.
  * `factor_ne_zero`: `1 − 2^{1−s} ≠ 0` for `s ≠ 1`, so the hypothesis of
    `eta_collapse_iff_zeta_zero_strip` is automatic.

  FINDINGS (misleading framing). `s` is REAL throughout. The header says the result reaches
  "the strip where the nontrivial zeros live"; but on the real segment `0 < s < 1` the
  continuation has no zero: `zeta_cont s < 0` there (`zeta_cont_neg`, from
  `1/(s−1) < −1` and `Σ' gterm ≤ 1`), so `ζ(s) ≠ 0` for real `s ∈ (0,1)`
  (`zetaCont_ofReal_ne_zero`). Hence on the whole domain `0 < s`, `s ≠ 1` both sides of
  `eta_zero_iff_collapse_strip` and `eta_collapse_iff_zeta_zero_strip` are FALSE
  (`not_collapses_strip`): the equivalences are true but say nothing about any zero. Nontrivial
  zeros (non-real `s`) are not reached by this file. Only the even cutoffs are treated.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.EtaZeta
import TDLean.Spectral.ZeroAsLimit
import TDLean.Spectral.HagedornTransition
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.CountTwoCollapse
import TDLean.Spectral.BaselZeta

namespace TDLean.Spectral.EtaZetaStrip

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaCont
  TDLean.Spectral.EtaZeta TDLean.Spectral.ZeroAsLimit TDLean.Spectral.ZetaContinuation
  TDLean.Spectral.HagedornTransition

/-- ORACLE: spectral-theory/EtaZetaStrip.v : zp_eq_zpart.
`Σ_{i ≤ N} z s (i+1) = Zpart s N`. -/
theorem zp_eq_zpart (s : ℝ) (N : ℕ) : ∑ i ∈ range (N + 1), z s (i + 1) = Zpart s N := by
  rw [Zpart]
  refine sum_congr rfl fun i _ => ?_
  rw [z, if_neg (by omega)]

/-- ORACLE (definition): spectral-theory/EtaZetaStrip.v : int_diff.
`(n+2)^{1−s} − (n+1)^{1−s}`. -/
noncomputable def int_diff (s : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) ^ (1 - s) - ((n : ℝ) + 1) ^ (1 - s)

/-- ORACLE: spectral-theory/EtaZetaStrip.v : int_diff_bound.
`|int_diff s n| ≤ |1 − s|·(n+1)^{−s}` for `s > 0`, `s ≠ 1`. -/
theorem int_diff_bound (s : ℝ) (n : ℕ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    |int_diff s n| ≤ |1 - s| * ((n : ℝ) + 1) ^ (-s) := by
  have h1s : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  obtain ⟨hlo, hhi⟩ := g_bound s n hs0 hs1
  set q := int_diff s n / (1 - s) with hq
  have hg : gterm s n = ((n : ℝ) + 1) ^ (-s) - q := by rw [gterm, hq, int_diff]
  have h2 : 0 ≤ ((n : ℝ) + 2) ^ (-s) := Real.rpow_nonneg (by positivity) _
  have hq_hi : q ≤ ((n : ℝ) + 1) ^ (-s) := by linarith
  have hq_lo : 0 ≤ q := by linarith
  have hid : int_diff s n = (1 - s) * q := by rw [hq]; field_simp
  rw [hid, abs_mul, abs_of_nonneg hq_lo]
  exact mul_le_mul_of_nonneg_left hq_hi (abs_nonneg _)

/-- ORACLE: spectral-theory/EtaZetaStrip.v : consec_Rpow_diff_cv0.
`int_diff s n → 0` for `s > 0`, `s ≠ 1`. -/
theorem consec_Rpow_diff_cv0 (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (fun n => int_diff s n) atTop (𝓝 0) := by
  have hb := (Rpower_neg_cv0 (-s) (by linarith)).const_mul |1 - s|
  rw [mul_zero] at hb
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]; exact int_diff_bound s n hs0 hs1) hb

/-- ORACLE: spectral-theory/EtaZetaStrip.v : eta_partial_decomp. For every `s ≠ 1`:
`eta_partial s M = (Σ_{n≤2M+1} gterm − 2·2^{−s} Σ_{n≤M} gterm)
  + (−int_diff s (2M+2) + (2·2^{−s} − 1))/(1 − s)`. -/
theorem eta_partial_decomp (s : ℝ) (hs1 : s ≠ 1) (M : ℕ) :
    eta_partial s M
      = (∑ n ∈ range (2 * M + 2), gterm s n - 2 * z s 2 * ∑ n ∈ range (M + 1), gterm s n)
        + (-int_diff s (2 * M + 2) + (2 * z s 2 - 1)) / (1 - s) := by
  have h1s : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [eta_partial, eta_partial_id, show 2 * M + 2 = 2 * M + 1 + 1 by ring, zp_eq_zpart,
    zp_eq_zpart, zeta_EM_identity s _ hs1, zeta_EM_identity s _ hs1]
  have hb : 2 * z s 2 * ((M : ℝ) + 2) ^ (1 - s) = (((2 * M + 2 : ℕ) : ℝ) + 2) ^ (1 - s) := by
    rw [two_z2, ← Real.mul_rpow (by norm_num) (by positivity)]
    push_cast; ring_nf
  have ha : (((2 * M + 1 : ℕ) : ℝ) + 2) = (((2 * M + 2 : ℕ) : ℝ) + 1) := by push_cast; ring
  rw [int_diff, ← hb, ha]
  field_simp
  ring

/-- ORACLE: spectral-theory/EtaZetaStrip.v : Un_cv_const_loc2. -/
theorem Un_cv_const_loc2 (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/EtaZetaStrip.v : eta_zeta_cont_strip.
For real `s > 0`, `s ≠ 1`: `eta_partial s M → (1 − 2^{1−s})·zeta_cont s`. -/
theorem eta_zeta_cont_strip (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (eta_partial s) atTop (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * zeta_cont s)) := by
  have h1s : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  set G := ∑' n, gterm s n
  have hG : Tendsto (fun N => ∑ n ∈ range (N + 1), gterm s n) atTop (𝓝 G) :=
    ((summable_gterm s hs0 hs1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun M => ∑ n ∈ range (2 * M + 2), gterm s n) atTop (𝓝 G) :=
    (Un_cv_subseq _ _ (fun M => 2 * M + 1) (fun M => by dsimp; omega) hG).congr fun M => by
      simp only [show 2 * M + 1 + 1 = 2 * M + 2 by ring]
  have hid : Tendsto (fun M => int_diff s (2 * M + 2)) atTop (𝓝 0) :=
    (consec_Rpow_diff_cv0 s hs0 hs1).comp
      (tendsto_atTop_mono (fun M => by dsimp; omega) tendsto_id)
  have hlim := (hsub.sub (hG.const_mul (2 * z s 2))).add
    ((hid.neg.add (Un_cv_const_loc2 (2 * z s 2 - 1))).div_const (1 - s))
  have hval : G - 2 * z s 2 * G + (-0 + (2 * z s 2 - 1)) / (1 - s)
      = (1 - (2 : ℝ) ^ (1 - s)) * zeta_cont s := by
    rw [zeta_cont, ← two_z2]
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr fun M => (eta_partial_decomp s hs1 M).symm

/-- ORACLE: spectral-theory/EtaZetaStrip.v : eta_zero_iff_collapse_strip.
`(1 − 2^{1−s})·zeta_cont s = 0 ↔ collapses (eta_partial s)`, real `s > 0`, `s ≠ 1`. Both
sides are false (`not_collapses_strip`). -/
theorem eta_zero_iff_collapse_strip (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    (1 - (2 : ℝ) ^ (1 - s)) * zeta_cont s = 0 ↔ collapses (eta_partial s) := by
  have H := eta_zeta_cont_strip s hs0 hs1
  constructor
  · intro hz; rw [hz] at H; exact H
  · intro hc; exact tendsto_nhds_unique H hc

/-- ORACLE: spectral-theory/EtaZetaStrip.v : eta_collapse_iff_zeta_zero_strip.
If `1 − 2^{1−s} ≠ 0` (automatic, `factor_ne_zero`): `collapses (eta_partial s) ↔
zeta_cont s = 0`. Both sides are false for real `s > 0`, `s ≠ 1` (`zeta_cont_ne_zero'`). -/
theorem eta_collapse_iff_zeta_zero_strip (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1)
    (hfac : 1 - (2 : ℝ) ^ (1 - s) ≠ 0) :
    collapses (eta_partial s) ↔ zeta_cont s = 0 := by
  rw [← eta_zero_iff_collapse_strip s hs0 hs1]
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left hfac
  · intro h; rw [h, mul_zero]

/-! ## Beyond Rocq: identification, and both sides are false -/

/-- The limit is `(1 − 2^{1−s})·Re ζ(s)` with the repository's `TDLean.Zeta.zetaCont`. -/
theorem eta_zetaCont_strip (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (eta_partial s) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * (TDLean.Zeta.zetaCont (s : ℂ)).re)) := by
  rw [zeta_cont_eq_zetaCont s hs1, Complex.ofReal_re]
  exact eta_zeta_cont_strip s hs0 hs1

/-- `1 − 2^{1−s} ≠ 0` for `s ≠ 1`. -/
theorem factor_ne_zero {s : ℝ} (hs1 : s ≠ 1) : 1 - (2 : ℝ) ^ (1 - s) ≠ 0 := by
  rcases lt_or_gt_of_ne hs1 with h | h
  · have := Real.one_lt_rpow (x := 2) (by norm_num) (by linarith : 0 < 1 - s)
    linarith
  · have := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (by linarith : 1 - s < 0)
    linarith

/-- `zeta_cont s < 0` for real `0 < s < 1`: `1/(s−1) < −1` and `Σ' gterm ≤ 1`. -/
theorem zeta_cont_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : zeta_cont s < 0 := by
  have hT : ∑' n, gterm s n ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun n => (g_bound s n hs0 hs1.ne).1)
      (gterm_partial_le_one s hs0 hs1.ne)
  have hI : (s - 1)⁻¹ < -1 := by
    rw [← one_div, div_lt_iff_of_neg (by linarith)]; linarith
  rw [zeta_cont]; linarith

/-- `zeta_cont s ≠ 0` for every real `s > 0`, `s ≠ 1`. -/
theorem zeta_cont_ne_zero' {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) : zeta_cont s ≠ 0 := by
  rcases lt_or_gt_of_ne hs1 with h | h
  · exact (zeta_cont_neg hs0 h).ne
  · exact ZeroAsLimit.zeta_cont_ne_zero h

/-- `ζ(s) ≠ 0` for real `s ∈ (0, 1)` (`ζ = TDLean.Zeta.zetaCont`): no zero of `ζ` lies on
the real segment of the critical strip. -/
theorem zetaCont_ofReal_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    TDLean.Zeta.zetaCont (s : ℂ) ≠ 0 := by
  rw [zeta_cont_eq_zetaCont s hs1.ne, Complex.ofReal_ne_zero]
  exact (zeta_cont_neg hs0 hs1).ne

/-- For every real `s > 0`, `s ≠ 1`, the even-cutoff alternating sums do NOT collapse. -/
theorem not_collapses_strip {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    ¬ collapses (eta_partial s) := by
  rw [← eta_zero_iff_collapse_strip s hs0 hs1]
  exact mul_ne_zero (factor_ne_zero hs1) (zeta_cont_ne_zero' hs0 hs1)

end TDLean.Spectral.EtaZetaStrip
