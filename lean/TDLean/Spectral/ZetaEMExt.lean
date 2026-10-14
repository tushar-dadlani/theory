/-
  TDLean.Spectral.ZetaEMExt

  ORACLE: spectral-theory/ZetaEMExt.v

  WHAT IS PROVED. The second-order (trapezoid) Euler–Maclaurin series `∑ htermC s n` of
  waves 5–6 (`ZetaTrap`, `ZetaEM`) converges on the larger half-plane `Re s > −1`, `s ≠ 1`,
  and gives a function `Bfn1 s = 1 + (s−1)(1/2 + HsumT s)` that equals `(s−1)ζ(s)` on
  `Re s > 0`. In detail:
  * `Cmod_htermC_bound_ext`, `Kh_htermC_bound`: `|htermC s n| ≤ Kh(s)(n+1)^{−Re s−2}` for
    `Re s ≥ −2`, `s ≠ 1`, `Kh(s) = |s||s+1|/6` (wave 5 already has this as
    `ZetaTrap.Cmod_htermC_bound'`);
  * `htermC_cv_ext`: `∑ htermC s n` converges for `Re s > −1`, `s ≠ 1`; `HsumT` is its total
    wrapper (`0` off that set), `HsumT_cv`, and on `Re s > 0` it is `ZetaEM.Hsum`
    (`HsumT_eq_Hsum`);
  * `Bfn1_at_one`, `Bfn1_ne0_at_one`: `Bfn1 1 = 1 ≠ 0`; `sub1_ne0`;
  * `Bfn1_eq`: `Bfn1 s = (s−1)·ζ(s)` on `Re s > 0`, `s ≠ 1`, and `Bfn1_zero_iff`: there,
    `Bfn1 s = 0 ↔ zF s = 0`;
  * `HsumT_bound`: `|HsumT s| ≤ Kh(s)(1 + 1/(Re s + 1))`, and `Bfn1_bound`:
    `|Bfn1 s| ≤ 1 + |s−1|(1/2 + Kh(s)(1 + 1/(Re s + 1)))`, on `Re s > −1`, `s ≠ 1`.
  All 12 Rocq results and the definitions `HsumT`, `Bfn1` are ported.

  TRANSCRIPTION. `C` is `ℂ`; `RtoC (/ 2)` is `((2⁻¹ : ℝ) : ℂ)`; `Rpower (INR (S n)) y` is
  `((n : ℝ) + 1) ^ y` (positive base, `CoqReals.Rpower_eq_rpow`); `proj1_sig` is
  `Classical.choose`; `Cseries_cv` as in `CSeries` (exact bridge to partial sums).

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `HsumT s = ∑' n, htermC s n` on `Re s > −1`, `s ≠ 1` (`HsumT_eq_tsum`, absolutely
    summable: wave 5's `ZetaTrap.summable_htermC`).
  * `Bfn1 s = (s − 1)·TDLean.Zeta.zetaCont s` on `Re s > 0`, `s ≠ 1` (`Bfn1_eq_zetaCont`).

  BEYOND ROCQ. The header calls `Bfn1` "manifestly regular at `s = 1`" and the file's title
  says `(s−1)ζ(s)` is "carried to the half-plane `Re s > −1`"; the Rocq file proves neither
  (it proves no continuity or differentiability of `Bfn1`, and `HsumT 1 = 0` by fiat). Here:
  * `HsumT` is holomorphic on `{Re s > −1} \ {1}` (`HsumT_differentiableOn`, Weierstrass:
    `differentiableOn_tsum_of_summable_norm` with the locally uniform majorant above);
  * `Bfn1` is continuous at `1` with value `1` (`Bfn1_continuousAt_one`, from the bound);
  * hence, by the removable-singularity theorem, `Bfn1` is holomorphic on the whole
    half-plane `{Re s > −1}` (`Bfn1_differentiableOn`): it is a genuine analytic continuation
    of `(s−1)ζ(s)` from `Re s > 0` to `Re s > −1`, with `Bfn1 1 = 1`.
  * Sharp constant: `|HsumT s| ≤ (Kh(s)/2)(1 + 1/(Re s + 1))` (`norm_HsumT_le_sharp`), from
    the sharp trapezoid constant `1/12` (`ZetaTrap.norm_htermC_le`).

  FINDINGS. All 12 Rocq statements are true as stated; nothing vacuous. `Bfn1_zero_iff`
  is the only statement mentioning zeros, and it is exactly what it says (equivalence of
  zero sets of `Bfn1` and `zF` on `Re s > 0`, `s ≠ 1`); nothing is proved about zeros in
  `−1 < Re s ≤ 0`. Rocq: standard-library reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaEM
import TDLean.Spectral.ZetaStripBound
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.ZetaResidue
import Mathlib.Analysis.Complex.RemovableSingularity

namespace TDLean.Spectral.ZetaEMExt

open Complex Finset Filter Topology Set TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.ZetaTrap TDLean.Spectral.CZeta
  TDLean.Spectral.CSeries TDLean.Spectral.ZetaEM

/-! ## 1. The per-term bound on `Re s ≥ −2` -/

/-- ORACLE: spectral-theory/ZetaEMExt.v : Cmod_htermC_bound_ext.
`|htermC s n| ≤ (1/6)|s||s+1|(n+1)^{−Re s−2}` for `Re s ≥ −2`, `s ≠ 1`. -/
theorem Cmod_htermC_bound_ext (s : ℂ) (n : ℕ) (hs : -2 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖htermC s n‖ ≤ 6⁻¹ * (‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2)) :=
  Cmod_htermC_bound' s n hs hs1

/-- ORACLE: spectral-theory/ZetaEMExt.v : Kh_htermC_bound. -/
theorem Kh_htermC_bound (s : ℂ) (n : ℕ) (hs : -2 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖htermC s n‖ ≤ Kh s * ((n : ℝ) + 1) ^ (-(s.re + 2)) := by
  refine (Cmod_htermC_bound_ext s n hs hs1).trans (le_of_eq ?_)
  rw [Kh, show -(s.re + 2) = -s.re - 2 by ring]; ring

/-! ## 2. Convergence on `Re s > −1` -/

/-- ORACLE: spectral-theory/ZetaEMExt.v : htermC_cv_ext. -/
theorem htermC_cv_ext (s : ℂ) (Hs0 : -1 < s.re) (Hs1 : 1 - s ≠ 0) :
    ∃ Z, Cseries_cv (htermC s) Z :=
  ⟨_, Cseries_cv_of_hasSum (summable_htermC s Hs0 Hs1).hasSum⟩

/-- ORACLE: spectral-theory/ZetaEMExt.v : HsumT.
`∑ htermC s n` on `Re s > −1`, `s ≠ 1`; `0` elsewhere. -/
noncomputable def HsumT (s : ℂ) : ℂ :=
  open Classical in
  if h0 : -1 < s.re then (if h1 : 1 - s = 0 then 0 else Classical.choose (htermC_cv_ext s h0 h1))
  else 0

/-- ORACLE: spectral-theory/ZetaEMExt.v : HsumT_cv. -/
theorem HsumT_cv (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) : Cseries_cv (htermC s) (HsumT s) := by
  simp only [HsumT, dif_pos H0, dif_neg H1]
  exact Classical.choose_spec (htermC_cv_ext s H0 H1)

/-- `HsumT s = ∑' n, htermC s n` on `Re s > −1`, `s ≠ 1`. -/
theorem HsumT_eq_tsum (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) :
    HsumT s = ∑' n, htermC s n :=
  tendsto_nhds_unique ((Cseries_cv_iff _ _).1 (HsumT_cv s H0 H1))
    (summable_htermC s H0 H1).hasSum.tendsto_sum_nat

theorem hasSum_HsumT (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) : HasSum (htermC s) (HsumT s) := by
  rw [HsumT_eq_tsum s H0 H1]; exact (summable_htermC s H0 H1).hasSum

/-- ORACLE: spectral-theory/ZetaEMExt.v : HsumT_eq_Hsum. On `Re s > 0` it is `ZetaEM.Hsum`. -/
theorem HsumT_eq_Hsum (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : HsumT s = Hsum s H0 H1 :=
  tendsto_nhds_unique ((Cseries_cv_iff _ _).1 (HsumT_cv s (by linarith) H1))
    ((Cseries_cv_iff _ _).1 (htermC_cv s H0 H1))

/-! ## 3. `Bfn1 = (s−1)ζ(s)` -/

/-- ORACLE: spectral-theory/ZetaEMExt.v : Bfn1. `1 + (s−1)(1/2 + HsumT s)`. -/
noncomputable def Bfn1 (s : ℂ) : ℂ := 1 + (s - 1) * (((2⁻¹ : ℝ) : ℂ) + HsumT s)

/-- ORACLE: spectral-theory/ZetaEMExt.v : Bfn1_at_one. -/
theorem Bfn1_at_one : Bfn1 1 = 1 := by simp [Bfn1]

/-- ORACLE: spectral-theory/ZetaEMExt.v : Bfn1_ne0_at_one. -/
theorem Bfn1_ne0_at_one : Bfn1 1 ≠ 0 := by rw [Bfn1_at_one]; exact one_ne_zero

/-- ORACLE: spectral-theory/ZetaEMExt.v : sub1_ne0. -/
theorem sub1_ne0 (s : ℂ) (H : 1 - s ≠ 0) : s - 1 ≠ 0 := fun h => H (by linear_combination -h)

/-- ORACLE: spectral-theory/ZetaEMExt.v : Bfn1_eq. `Bfn1 s = (s−1)·ζ(s)` on `Re s > 0`. -/
theorem Bfn1_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : Bfn1 s = (s - 1) * zetaC s H0 H1 := by
  have hne := sub1_ne0 s H1
  rw [Bfn1, HsumT_eq_Hsum s H0 H1, zetaC_trapezoid s H0 H1]
  linear_combination -(mul_inv_cancel₀ hne)

/-- `Bfn1 s = (s−1)·TDLean.Zeta.zetaCont s` on `Re s > 0`, `s ≠ 1`. -/
theorem Bfn1_eq_zetaCont (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Bfn1 s = (s - 1) * TDLean.Zeta.zetaCont s := by
  rw [Bfn1_eq s H0 H1, zetaC_eq_zetaCont]

/-- ORACLE: spectral-theory/ZetaEMExt.v : Bfn1_zero_iff. -/
theorem Bfn1_zero_iff (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Bfn1 s = 0 ↔ ZetaFn.zF s = 0 := by
  rw [Bfn1_eq s H0 H1, ← ZetaFn.zF_eq s H0 H1, mul_eq_zero, or_iff_right (sub1_ne0 s H1)]

/-! ## 4. The bound -/

/-- A majorant series bound: `∑' Kh·(n+1)^{−(Re s+2)} ≤ Kh (1 + 1/(Re s+1))`, as a `tsum` bound
on `HsumT` with any constant `c` in front of `|s||s+1|`. -/
theorem norm_HsumT_le_of (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ n, ‖htermC s n‖ ≤ c * ((n : ℝ) + 1) ^ (-(s.re + 2))) :
    ‖HsumT s‖ ≤ c * (1 + (s.re + 1)⁻¹) := by
  rw [HsumT_eq_tsum s H0 H1]
  have hp := (summable_pseries (s.re + 2) (by linarith)).hasSum.mul_left c
  refine (tsum_of_norm_bounded hp hb).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hc
  have := ZetaStripBound.pseries_tsum_le (s.re + 2) (by linarith)
  rwa [show s.re + 2 - 1 = s.re + 1 by ring] at this

/-- ORACLE: spectral-theory/ZetaEMExt.v : HsumT_bound.
`|HsumT s| ≤ Kh(s)(1 + 1/(Re s + 1))` on `Re s > −1`, `s ≠ 1`. -/
theorem HsumT_bound (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) :
    ‖HsumT s‖ ≤ Kh s * (1 + (s.re + 1)⁻¹) :=
  norm_HsumT_le_of s H0 H1 _ (Kh_nonneg s) fun n => Kh_htermC_bound s n (by linarith) H1

/-- Sharp constant (beyond Rocq): `|HsumT s| ≤ (Kh(s)/2)(1 + 1/(Re s + 1))`. -/
theorem norm_HsumT_le_sharp (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) :
    ‖HsumT s‖ ≤ Kh s / 2 * (1 + (s.re + 1)⁻¹) := by
  refine norm_HsumT_le_of s H0 H1 _ (by linarith [Kh_nonneg s]) fun n => ?_
  refine (norm_htermC_le s n (by linarith) H1).trans (le_of_eq ?_)
  rw [Kh, show -(s.re + 2) = -s.re - 2 by ring]; ring

/-- ORACLE: spectral-theory/ZetaEMExt.v : Bfn1_bound. -/
theorem Bfn1_bound (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) :
    ‖Bfn1 s‖ ≤ 1 + ‖s - 1‖ * (2⁻¹ + Kh s * (1 + (s.re + 1)⁻¹)) := by
  have HS := HsumT_bound s H0 H1
  have h2 : ‖((2⁻¹ : ℝ) : ℂ) + HsumT s‖ ≤ 2⁻¹ + Kh s * (1 + (s.re + 1)⁻¹) := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith
  rw [Bfn1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul]
  gcongr

/-! ## 5. Beyond Rocq: `Bfn1` is holomorphic on `Re s > −1` -/

theorem differentiableAt_htermC (n : ℕ) {s : ℂ} (hs : 1 - s ≠ 0) :
    DifferentiableAt ℂ (fun w => htermC w n) s := by
  simp only [htermC, gC, GC, Cpw, Cexpf_eq]
  have h : DifferentiableAt ℂ (fun w : ℂ => (1 - w)⁻¹) s :=
    ((differentiableAt_const _).sub differentiableAt_id).inv hs
  fun_prop

/-- `HsumT` is holomorphic on `{Re s > −1} \ {1}`. -/
theorem HsumT_differentiableOn :
    DifferentiableOn ℂ HsumT ({w : ℂ | -1 < w.re} \ {1}) := by
  intro s0 hs0
  have hre0 : -1 < s0.re := hs0.1
  have hs01 : s0 ≠ 1 := hs0.2
  set δ : ℝ := (s0.re + 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set R : ℝ := ‖s0‖ + 1
  set U : Set ℂ := {w | -1 + δ < w.re} ∩ Metric.ball 0 R ∩ {1}ᶜ
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball).inter
      isOpen_compl_singleton
  have hsU : s0 ∈ U := by
    refine ⟨⟨?_, ?_⟩, hs01⟩
    · change -1 + δ < s0.re
      rw [hδ]; linarith
    · rw [Metric.mem_ball, dist_zero_right]; linarith
  have hsum : Summable fun n : ℕ => 6⁻¹ * (R * (R + 1)) * ((n : ℝ) + 1) ^ (-(1 + δ)) :=
    (summable_pseries (1 + δ) (by linarith)).mul_left _
  have hD : DifferentiableOn ℂ (fun w : ℂ => ∑' n, htermC w n) U := by
    refine differentiableOn_tsum_of_summable_norm hsum
      (fun n w hw => (differentiableAt_htermC n
        (fun h => hw.2 (mem_singleton_iff.2 (by linear_combination -h)))).differentiableWithinAt)
      hU ?_
    intro n w hw
    have hw1 : 1 - w ≠ 0 := fun h => hw.2 (mem_singleton_iff.2 (by linear_combination -h))
    have hwre : -1 + δ < w.re := hw.1.1
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw.1.2
    refine (Cmod_htermC_bound_ext w n (by linarith) hw1).trans ?_
    have hw1R : ‖w + 1‖ ≤ R + 1 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hpow : ((n : ℝ) + 1) ^ (-w.re - 2) ≤ ((n : ℝ) + 1) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        (by linarith)
    have h1 : ‖w‖ * ‖w + 1‖ ≤ R * (R + 1) :=
      mul_le_mul hwR.le hw1R (norm_nonneg _) (by positivity)
    have h2 : 0 ≤ ((n : ℝ) + 1) ^ (-w.re - 2) := by positivity
    have h3 : 0 ≤ ‖w‖ * ‖w + 1‖ := by positivity
    have := mul_le_mul h1 hpow h2 (by positivity)
    nlinarith
  have hev : HsumT =ᶠ[𝓝 s0] fun w => ∑' n, htermC w n := by
    filter_upwards [hU.mem_nhds hsU] with w hw
    have hwre : -1 + δ < w.re := hw.1.1
    exact HsumT_eq_tsum w (by linarith) fun h =>
      hw.2 (mem_singleton_iff.2 (by linear_combination -h))
  exact ((hD.differentiableAt (hU.mem_nhds hsU)).congr_of_eventuallyEq hev).differentiableWithinAt

/-- `HsumT` is bounded by `2` near `s = 1` (the value `HsumT 1 = 0` included). -/
theorem norm_HsumT_le_two_near_one (s : ℂ) (hd : ‖s - 1‖ ≤ 2⁻¹) : ‖HsumT s‖ ≤ 2 := by
  by_cases h1 : 1 - s = 0
  · have : s = 1 := by linear_combination -h1
    subst this; simp [HsumT]
  have hre : 2⁻¹ ≤ s.re := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [sub_re, one_re] at this
    linarith [neg_abs_le (s.re - 1)]
  have hB := HsumT_bound s (by linarith) h1
  have hK := ZetaResidue.Kh_near_one s hd
  have hinv : (s.re + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hK0 := Kh_nonneg s
  nlinarith

/-- `Bfn1` is continuous at `1` (value `1`): the header's "regular at `s = 1`", at the level of
continuity. -/
theorem Bfn1_continuousAt_one : ContinuousAt Bfn1 1 := by
  rw [ContinuousAt, Bfn1_at_one, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℂ => ‖s - 1‖ * (2⁻¹ + 2)) (𝓝 1) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => ‖s - 1‖) (𝓝 1) (𝓝 0) := tendsto_norm_sub_self 1
    simpa using this.mul_const (2⁻¹ + 2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hball : ∀ᶠ s in 𝓝 (1 : ℂ), ‖s - 1‖ ≤ 2⁻¹ := by
    filter_upwards [Metric.closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 2⁻¹)] with s hs
    rwa [Metric.mem_closedBall, dist_eq_norm] at hs
  filter_upwards [hball] with s hs
  rw [Bfn1, add_sub_cancel_left, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  linarith [norm_HsumT_le_two_near_one s hs]

/-- **`Bfn1` is holomorphic on the half-plane `Re s > −1`**: an analytic continuation of
`(s−1)ζ(s)` (`Bfn1_eq_zetaCont`) from `Re s > 0` to `Re s > −1`, regular at `s = 1`. -/
theorem Bfn1_differentiableOn : DifferentiableOn ℂ Bfn1 {w : ℂ | -1 < w.re} := by
  have hopen : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re
  refine (differentiableOn_compl_singleton_and_continuousAt_iff
    (hopen.mem_nhds (by simp : (1 : ℂ) ∈ {w : ℂ | -1 < w.re}))).1 ⟨?_, Bfn1_continuousAt_one⟩
  have hH := HsumT_differentiableOn
  unfold Bfn1
  exact (differentiableOn_const _).add
    (((differentiableOn_id.sub_const _)).mul ((differentiableOn_const _).add hH))

end TDLean.Spectral.ZetaEMExt
