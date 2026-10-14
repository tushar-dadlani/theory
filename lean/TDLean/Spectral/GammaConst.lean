/-
  TDLean.Spectral.GammaConst

  ORACLE: spectral-theory/GammaConst.v

  WHAT IS PROVED. A certified bracket for the Euler–Mascheroni constant `γ` (the file's
  "gamma" is `EulerMascheroni.gamma`, not the Γ function). With the midpoint-shifted sequence
  `cseq N = H_N − log (N + 1/2)`:
  * the step `cseq N − cseq (N+1) = 2 (Lfun h − h)`, `h = 1/(2N+2)` (`cseq_step`), so
    `0 ≤ cseq N − cseq (N+1) ≤ (4/15)/(N+1)³` (`cseq_step_bound`, from
    `LnSeries.Lser_remainder` at `K = 0`), telescoping to
    `cseq N − cseq (N+j) ≤ (2/15)(1/N² − 1/(N+j)²)` (`cseq_drop`);
  * `cseq (n+1) → γ` (`cseq_cv`, via `cseq_gseq` and `EulerMascheroni.gamma_is_limit`), it
    decreases (`cseq_decreasing`), so `cseq N − (2/15)/N² ≤ γ ≤ cseq N` (`cseq_bracket`);
  * at `N = 12`: `H_12 = 86021/27720` (`Harm_12`), `log(25/16)` to 7 digits
    (`ln_2516_bounds`), `log(25/2) = 3 log 2 + log(25/16)` (`ln_25_2`), hence
    `0.5765495 ≤ γ ≤ 0.5774830` (`gamma_bounds`).
  Plumbing: `INR_ge1`, `inv_S_cv`, `CV_cst`, `Un_cv_ext2`, `Un_cv_shiftk`, `cseq_shift_cv`,
  `cv_ge_lb`, `gamma_le_cseq`. All 19 Rocq results are ported (and the definition `cseq`).

  TRANSCRIPTION. `Un_cv` is `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`); `Un_decreasing u`
  is `∀ n, u (n+1) ≤ u n` (= `Antitone u`, `cseq_antitone`); `INR`, `/ x` are the casts and
  `x⁻¹`; `ln` on positive arguments is `Real.log`.

  MATHLIB IDENTIFICATIONS. `gamma = Real.eulerMascheroniConstant`
  (`EulerMascheroni.gamma_eq_eulerMascheroniConstant`), so `gamma_bounds` is a 3-digit
  enclosure of mathlib's constant (`eulerMascheroniConstant_bounds`), sharper than mathlib's
  `1/2 < γ < 2/3`; `Harm N = harmonic N` (`HarmonicSum.Harm_eq_harmonic`); `Lfun = artanh`
  (`LnSeries.Lfun_eq_artanh`).

  FINDINGS. All true as stated. The true value `γ = 0.5772156…` lies inside the bracket,
  which has width `9.3·10⁻⁴` as the header says. Rocq classical Reals; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.HarmonicSum
import TDLean.Spectral.EulerMascheroni
import TDLean.Spectral.LnSeries
import TDLean.Spectral.LnConstants

namespace TDLean.Spectral.GammaConst

open Real Filter Topology TDLean.Spectral.HarmonicSum TDLean.Spectral.EulerMascheroni
  TDLean.Spectral.LnSeries TDLean.Spectral.LnConstants

/-- Rocq `cseq N = H_N − ln (N + 1/2)`. -/
noncomputable def cseq (N : ℕ) : ℝ := Harm N - Real.log ((N : ℝ) + 2⁻¹)

/-- ORACLE: spectral-theory/GammaConst.v : INR_ge1. -/
theorem INR_ge1 (N : ℕ) (hN : 1 ≤ N) : (1 : ℝ) ≤ N := by exact_mod_cast hN

/-- ORACLE: spectral-theory/GammaConst.v : cseq_step. -/
theorem cseq_step (N : ℕ) (hN : 1 ≤ N) :
    cseq N - cseq (N + 1) = 2 * (Lfun (2 * (N : ℝ) + 2)⁻¹ - (2 * (N : ℝ) + 2)⁻¹) := by
  have hN1 := INR_ge1 N hN
  have hd : (0 : ℝ) < 2 * N + 2 := by linarith
  have e1 : 1 + (2 * (N : ℝ) + 2)⁻¹ = (2 * N + 3) / (2 * N + 2) := by field_simp; ring
  have e2 : 1 - (2 * (N : ℝ) + 2)⁻¹ = (2 * N + 1) / (2 * N + 2) := by field_simp; ring
  have e3 : ((N + 1 : ℕ) : ℝ) + 2⁻¹ = (2 * N + 3) / 2 := by push_cast; ring
  have e4 : (N : ℝ) + 2⁻¹ = (2 * N + 1) / 2 := by ring
  have e5 : (((N + 1 : ℕ) : ℝ))⁻¹ = 2 * (2 * (N : ℝ) + 2)⁻¹ := by
    push_cast; field_simp
  unfold cseq Lfun
  have p3 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
  have p1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  rw [Harm_rec, e1, e2, e3, e4, e5, Real.log_div p3 hd.ne', Real.log_div p1 hd.ne',
    Real.log_div p3 (by norm_num), Real.log_div p1 (by norm_num)]
  ring

/-- ORACLE: spectral-theory/GammaConst.v : cseq_step_bound. -/
theorem cseq_step_bound (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ cseq N - cseq (N + 1) ∧ cseq N - cseq (N + 1) ≤ (4 / 15) / ((N + 1 : ℕ) : ℝ) ^ 3 := by
  have hN1 := INR_ge1 N hN
  set h : ℝ := (2 * (N : ℝ) + 2)⁻¹ with hh
  have hd : (0 : ℝ) < 2 * N + 2 := by linarith
  have hh0 : 0 < h := inv_pos.2 hd
  have hh4 : h ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨hlo, hhi⟩ := Lser_remainder 0 h ⟨hh0.le, by linarith⟩
  have hL0 : Lser 0 h = h := by simp [Lser]
  rw [hL0] at hlo hhi
  rw [cseq_step N hN]
  refine ⟨by linarith, ?_⟩
  have hpos : 0 < 1 - h ^ 2 := by nlinarith
  have hh2 : h ^ 2 ≤ 1 / 16 := by nlinarith
  have hstep : h ^ (2 * 0 + 3) / (1 - h ^ 2) ≤ (16 / 15) * h ^ 3 := by
    rw [show 2 * 0 + 3 = 3 by rfl, div_le_iff₀ hpos]
    nlinarith [pow_pos hh0 3, mul_le_mul_of_nonneg_left hh2 (pow_pos hh0 3).le]
  have hcube : (4 / 15) / ((N + 1 : ℕ) : ℝ) ^ 3 = (32 / 15) * h ^ 3 := by
    rw [hh]; push_cast; field_simp; ring
  rw [hcube]; linarith

/-- The telescoping key: `(4/15)/(m+1)³ ≤ (2/15)(1/m² − 1/(m+1)²)` for `m > 0`. -/
theorem key_ineq (m : ℝ) (hm : 0 < m) :
    (4 / 15) / (m + 1) ^ 3 ≤ (2 / 15) * ((m ^ 2)⁻¹ - ((m + 1) ^ 2)⁻¹) := by
  have e : (2 / 15) * ((m ^ 2)⁻¹ - ((m + 1) ^ 2)⁻¹)
      = (2 / 15) * (2 * m + 1) / (m ^ 2 * (m + 1) ^ 2) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ m ^ 2 * (m + 1) ^ 2 * (3 * m + 1) := by positivity
  nlinarith

/-- ORACLE: spectral-theory/GammaConst.v : cseq_drop. -/
theorem cseq_drop (N j : ℕ) (hN : 1 ≤ N) :
    cseq N - cseq (N + j) ≤ (2 / 15) * (((N : ℝ) ^ 2)⁻¹ - (((N + j : ℕ) : ℝ) ^ 2)⁻¹) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hNj : 1 ≤ N + j := by omega
    obtain ⟨_, hb⟩ := cseq_step_bound (N + j) hNj
    have hm0 : (0 : ℝ) < ((N + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + j)
    have hk := key_ineq _ hm0
    have hc : ((N + j + 1 : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [show N + (j + 1) = N + j + 1 by omega]
    rw [hc] at hb ⊢
    linarith

/-- ORACLE: spectral-theory/GammaConst.v : inv_S_cv. -/
theorem inv_S_cv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine this.congr fun n => ?_
  push_cast; rw [one_div]

/-- ORACLE: spectral-theory/GammaConst.v : cseq_gseq. -/
theorem cseq_gseq (N : ℕ) (hN : 1 ≤ N) :
    cseq N = gseq N - Real.log (1 + (2 * (N : ℝ))⁻¹) := by
  have hN1 := INR_ge1 N hN
  have e : (N : ℝ) + 2⁻¹ = N * (1 + (2 * (N : ℝ))⁻¹) := by field_simp
  unfold cseq gseq
  rw [e, Real.log_mul (by linarith) (by positivity)]
  ring

/-- ORACLE: spectral-theory/GammaConst.v : CV_cst. -/
theorem CV_cst (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds

/-- ORACLE: spectral-theory/GammaConst.v : Un_cv_ext2. -/
theorem Un_cv_ext2 (u v : ℕ → ℝ) (l : ℝ) (he : ∀ n, u n = v n)
    (hu : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) :=
  hu.congr he

/-- ORACLE: spectral-theory/GammaConst.v : cseq_cv. `cseq (n+1) → γ`. -/
theorem cseq_cv : Tendsto (fun n => cseq (n + 1)) atTop (𝓝 gamma) := by
  have hu : Tendsto (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    have := inv_S_cv.const_mul 2⁻¹
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [mul_inv]
  have hone : Tendsto (fun n : ℕ => 1 + (2 * ((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using hu.const_add 1
  have hln : Tendsto (fun n : ℕ => Real.log (1 + (2 * ((n + 1 : ℕ) : ℝ))⁻¹)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hone
    rwa [Real.log_one] at this
  have h := gamma_is_limit.sub hln
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [cseq_gseq (n + 1) (by omega)]

/-- ORACLE: spectral-theory/GammaConst.v : cseq_decreasing.
(Rocq `Un_decreasing`: `∀ n, u (n+1) ≤ u n`.) -/
theorem cseq_decreasing (n : ℕ) : cseq (n + 1 + 1) ≤ cseq (n + 1) := by
  obtain ⟨hb, _⟩ := cseq_step_bound (n + 1) (by omega); linarith

theorem cseq_antitone : Antitone fun n => cseq (n + 1) :=
  antitone_nat_of_succ_le cseq_decreasing

/-- ORACLE: spectral-theory/GammaConst.v : gamma_le_cseq. -/
theorem gamma_le_cseq (N : ℕ) (hN : 1 ≤ N) : gamma ≤ cseq N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact cseq_antitone.le_of_tendsto cseq_cv M

/-- ORACLE: spectral-theory/GammaConst.v : Un_cv_shiftk. -/
theorem Un_cv_shiftk (u : ℕ → ℝ) (l : ℝ) (k : ℕ) (H : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => u (k + n)) atTop (𝓝 l) :=
  ((tendsto_add_atTop_iff_nat k).2 H).congr fun n => by rw [add_comm]

/-- ORACLE: spectral-theory/GammaConst.v : cseq_shift_cv. -/
theorem cseq_shift_cv (N : ℕ) (hN : 1 ≤ N) : Tendsto (fun j => cseq (N + j)) atTop (𝓝 gamma) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine (Un_cv_shiftk _ _ M cseq_cv).congr fun n => ?_
  show cseq (M + n + 1) = cseq (M + 1 + n); congr 1; omega

/-- ORACLE: spectral-theory/GammaConst.v : cv_ge_lb. -/
theorem cv_ge_lb (u : ℕ → ℝ) (l m : ℝ) (H : Tendsto u atTop (𝓝 l)) (hb : ∀ n, m ≤ u n) :
    m ≤ l :=
  ge_of_tendsto' H hb

/-- ORACLE: spectral-theory/GammaConst.v : cseq_bracket.
`cseq N − (2/15)/N² ≤ γ ≤ cseq N` for `N ≥ 1`. -/
theorem cseq_bracket (N : ℕ) (hN : 1 ≤ N) :
    cseq N - (2 / 15) / (N : ℝ) ^ 2 ≤ gamma ∧ gamma ≤ cseq N := by
  refine ⟨cv_ge_lb _ _ _ (cseq_shift_cv N hN) fun j => ?_, gamma_le_cseq N hN⟩
  have hd := cseq_drop N j hN
  have hp : 0 ≤ (((N + j : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  nlinarith

/-- ORACLE: spectral-theory/GammaConst.v : Harm_12. -/
theorem Harm_12 : Harm 12 = 86021 / 27720 := by
  rw [Harm_eq_harmonic]
  norm_num [harmonic, Finset.sum_range_succ]

/-- ORACLE: spectral-theory/GammaConst.v : ln_2516_bounds. -/
theorem ln_2516_bounds :
    4462868 / 10000000 ≤ Real.log (25 / 16) ∧ Real.log (25 / 16) ≤ 4462894 / 10000000 := by
  obtain ⟨hlo, hhi⟩ := ln_enclosure (25 / 16) 3 (by norm_num)
  have hh : ((25 : ℝ) / 16 - 1) / (25 / 16 + 1) = 9 / 41 := by norm_num
  rw [hh, Lser_3] at hlo hhi
  constructor
  · norm_num at hlo ⊢; linarith
  · norm_num at hhi ⊢; linarith

/-- ORACLE: spectral-theory/GammaConst.v : ln_25_2. -/
theorem ln_25_2 : Real.log (25 / 2) = 3 * Real.log 2 + Real.log (25 / 16) := by
  rw [show (25 / 2 : ℝ) = 2 ^ 3 * (25 / 16) by norm_num, Real.log_mul (by norm_num)
    (by norm_num), Real.log_pow]
  push_cast; ring

/-- ORACLE: spectral-theory/GammaConst.v : gamma_bounds. `0.5765495 ≤ γ ≤ 0.5774830`. -/
theorem gamma_bounds : 5765495 / 10000000 ≤ gamma ∧ gamma ≤ 5774830 / 10000000 := by
  obtain ⟨hlo, hhi⟩ := cseq_bracket 12 (by norm_num)
  unfold cseq at hlo hhi
  rw [Harm_12] at hlo hhi
  have e : ((12 : ℕ) : ℝ) + 2⁻¹ = 25 / 2 := by norm_num
  rw [e, ln_25_2] at hlo hhi
  obtain ⟨a1, a2⟩ := ln2_bounds
  obtain ⟨b1, b2⟩ := ln_2516_bounds
  norm_num at hlo hhi
  constructor <;> linarith

/-- `gamma_bounds` for mathlib's `Real.eulerMascheroniConstant`. -/
theorem eulerMascheroniConstant_bounds :
    5765495 / 10000000 ≤ eulerMascheroniConstant ∧
      eulerMascheroniConstant ≤ 5774830 / 10000000 := by
  rw [← gamma_eq_eulerMascheroniConstant]; exact gamma_bounds

end TDLean.Spectral.GammaConst
