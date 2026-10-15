/-
  TDLean.Spectral.EtaZetaStripC

  ORACLE: spectral-theory/EtaZetaStripC.v

  WHAT IS PROVED. The complex identity `η(s) = (1 − 2^{1−s}) ζ(s)` on the whole half-plane
  `Re s > 0`, `s ≠ 1`, as a limit of alternating partial sums, and its consequence for zeros:
  * `ceta_partial_id`: `Σ_{i<2M+2} (−1)^i (i+1)^{−s} = Σ_{i<2M+2} (i+1)^{−s}
    − 2·2^{−s} Σ_{i<M+1} (i+1)^{−s}` (every `s`);
  * `cint_diff_cv0`: `(n+2)^{1−s} − (n+1)^{1−s} → 0` for `Re s > 0`, `s ≠ 1`;
  * `ceta_partial_decomp`, `ceta_zeta_cont_strip`: the even-cutoff alternating partial sums tend
    to `(1 − 2^{1−s}) · zetaC s` (Euler–Maclaurin telescoping, `CDirichlet.czeta_EM_identity`);
  * `ceta_zero_iff_collapse`, `ceta_collapse_iff_zeta_zero`: `(1 − 2^{1−s}) ζ(s) = 0` iff those
    partial sums tend to `0`; if `1 − 2^{1−s} ≠ 0`, that is iff `ζ(s) = 0`;
  * `crit_factor_ne0`, `crit_line_zero_iff_collapse`: on `s = 1/2 + it`, `‖2^{1−s}‖ = √2 ≠ 1`, so
    `ζ(1/2 + it) = 0` iff the alternating sums collapse to `0`, for every real `t`.
  Plus the limit combinators, `cterm`/sign helpers. All 35 Rocq results (incl. the 4
  definitions `cint_diff`, `ceta_partial`, `ccollapses`, `crit_s`) are ported.

  TRANSCRIPTION. `CUn_cv u l` is `Tendsto u atTop (𝓝 l)`, `Cpsum a N` is `Σ_{range (N+1)}`
  (`DICTIONARY.md`), so Rocq's `Cpsum … (2M+1)` is `Σ_{i<2M+2}`; `RtoC ((−1)^i)` is
  `(−1 : ℂ)^i` (`csign_even/odd` give the cast form); `Cpw 2 w` and `Cpw (INR n) w` are
  `(2 : ℂ)^w`, `(n : ℂ)^w` (`CexpFull.Cpw_eq_cpow`, base `> 0`); `Cminus C1 s ≠ C0` is
  `1 − s ≠ 0`; `zetaC` is `CZeta.zetaC`. `cint_diff` keeps Rocq's `Cpw` (`cint_diff_eq_cpow`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `ceta_zeta_strip_zetaCont`: the limit is `(1 − 2^{1−s}) · TDLean.Zeta.zetaCont s`, the
    repository's holomorphic ζ (`CZeta.zetaC_eq_zetaCont`).
  * `eta_tendsto_all`: ALL partial sums `Σ_{i<N} (−1)^i (i+1)^{−s}` converge to
    `(1 − 2^{1−s}) ζ(s)` on `Re s > 0`, `s ≠ 1` (Rocq: the even cutoffs only), since the terms
    tend to `0` (`cterm_tendsto_zero`).
  * `factor_ne_zero`: `1 − 2^{1−s} ≠ 0` whenever `Re s ≠ 1`, hence `strip_zero_iff_eta_zero`:
    on the open strip `0 < Re s < 1`, `ζ(s) = 0` iff the alternating series tends to `0`.
  * `crit_s_mem_criticalLine`: `crit_s t ∈ TDLean.Zeta.criticalLine`; and
    `crit_line_zero_iff_eta`: on that line, `ζ(s) = 0` iff all alternating partial sums → `0`.

  FINDINGS. All true as stated, none vacuous (`zetaC` is the genuine ζ). The header's "NO
  analytic continuation is invoked" means no identity theorem: `zetaC` IS the Euler–Maclaurin
  continuation. Nothing about the existence of zeros or RH is asserted. Unnecessary hypotheses
  in Lean: `czmult2`'s `1 ≤ n` (needed in Rocq only because `Cpw 0 w = 1`); `cint_diff_eq`'s
  `1 − s ≠ 0` (at `s = 1` both sides are `0`: `cint_diff_eq'`). The factor condition of
  `ceta_collapse_iff_zeta_zero` holds off the line `Re s = 1` (`factor_ne_zero`), so it is
  automatic in the strip.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.CountTwoCollapse
import TDLean.Zeta.CriticalLine

namespace TDLean.Spectral.EtaZetaStripC

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZeta TDLean.Spectral.CDirichlet

/-! ## Complex limit algebra (local mirrors) -/

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_plus. -/
theorem CUn_cv_plus (u v : ℕ → ℂ) (a b : ℂ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) : Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) :=
  hu.add hv

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_minus. -/
theorem CUn_cv_minus (u v : ℕ → ℂ) (a b : ℂ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) : Tendsto (fun n => u n - v n) atTop (𝓝 (a - b)) :=
  hu.sub hv

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_const. -/
theorem CUn_cv_const (c : ℂ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_scal. -/
theorem CUn_cv_scal (c : ℂ) (u : ℕ → ℂ) (l : ℂ) (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => c * u n) atTop (𝓝 (c * l)) :=
  hu.const_mul c

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_subseq. -/
theorem CUn_cv_subseq (u : ℕ → ℂ) (l : ℂ) (phi : ℕ → ℕ) (hphi : ∀ M, M ≤ phi M)
    (hu : Tendsto u atTop (𝓝 l)) : Tendsto (fun M => u (phi M)) atTop (𝓝 l) :=
  hu.comp (tendsto_atTop_mono hphi tendsto_id)

/-- ORACLE: spectral-theory/EtaZetaStripC.v : Cmod_cv0. -/
theorem Cmod_cv0 (u : ℕ → ℂ) (h : Tendsto (fun n => ‖u n‖) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 h

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_scal_r. -/
theorem CUn_cv_scal_r (a : ℂ) (u : ℕ → ℂ) (l : ℂ) (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => u n * a) atTop (𝓝 (l * a)) :=
  hu.mul_const a

/-- ORACLE: spectral-theory/EtaZetaStripC.v : CUn_cv_opp. -/
theorem CUn_cv_opp (u : ℕ → ℂ) (l : ℂ) (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => -u n) atTop (𝓝 (-l)) :=
  hu.neg

/-- ORACLE: spectral-theory/EtaZetaStripC.v : Un_cv_plus0. -/
theorem Un_cv_plus0 (a b : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => a n + b n) atTop (𝓝 0) := by
  simpa using ha.add hb

/-! ## The term `(n+1)^{−s}` -/

/-- ORACLE: spectral-theory/EtaZetaStripC.v : Cpsum_S. -/
theorem Cpsum_S (a : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range (N + 2), a i = ∑ i ∈ range (N + 1), a i + a (N + 1) :=
  sum_range_succ a (N + 1)

/-- `Cpw 2 w = 2^w`. -/
theorem Cpw_two (w : ℂ) : Cpw 2 w = (2 : ℂ) ^ w := by
  rw [Cpw_eq_cpow (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- `cterm s n = (n+1)^{−s}` (mathlib's `cpow`). -/
theorem cterm_cpow (s : ℂ) (n : ℕ) : cterm s n = ((n : ℂ) + 1) ^ (-s) := by
  rw [cterm, gC, Cpw_eq_cpow (by positivity)]; push_cast; rfl

/-- ORACLE: spectral-theory/EtaZetaStripC.v : cterm_0. -/
theorem cterm_0 (s : ℂ) : cterm s 0 = 1 := by rw [cterm_cpow]; simp

/-- ORACLE: spectral-theory/EtaZetaStripC.v : cterm_1. -/
theorem cterm_1 (s : ℂ) : cterm s 1 = (2 : ℂ) ^ (-s) := by rw [cterm_cpow]; norm_num

/-- ORACLE: spectral-theory/EtaZetaStripC.v : czmult2. `(2n)^{−s} = 2^{−s} n^{−s}`
(the hypothesis `1 ≤ n` is not needed for mathlib's `cpow`). -/
theorem czmult2 (s : ℂ) (n : ℕ) (_hn : 1 ≤ n) :
    (((2 * n : ℕ) : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
  have := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n) (-s)
  push_cast at this ⊢
  exact this

/-- `(2m+2)^{−s} = 2^{−s} (m+1)^{−s}`: `cterm s (2m+1) = 2^{−s} cterm s m`. -/
theorem cterm_double (s : ℂ) (m : ℕ) : cterm s (2 * m + 1) = (2 : ℂ) ^ (-s) * cterm s m := by
  rw [cterm_cpow, cterm_cpow]
  have := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (-s)
  push_cast at this ⊢
  rw [← this]; ring_nf

/-- ORACLE: spectral-theory/EtaZetaStripC.v : csign_even. -/
theorem csign_even (k : ℕ) : (((-1 : ℝ) ^ (2 * k) : ℝ) : ℂ) = 1 := by
  rw [CountTwoCollapse.m1_pow_even]; simp

/-- ORACLE: spectral-theory/EtaZetaStripC.v : csign_odd. -/
theorem csign_odd (k : ℕ) : (((-1 : ℝ) ^ (2 * k + 1) : ℝ) : ℂ) = -1 := by
  rw [CountTwoCollapse.m1_pow_odd]; simp

/-- ORACLE: spectral-theory/EtaZetaStripC.v : ceta_partial_id.
`Σ_{i<2M+2} (−1)^i (i+1)^{−s} = Σ_{i<2M+2} (i+1)^{−s} − 2·2^{−s} Σ_{i<M+1} (i+1)^{−s}`. -/
theorem ceta_partial_id (s : ℂ) (M : ℕ) :
    ∑ i ∈ range (2 * M + 2), (-1 : ℂ) ^ i * cterm s i
      = ∑ i ∈ range (2 * M + 2), cterm s i
        - 2 * (2 : ℂ) ^ (-s) * ∑ i ∈ range (M + 1), cterm s i := by
  induction M with
  | zero => simp [sum_range_succ, cterm_0, cterm_1]; ring
  | succ M ih =>
    rw [show 2 * (M + 1) + 2 = 2 * M + 2 + 1 + 1 by ring,
      sum_range_succ _ (2 * M + 2 + 1), sum_range_succ _ (2 * M + 2),
      sum_range_succ (cterm s) (2 * M + 2 + 1), sum_range_succ (cterm s) (2 * M + 2),
      sum_range_succ (cterm s) (M + 1), ih]
    have h1 : (-1 : ℂ) ^ (2 * M + 2) = 1 := by
      rw [show 2 * M + 2 = 2 * (M + 1) by ring, pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (2 * M + 2 + 1) = -1 := by rw [pow_succ, h1]; ring
    have h3 : cterm s (2 * M + 2 + 1) = (2 : ℂ) ^ (-s) * cterm s (M + 1) := by
      rw [show 2 * M + 2 + 1 = 2 * (M + 1) + 1 by ring]; exact cterm_double s _
    rw [h1, h2, h3]; ring

/-! ## The consecutive difference `(n+2)^{1−s} − (n+1)^{1−s} → 0` -/

/-- ORACLE (definition): spectral-theory/EtaZetaStripC.v : cint_diff.
`(n+2)^{1−s} − (n+1)^{1−s}` (Rocq's `Cpw`). -/
noncomputable def cint_diff (s : ℂ) (n : ℕ) : ℂ :=
  Cpw ((n : ℝ) + 2) (1 - s) - Cpw ((n : ℝ) + 1) (1 - s)

/-- `cint_diff` with mathlib's `cpow`. -/
theorem cint_diff_eq_cpow (s : ℂ) (n : ℕ) :
    cint_diff s n = ((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s) := by
  rw [cint_diff, Cpw_eq_cpow (by positivity), Cpw_eq_cpow (by positivity)]; push_cast; rfl

/-- ORACLE: spectral-theory/EtaZetaStripC.v : cint_diff_eq. -/
theorem cint_diff_eq (s : ℂ) (n : ℕ) (Hs : 1 - s ≠ 0) :
    cint_diff s n = (cterm s n - gtermC s n) * (1 - s) := by
  rw [cint_diff, cterm, gtermC, GC, GC]
  field_simp
  ring

/-- `cint_diff_eq` without the hypothesis `1 − s ≠ 0` (at `s = 1` both sides vanish). -/
theorem cint_diff_eq' (s : ℂ) (n : ℕ) :
    cint_diff s n = (cterm s n - gtermC s n) * (1 - s) := by
  by_cases Hs : 1 - s = 0
  · rw [Hs, mul_zero, cint_diff, Hs]; simp [Cpw, Cexpf_eq]
  · exact cint_diff_eq s n Hs

/-- ORACLE: spectral-theory/EtaZetaStripC.v : Cmod_cterm. `‖(n+1)^{−s}‖ = (n+1)^{−Re s}`. -/
theorem Cmod_cterm (s : ℂ) (n : ℕ) : ‖cterm s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [CDirichlet.Cmod_cterm, Rpower_eq_rpow (by positivity)]

/-- For `Re s > 0`, `(n+1)^{−s} → 0`. -/
theorem cterm_tendsto_zero (s : ℂ) (Hs0 : 0 < s.re) : Tendsto (cterm s) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp_rw [Cmod_cterm]
  exact (tendsto_rpow_neg_atTop Hs0).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- ORACLE: spectral-theory/EtaZetaStripC.v : cint_diff_cv0.
`(n+2)^{1−s} − (n+1)^{1−s} → 0` for `Re s > 0`, `s ≠ 1`. -/
theorem cint_diff_cv0 (s : ℂ) (Hs0 : 0 < s.re) (Hs1 : 1 - s ≠ 0) :
    Tendsto (cint_diff s) atTop (𝓝 0) := by
  have hg : Tendsto (gtermC s) atTop (𝓝 0) :=
    (gtermC_hasSum s Hs0 Hs1).summable.tendsto_atTop_zero
  have := ((cterm_tendsto_zero s Hs0).sub hg).mul_const (1 - s)
  rw [sub_zero, zero_mul] at this
  exact this.congr fun n => (cint_diff_eq s n Hs1).symm

/-- ORACLE: spectral-theory/EtaZetaStripC.v : ctwo_z2. `2·2^{−s} = 2^{1−s}`. -/
theorem ctwo_z2 (s : ℂ) : 2 * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
  rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]

/-- ORACLE: spectral-theory/EtaZetaStripC.v : cGC_one. -/
theorem cGC_one (s : ℂ) (_H1 : 1 - s ≠ 0) : GC s ((1 : ℕ) : ℝ) = (1 - s)⁻¹ := by
  rw [Nat.cast_one]; exact GC_one s

/-- ORACLE: spectral-theory/EtaZetaStripC.v : two_INR_mul. -/
theorem two_INR_mul (k : ℕ) : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring

/-- ORACLE: spectral-theory/EtaZetaStripC.v : ceta_partial_decomp. -/
theorem ceta_partial_decomp (s : ℂ) (_H1 : 1 - s ≠ 0) (M : ℕ) :
    ∑ i ∈ range (2 * M + 2), (-1 : ℂ) ^ i * cterm s i
      = (∑ i ∈ range (2 * M + 2), gtermC s i
          - 2 * (2 : ℂ) ^ (-s) * ∑ i ∈ range (M + 1), gtermC s i)
        + (-cint_diff s (2 * M + 2) + (2 * (2 : ℂ) ^ (-s) - 1)) * (1 - s)⁻¹ := by
  rw [ceta_partial_id, show 2 * M + 2 = 2 * M + 1 + 1 by ring, czeta_EM_identity,
    czeta_EM_identity, GC_one, GC, GC, cint_diff]
  have hb : 2 * (2 : ℂ) ^ (-s) * Cpw ((M : ℝ) + 2) (1 - s)
      = Cpw (((2 * M + 1 + 1 : ℕ) : ℝ) + 2) (1 - s) := by
    rw [ctwo_z2, ← Cpw_two, ← CPowMul.Cpw_base_mul _ _ _ (by norm_num) (by positivity)]
    congr 1; push_cast; ring
  have ha : (((2 * M + 1 : ℕ) : ℝ) + 2) = (((2 * M + 1 + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [ha, ← hb]
  ring

/-- ORACLE: spectral-theory/EtaZetaStripC.v : ceta_zeta_cont_strip.
**`η(s) = (1 − 2^{1−s}) ζ(s)` on `Re s > 0`, `s ≠ 1`**: the even-cutoff alternating partial
sums `Σ_{i<2M+2} (−1)^i (i+1)^{−s}` tend to `(1 − 2^{1−s}) · zetaC s`. -/
theorem ceta_zeta_cont_strip (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (fun M => ∑ i ∈ range (2 * M + 2), (-1 : ℂ) ^ i * cterm s i) atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * zetaC s H0 H1)) := by
  set D := TDLean.Zeta.zetaDiffSum s
  have hS : Tendsto (fun N => ∑ i ∈ range N, gtermC s i) atTop (𝓝 D) :=
    (gtermC_hasSum s H0 H1).tendsto_sum_nat
  have h2 : Tendsto (fun M : ℕ => ∑ i ∈ range (2 * M + 2), gtermC s i) atTop (𝓝 D) :=
    hS.comp (tendsto_atTop_mono (fun M => show M ≤ 2 * M + 2 by omega) tendsto_id)
  have h1 : Tendsto (fun M : ℕ => ∑ i ∈ range (M + 1), gtermC s i) atTop (𝓝 D) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun M : ℕ => cint_diff s (2 * M + 2)) atTop (𝓝 0) :=
    (cint_diff_cv0 s H0 H1).comp
      (tendsto_atTop_mono (fun M => show M ≤ 2 * M + 2 by omega) tendsto_id)
  have hlim := (h2.sub (h1.const_mul (2 * (2 : ℂ) ^ (-s)))).add
    ((hc.neg.add_const (2 * (2 : ℂ) ^ (-s) - 1)).mul_const (1 - s)⁻¹)
  have hsm1 : s - 1 ≠ 0 := fun h => H1 (by linear_combination -h)
  have hval : (D - 2 * (2 : ℂ) ^ (-s) * D) + (-0 + (2 * (2 : ℂ) ^ (-s) - 1)) * (1 - s)⁻¹
      = (1 - (2 : ℂ) ^ (1 - s)) * zetaC s H0 H1 := by
    rw [zetaC_eq_zetaCont, TDLean.Zeta.zetaCont, ← ctwo_z2]
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr fun M => (ceta_partial_decomp s H1 M).symm

/-- The same with the repository's holomorphic ζ, `TDLean.Zeta.zetaCont`. -/
theorem ceta_zeta_strip_zetaCont (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (fun M => ∑ i ∈ range (2 * M + 2), (-1 : ℂ) ^ i * cterm s i) atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * TDLean.Zeta.zetaCont s)) := by
  rw [← zetaC_eq_zetaCont s H0 H1]; exact ceta_zeta_cont_strip s H0 H1

/-- Even cutoffs plus terms tending to `0` give the whole sequence of partial sums. -/
theorem tendsto_sum_of_even {a : ℕ → ℂ} {L : ℂ}
    (hE : Tendsto (fun M => ∑ i ∈ range (2 * M + 2), a i) atTop (𝓝 L))
    (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hE ha ⊢
  intro ε hε
  obtain ⟨M0, hM0⟩ := hE (ε / 2) (by linarith)
  obtain ⟨n0, hn0⟩ := ha (ε / 2) (by linarith)
  refine ⟨2 * M0 + 2 + n0, fun N hN => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · obtain ⟨M, rfl⟩ : ∃ M, k = M + 1 := ⟨k - 1, by omega⟩
    have h := hM0 M (by omega)
    rw [show 2 * (M + 1) = 2 * M + 2 by ring]; linarith
  · obtain ⟨M, rfl⟩ : ∃ M, k = M + 1 := ⟨k - 1, by omega⟩
    have h1 := hM0 M (by omega)
    have h2 := hn0 (2 * M + 2) (by omega)
    rw [dist_zero_right] at h2
    rw [dist_eq_norm] at h1
    rw [show 2 * (M + 1) + 1 = 2 * M + 2 + 1 by ring, sum_range_succ, dist_eq_norm]
    calc ‖∑ i ∈ range (2 * M + 2), a i + a (2 * M + 2) - L‖
        ≤ ‖∑ i ∈ range (2 * M + 2), a i - L‖ + ‖a (2 * M + 2)‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ < ε := by linarith

/-- **All partial sums converge** (beyond Rocq's even cutoffs): for `Re s > 0`, `s ≠ 1`,
`Σ_{i<N} (−1)^i (i+1)^{−s} → (1 − 2^{1−s}) ζ(s)`. -/
theorem eta_tendsto_all (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (fun N => ∑ i ∈ range N, (-1 : ℂ) ^ i * cterm s i) atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * TDLean.Zeta.zetaCont s)) := by
  refine tendsto_sum_of_even (ceta_zeta_strip_zetaCont s H0 H1) ?_
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp_rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact tendsto_zero_iff_norm_tendsto_zero.1 (cterm_tendsto_zero s H0)

/-! ## Zeros as collapse -/

/-- ORACLE (definition): spectral-theory/EtaZetaStripC.v : ceta_partial.
`Σ_{i<2M+2} (−1)^i (i+1)^{−s}`. -/
noncomputable def ceta_partial (s : ℂ) (M : ℕ) : ℂ :=
  ∑ i ∈ range (2 * M + 2), (-1 : ℂ) ^ i * cterm s i

/-- ORACLE (definition): spectral-theory/EtaZetaStripC.v : ccollapses. `u → 0`. -/
def ccollapses (u : ℕ → ℂ) : Prop := Tendsto u atTop (𝓝 0)

/-- ORACLE: spectral-theory/EtaZetaStripC.v : ceta_zero_iff_collapse. -/
theorem ceta_zero_iff_collapse (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    (1 - (2 : ℂ) ^ (1 - s)) * zetaC s H0 H1 = 0 ↔ ccollapses (ceta_partial s) := by
  have h := ceta_zeta_cont_strip s H0 H1
  constructor
  · intro hz; rw [hz] at h; exact h
  · intro hc; exact tendsto_nhds_unique h hc

/-- ORACLE: spectral-theory/EtaZetaStripC.v : ceta_collapse_iff_zeta_zero. -/
theorem ceta_collapse_iff_zeta_zero (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0)
    (Hfac : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    ccollapses (ceta_partial s) ↔ zetaC s H0 H1 = 0 := by
  rw [← ceta_zero_iff_collapse s H0 H1, mul_eq_zero, or_iff_right Hfac]

/-- `1 − 2^{1−s} ≠ 0` whenever `Re s ≠ 1` (`‖2^{1−s}‖ = 2^{1−Re s} ≠ 1`). -/
theorem factor_ne_zero (s : ℂ) (hs : s.re ≠ 1) : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
  intro h
  have h1 : ‖(2 : ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  have h2 := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - s)
  push_cast at h2
  rw [h2, sub_re, one_re] at h1
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · exact absurd h1 (Real.one_lt_rpow (by norm_num) (by linarith)).ne'
  · exact absurd h1 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).ne

/-- On the open strip `0 < Re s < 1`: `ζ(s) = 0` iff the alternating series
`Σ (−1)^i (i+1)^{−s}` (all partial sums) tends to `0`. -/
theorem strip_zero_iff_eta_zero (s : ℂ) (H0 : 0 < s.re) (Hlt : s.re < 1) :
    TDLean.Zeta.zetaCont s = 0
      ↔ Tendsto (fun N => ∑ i ∈ range N, (-1 : ℂ) ^ i * cterm s i) atTop (𝓝 0) := by
  have H1 : 1 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hf := factor_ne_zero s Hlt.ne
  have h := eta_tendsto_all s H0 H1
  constructor
  · intro hz; rw [hz, mul_zero] at h; exact h
  · intro hc
    exact (mul_eq_zero.1 (tendsto_nhds_unique h hc)).resolve_left hf

/-! ## The critical line `s = 1/2 + it` -/

/-- ORACLE (definition): spectral-theory/EtaZetaStripC.v : crit_s. `1/2 + it`. -/
noncomputable def crit_s (t : ℝ) : ℂ := ⟨2⁻¹, t⟩

/-- ORACLE: spectral-theory/EtaZetaStripC.v : crit_Re. -/
theorem crit_Re (t : ℝ) : (crit_s t).re = 2⁻¹ := rfl

/-- ORACLE: spectral-theory/EtaZetaStripC.v : crit_pos. -/
theorem crit_pos (t : ℝ) : 0 < (crit_s t).re := by rw [crit_Re]; norm_num

/-- ORACLE: spectral-theory/EtaZetaStripC.v : crit_H1. -/
theorem crit_H1 (t : ℝ) : 1 - crit_s t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [sub_re, one_re, crit_Re, zero_re] at this
  norm_num at this

/-- `crit_s t` lies on the repository's `TDLean.Zeta.criticalLine`. -/
theorem crit_s_mem_criticalLine (t : ℝ) : crit_s t ∈ TDLean.Zeta.criticalLine := by
  rw [TDLean.Zeta.criticalLine, Set.mem_setOf_eq, crit_Re]; norm_num

/-- ORACLE: spectral-theory/EtaZetaStripC.v : crit_factor_ne0.
`1 − 2^{1−s} ≠ 0` on the critical line (`‖2^{1−s}‖ = √2`). -/
theorem crit_factor_ne0 (t : ℝ) : 1 - (2 : ℂ) ^ (1 - crit_s t) ≠ 0 :=
  factor_ne_zero _ (by rw [crit_Re]; norm_num)

/-- `‖2^{1−s}‖ = √2` on the critical line. -/
theorem crit_factor_norm (t : ℝ) : ‖(2 : ℂ) ^ (1 - crit_s t)‖ = Real.sqrt 2 := by
  have h2 := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (1 - crit_s t)
  push_cast at h2
  rw [h2, sub_re, one_re, crit_Re, Real.sqrt_eq_rpow]; norm_num

/-- ORACLE: spectral-theory/EtaZetaStripC.v : crit_line_zero_iff_collapse.
For every real `t`: `ζ(1/2 + it) = 0` iff the even-cutoff alternating sums collapse to `0`.
(No claim that such `t` exist, nor about zeros off the line.) -/
theorem crit_line_zero_iff_collapse (t : ℝ) (H0 : 0 < (crit_s t).re) (H1 : 1 - crit_s t ≠ 0) :
    ccollapses (ceta_partial (crit_s t)) ↔ zetaC (crit_s t) H0 H1 = 0 :=
  ceta_collapse_iff_zeta_zero _ H0 H1 (crit_factor_ne0 t)

/-- On the critical line, with the repository's ζ and all partial sums:
`ζ(1/2 + it) = 0` iff `Σ_{i<N} (−1)^i (i+1)^{−(1/2+it)} → 0`. -/
theorem crit_line_zero_iff_eta (t : ℝ) :
    TDLean.Zeta.zetaCont (crit_s t) = 0
      ↔ Tendsto (fun N => ∑ i ∈ range N, (-1 : ℂ) ^ i * cterm (crit_s t) i) atTop (𝓝 0) :=
  strip_zero_iff_eta_zero _ (crit_pos t) (by rw [crit_Re]; norm_num)

end TDLean.Spectral.EtaZetaStripC
