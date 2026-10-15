/-
  TDLean.Spectral.ZeroFreeRegion

  ORACLE: spectral-theory/ZeroFreeRegion.v

  WHAT THE ROCQ FILE PROVES. With `zF` the total ζ (`ZetaFn`), `zDF` its derivative
  (`ZetaDeriv`), `δ = 81/(256K)`:
  * `region_from_inputs` (pure algebra): `0 ≤ M`, `0 ≤ A`, `K = 16 A M⁴ > 0`, `β ≤ 1`,
    `V = ‖zF(1 + δ + ig)‖`, `V ≤ 2 (1 + δ − β) M` and `δ³ ≤ A V⁴` give `β ≤ 1 − 27/(256K)`;
  * `region_of_zero`: a zero `zF(β + ig) = 0` with `0 < β ≤ 1`, `|g| ≥ 1`, `δ ≤ 1`,
    `K = 16 · 343 (log(2|g|) + 10) · M⁴`, and a bound `‖zDF(x + ig)‖ ≤ M` on the horizontal
    segment `β ≤ x ≤ 1 + δ` (plus the derivative there), has `β ≤ 1 − 27/(256K)`
    (`CHorizMVT.horiz_mvt` + `ZetaLowerBound.zeta_lower_log` + `ZeroFreeOpt.quartic_opt`);
  * `deriv_on_segment` (the derivative hypothesis is free), `region_of_zero'` (without it),
    `depth_of_zero` (`depth(β + ig) ≤ log(256K/27)`, via `ZeroFreeOpt.depth_of_quartic`).
  All 5 results are ported with their names.

  WHAT THIS IS, AND IS NOT. A CONDITIONAL, per-zero statement: the derivative bound `M` on the
  segment from the zero itself is a hypothesis, and `K` depends on it. It is NOT a zero-free
  region `σ ≥ 1 − c/log|t|` (nor any region uniform in `t`): no bound on `M` in terms of `g` is
  proved or assumed here. For each zero a suitable `M` exists (`region_hyps_of_zero`: `ζ'` is
  bounded on the compact segment), which yields only `β < 1`, already known
  (`ZetaOpenStrip.zetaCont_zero_re_lt_one`). The repository's unconditional results remain
  `ζ ≠ 0` on `Re s ≥ 1` and the per-disc sub-strips of `DepthBound`. Nothing about RH.

  BEYOND ROCQ.
  * `region_from_inputs_alg`: the algebraic core needs only `0 ≤ V` (the value of `V` is
    irrelevant).
  * `region_hyps_of_zero`: every zero `β + ig` of `ζ = TDLean.Zeta.zetaCont` with `β > 0`,
    `|g| ≥ 1` satisfies ALL hypotheses of `region_of_zero'` for some `M > 0` (compactness);
    `region_of_zero'_nonvacuous`: such a zero exists (a zero of `ξ`: `|Im| > √3` since
    `‖ρ‖ > 2`, `XiRmin.two_lt_rmin`).
  * `region_of_zero_zetaCont`: `region_of_zero'` for `zetaCont` and `deriv zetaCont`.

  FINDINGS. All true as stated, none vacuous. Redundant hypotheses: `β ≤ 1` in
  `region_of_zero`/`'` (a zero with `β > 0` has `β < 1`), and in `region_from_inputs` the
  identity `V = ‖zF(…)‖` (only `V ≥ 0` is used). The hypothesis `0 < β` is essential to the
  meaning (though the proof of `region_of_zero` does not use it; the derivative hypothesis
  along the segment does the work): `zF` is `0` on `Re s ≤ 0` by definition
  (`zF_eq_zero_of_re_nonpos`), so there `zF(β + ig) = 0` says nothing about ζ. The name and
  header ("the zero-free-region argument") overstate: a uniform region needs a uniform `M`
  (Rocq's later `ZetaZeroFree.v` combines this file with `ZetaDerivBoundExt`; not ported here).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CHorizMVT
import TDLean.Spectral.ZetaLowerBound
import TDLean.Spectral.ZetaDeriv
import TDLean.Spectral.ZeroFreeOpt
import TDLean.Spectral.ZetaOpenStrip
import TDLean.Spectral.RiemannHypothesisXi
import TDLean.Spectral.XiRmin

namespace TDLean.Spectral.ZeroFreeRegion

open Complex Set
open TDLean.Spectral.ZetaFn (zF inDom inDomSet zF_eq_zetaCont)
open TDLean.Spectral.ZetaDeriv (zDF)
open TDLean.Spectral.CriticalDepth (depth)

/-! ## The algebraic core -/

/-- **Beyond Rocq.** The algebraic core with only `0 ≤ V`. -/
theorem region_from_inputs_alg (beta K M A V : ℝ) (HM : 0 ≤ M) (HA : 0 ≤ A) (HK : 0 < K)
    (HKdef : K = 16 * A * M ^ 4) (Hb : beta ≤ 1) (HV0 : 0 ≤ V)
    (HMVT : V ≤ 2 * (1 + 81 / (256 * K) - beta) * M)
    (Hlow : (81 / (256 * K)) ^ 3 ≤ A * V ^ 4) : beta ≤ 1 - 27 / (256 * K) := by
  set dl := 81 / (256 * K) with hdl
  set u := 1 - beta with hu
  have Hu0 : 0 ≤ u := by rw [hu]; linarith
  have Hdl0 : 0 < dl := by positivity
  have Hsum : 1 + dl - beta = u + dl := by rw [hu]; ring
  have Hpos : 0 ≤ 2 * (u + dl) * M := by positivity
  have HV4 : V ^ 4 ≤ (2 * (u + dl) * M) ^ 4 :=
    pow_le_pow_left₀ HV0 (by rw [← Hsum]; exact HMVT) 4
  have HAV : A * V ^ 4 ≤ A * (2 * (u + dl) * M) ^ 4 := mul_le_mul_of_nonneg_left HV4 HA
  have HKeq : A * (2 * (u + dl) * M) ^ 4 = K * (u + dl) ^ 4 := by rw [HKdef]; ring
  have Hquart : dl ^ 3 ≤ K * (u + dl) ^ 4 := by linarith
  have Hopt := ZeroFreeOpt.quartic_opt u K HK Hu0 Hquart
  rw [hu] at Hopt
  linarith

/-- ORACLE: spectral-theory/ZeroFreeRegion.v : region_from_inputs.
Pure algebra: `V ≤ 2 (1 + δ − β) M`, `δ³ ≤ A V⁴`, `K = 16 A M⁴` give `β ≤ 1 − 27/(256K)`. -/
theorem region_from_inputs (beta g K M A V : ℝ) (HM : 0 ≤ M) (HA : 0 ≤ A) (HK : 0 < K)
    (HKdef : K = 16 * A * M ^ 4) (Hb : beta ≤ 1)
    (HV : V = ‖zF ⟨1 + 81 / (256 * K), g⟩‖)
    (HMVT : V ≤ 2 * (1 + 81 / (256 * K) - beta) * M)
    (Hlow : (81 / (256 * K)) ^ 3 ≤ A * V ^ 4) : beta ≤ 1 - 27 / (256 * K) :=
  region_from_inputs_alg beta K M A V HM HA HK HKdef Hb (HV ▸ norm_nonneg _) HMVT Hlow

/-! ## The wiring: from a zero of ζ to the bound -/

/-- ORACLE: spectral-theory/ZeroFreeRegion.v : region_of_zero.
A zero `zF(β + ig) = 0` with a derivative bound `M` on the segment `[β, 1 + δ] + ig` has
`β ≤ 1 − 27/(256K)`, `K = 16 · 343 (log(2|g|) + 10) · M⁴`. The bound `M` is a hypothesis. -/
theorem region_of_zero (beta g M K : ℝ) (HM : 0 < M) (Hg : 1 ≤ |g|) (_Hb0 : 0 < beta)
    (Hb1 : beta ≤ 1) (HKdef : K = 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4)
    (Hzero : zF ⟨beta, g⟩ = 0) (Hdl1 : 81 / (256 * K) ≤ 1)
    (Hder : ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) → HasDerivAt zF (zDF ⟨x, g⟩) ⟨x, g⟩)
    (Hbd : ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) → ‖zDF ⟨x, g⟩‖ ≤ M) :
    beta ≤ 1 - 27 / (256 * K) := by
  have HlnA : 0 ≤ Real.log (2 * |g|) := Real.log_nonneg (by linarith)
  have HA : 0 < 343 * (Real.log (2 * |g|) + 10) := by positivity
  have HK : 0 < K := by rw [HKdef]; positivity
  have Hdl0 : 0 < 81 / (256 * K) := by positivity
  have Hba : beta ≤ 1 + 81 / (256 * K) := by linarith
  have HMV := CHorizMVT.horiz_mvt zF (fun s => zDF s) beta (1 + 81 / (256 * K)) g M Hba
    HM.le Hder Hbd
  rw [Hzero, sub_zero] at HMV
  have HLB := ZetaLowerBound.zeta_lower_log (1 + 81 / (256 * K)) g (by linarith)
    (by linarith) Hg
  rw [show 1 + 81 / (256 * K) - 1 = 81 / (256 * K) by ring] at HLB
  exact region_from_inputs beta g K M _ _ HM.le HA.le HK HKdef Hb1 rfl HMV HLB

/-- ORACLE: spectral-theory/ZeroFreeRegion.v : deriv_on_segment.
`zF` has derivative `zDF` at `x + ig` for `x ≥ β > 0`, `|g| ≥ 1`. -/
theorem deriv_on_segment (beta g x : ℝ) (Hb : 0 < beta) (Hx : beta ≤ x) (Hg : 1 ≤ |g|) :
    HasDerivAt zF (zDF ⟨x, g⟩) ⟨x, g⟩ := by
  refine ZetaDeriv.zF_hasDerivAt' ⟨by simp only; linarith, fun h => ?_⟩
  have hg0 : g = 0 := by simpa using congrArg Complex.im h
  rw [hg0, abs_zero] at Hg
  linarith

/-- ORACLE: spectral-theory/ZeroFreeRegion.v : region_of_zero'.
`region_of_zero` without the (automatic) derivative hypothesis. The bound `M` on `‖ζ'‖` along
the segment is still a hypothesis: this is not a uniform zero-free region. -/
theorem region_of_zero' (beta g M K : ℝ) (HM : 0 < M) (Hg : 1 ≤ |g|) (Hb0 : 0 < beta)
    (Hb1 : beta ≤ 1) (HKdef : K = 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4)
    (Hzero : zF ⟨beta, g⟩ = 0) (Hdl1 : 81 / (256 * K) ≤ 1)
    (Hbd : ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) → ‖zDF ⟨x, g⟩‖ ≤ M) :
    beta ≤ 1 - 27 / (256 * K) :=
  region_of_zero beta g M K HM Hg Hb0 Hb1 HKdef Hzero Hdl1
    (fun x hx => deriv_on_segment beta g x Hb0 hx.1 Hg) Hbd

/-- ORACLE: spectral-theory/ZeroFreeRegion.v : depth_of_zero.
Under the hypotheses of `region_of_zero'`, `depth(β + ig) ≤ log(256K/27)`. -/
theorem depth_of_zero (beta g M K : ℝ) (HM : 0 < M) (Hg : 1 ≤ |g|) (Hb0 : 0 < beta)
    (Hb1 : beta ≤ 1) (HKdef : K = 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4)
    (Hzero : zF ⟨beta, g⟩ = 0) (Hdl1 : 81 / (256 * K) ≤ 1)
    (Hbd : ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) → ‖zDF ⟨x, g⟩‖ ≤ M) :
    depth ⟨beta, g⟩ ≤ Real.log (256 * K / 27) := by
  have HlnA : 0 ≤ Real.log (2 * |g|) := Real.log_nonneg (by linarith)
  have HK : 0 < K := by rw [HKdef]; positivity
  have H81 : 81 ≤ 256 * K := by rwa [div_le_one (by positivity)] at Hdl1
  exact ZeroFreeOpt.depth_of_quartic ⟨beta, g⟩ K HK (by linarith) Hb0
    (region_of_zero' beta g M K HM Hg Hb0 Hb1 HKdef Hzero Hdl1 Hbd)

/-! ## Beyond Rocq: the meaning of the hypotheses -/

/-- `zF` vanishes identically on `Re s ≤ 0` (it is `0` off its domain): the hypothesis
`0 < β` is what makes `zF(β + ig) = 0` a statement about ζ. -/
theorem zF_eq_zero_of_re_nonpos (s : ℂ) (hs : s.re ≤ 0) : zF s = 0 := by
  rw [ZetaFn.zF_eq_indicator, indicator_of_notMem]
  exact fun h => absurd h.1 (not_lt.2 hs)

theorem inDom_mk (x g : ℝ) (hx : 0 < x) (hg : g ≠ 0) : inDom ⟨x, g⟩ :=
  ⟨hx, fun h => hg (by simpa using (congrArg Complex.im h).symm)⟩

/-- `region_of_zero'` for the repository's ζ (`TDLean.Zeta.zetaCont`) and `ζ'`. -/
theorem region_of_zero_zetaCont (beta g M K : ℝ) (HM : 0 < M) (Hg : 1 ≤ |g|) (Hb0 : 0 < beta)
    (HKdef : K = 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4)
    (Hzero : TDLean.Zeta.zetaCont ⟨beta, g⟩ = 0) (Hdl1 : 81 / (256 * K) ≤ 1)
    (Hbd : ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) →
      ‖deriv TDLean.Zeta.zetaCont ⟨x, g⟩‖ ≤ M) :
    beta ≤ 1 - 27 / (256 * K) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at Hg; linarith
  have Hb1 : beta ≤ 1 := (ZetaOpenStrip.zetaCont_zero_re_lt_one (s := ⟨beta, g⟩) Hb0 Hzero).le
  refine region_of_zero' beta g M K HM Hg Hb0 Hb1 HKdef ?_ Hdl1 fun x hx => ?_
  · rw [zF_eq_zetaCont (inDom_mk beta g Hb0 hg0)]; exact Hzero
  · rw [ZetaDeriv.zDF_eq_deriv (inDom_mk x g (by linarith [hx.1]) hg0)]; exact Hbd x hx

/-- **Every zero satisfies the hypotheses of `region_of_zero'`**: for a zero `β + ig` of
`zetaCont` with `β > 0`, `|g| ≥ 1`, some `M > 0` makes all hypotheses true (`ζ'` is bounded on
the compact segment `[β, 2] + ig`). The resulting conclusion is only `β < 1`. -/
theorem region_hyps_of_zero (beta g : ℝ) (Hb0 : 0 < beta) (Hg : 1 ≤ |g|)
    (Hzero : TDLean.Zeta.zetaCont ⟨beta, g⟩ = 0) :
    ∃ M K : ℝ, 0 < M ∧ beta ≤ 1 ∧ K = 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4 ∧
      zF ⟨beta, g⟩ = 0 ∧ 81 / (256 * K) ≤ 1 ∧
      ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) → ‖zDF ⟨x, g⟩‖ ≤ M := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at Hg; linarith
  have Hb1 : beta < 1 := ZetaOpenStrip.zetaCont_zero_re_lt_one (s := ⟨beta, g⟩) Hb0 Hzero
  have hcont : ContinuousOn (fun x : ℝ => zDF ⟨x, g⟩) (Icc beta 2) := by
    have hpath : Continuous fun x : ℝ => (⟨x, g⟩ : ℂ) := by
      have : (fun x : ℝ => (⟨x, g⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (g : ℂ) * I := by
        funext x; apply Complex.ext <;> simp
      rw [this]; fun_prop
    exact ZetaDeriv.zDF_differentiableOn.continuousOn.comp hpath.continuousOn
      fun x hx => inDom_mk x g (by linarith [hx.1]) hg0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M := max C 1 with hMdef
  have HM : 0 < M := lt_max_of_lt_right one_pos
  have HlnA : 0 ≤ Real.log (2 * |g|) := Real.log_nonneg (by linarith)
  set K := 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4 with hK
  have HM4 : 1 ≤ M ^ 4 := one_le_pow₀ (le_max_right _ _)
  have HK : 54880 ≤ K := by
    rw [hK]; nlinarith
  have Hdl1 : 81 / (256 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨M, K, HM, Hb1.le, rfl, ?_, Hdl1, fun x hx => ?_⟩
  · rw [zF_eq_zetaCont (inDom_mk beta g Hb0 hg0)]; exact Hzero
  · have h2 : x ≤ 2 := by linarith [hx.2]
    exact (hC x ⟨hx.1, h2⟩).trans (le_max_left _ _)

/-- **`region_of_zero'` is not vacuous**: there are `β, g, M, K` satisfying all of its
hypotheses (from a zero of `ξ`, which lies in the open strip with `|Im| ≥ 1`). -/
theorem region_of_zero'_nonvacuous : ∃ beta g M K : ℝ, 0 < M ∧ 1 ≤ |g| ∧ 0 < beta ∧
    beta ≤ 1 ∧ K = 16 * (343 * (Real.log (2 * |g|) + 10)) * M ^ 4 ∧ zF ⟨beta, g⟩ = 0 ∧
    81 / (256 * K) ≤ 1 ∧ ∀ x, beta ≤ x ∧ x ≤ 1 + 81 / (256 * K) → ‖zDF ⟨x, g⟩‖ ≤ M := by
  obtain ⟨z, hz, -⟩ := XiInfinitelyManyZeros.xi_zero_outside []
  have hs := ZetaOpenStrip.XiC_zeros_in_open_strip z hz
  have hn : 2 < ‖z‖ := XiRmin.two_lt_rmin.trans_le (XiRmin.rmin_le z hz)
  have hne : z ≠ 1 := by rintro rfl; simp at hs
  have hzeta := (RiemannHypothesisXi.XiC_eq_zero_iff_zetaCont hs.1 hne).1 hz
  have hg : 1 ≤ |z.im| := by
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : 4 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hre : z.re ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have him : 1 ≤ z.im ^ 2 := by nlinarith
    rw [← sq_abs] at him
    nlinarith [abs_nonneg z.im]
  have hz' : TDLean.Zeta.zetaCont ⟨z.re, z.im⟩ = 0 := by simpa using hzeta
  obtain ⟨M, K, HM, Hb1, HK, Hz, Hdl, Hbd⟩ := region_hyps_of_zero z.re z.im hs.1 hg hz'
  exact ⟨z.re, z.im, M, K, HM, hg, hs.1, Hb1, HK, Hz, Hdl, Hbd⟩

end TDLean.Spectral.ZeroFreeRegion
