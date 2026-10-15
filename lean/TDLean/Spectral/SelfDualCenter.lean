/-
  TDLean.Spectral.SelfDualCenter

  ORACLE: spectral-theory/SelfDualCenter.v

  WHAT THE ROCQ FILE PROVES. With `wrefl w z = w − z`: `Re (wrefl w z) = w − Re z`
  (`Re_wrefl`); `Re (wrefl w z) = Re z ↔ Re z = w/2` (`wrefl_center`); `XiC z = XiC (1 − z)`
  restated as `XiC z = XiC (wrefl 1 z)` (`FE_weight_one`, = `XiC_symmetric`);
  `Re (wrefl 1 z) = Re z ↔ Re z = ½` (`self_dual_center`, `critical_line_pinned`); on that
  line `Im XiC z = 0` (`self_dual_is_coherence`, = `CoherenceSingularity.coherence_line`);
  `J s = J (1 − s)` for real `s ≠ 0, 1` (`theta_FE_weight_one`, = `J_symmetric`).
  All 7 Rocq results and the definition `wrefl` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `FE_weight_one_xi`: `ξ z = ξ (wrefl 1 z)` for `ξ = TDLean.FE.xi`; `theta_FE_weight_one`
    is `Λ(1 − s) = Λ(s)` on the real line through `RiemannThetaFE.J_eq_completedZeta`.
  * `self_dual_center_iff_Sbar`: the locus `Re (wrefl 1 z) = Re z` is the fixed set of
    `Sbar z = 1 − z̄` (`CoherenceSingularity.Sbar`).

  BEYOND ROCQ: THE WEIGHT IS PINNED. `wrefl_symmetry_iff`: `(∀ z, XiC z = XiC (wrefl w z))
  ↔ w = 1`. The Rocq file asserts that weight one is forced ("not by fiat") but proves only
  that weight one works; here every other weight is excluded (`XiC` would be periodic with
  period `1 − w` on ℝ, but `XiC s > ½ = XiC 0` for real `s > 1`, using `T > 0`, `T_pos`).

  FINDINGS. All true as stated, nothing vacuous. `wrefl_center`, `self_dual_center` and
  `critical_line_pinned` are linear arithmetic on real parts: they hold for any function in
  place of `XiC`. `FE_weight_one` is `XiC_symmetric` (itself algebra in `TC`; its content
  as ζ's functional equation is `XiC = ξ`). The header's "1/2 is the archimedean self-dual
  weight" (θ-transform, product formula) is interpretation; no θ or adelic statement is used.
  Nothing here concerns the location of zeros of ζ. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.CImproperIntegral

namespace TDLean.Spectral.SelfDualCenter

open Complex MeasureTheory Set
open TDLean.Spectral.RiemannXiEntire (XiC XiC_symmetric XiC_agree XiC_zero_one)
open TDLean.Spectral.RiemannThetaFE (J)
open TDLean.Spectral.MellinTail (T wker)

/-- ORACLE (definition): spectral-theory/SelfDualCenter.v : wrefl.
The weight-`w` reflection `z ↦ w − z`. -/
noncomputable def wrefl (w : ℝ) (z : ℂ) : ℂ := (w : ℂ) - z

/-- ORACLE: spectral-theory/SelfDualCenter.v : Re_wrefl. -/
theorem Re_wrefl (w : ℝ) (z : ℂ) : (wrefl w z).re = w - z.re := by simp [wrefl]

/-- ORACLE: spectral-theory/SelfDualCenter.v : wrefl_center.
`Re (w − z) = Re z ↔ Re z = w/2`. -/
theorem wrefl_center (w : ℝ) (z : ℂ) : (wrefl w z).re = z.re ↔ z.re = w / 2 := by
  rw [Re_wrefl]; constructor <;> intro h <;> linarith

/-- ORACLE: spectral-theory/SelfDualCenter.v : FE_weight_one. `XiC z = XiC (1 − z)`. -/
theorem FE_weight_one (z : ℂ) : XiC z = XiC (wrefl 1 z) := by
  rw [wrefl, ofReal_one]; exact XiC_symmetric z

/-- `FE_weight_one` for the repository's `ξ = TDLean.FE.xi`. -/
theorem FE_weight_one_xi (z : ℂ) : TDLean.FE.xi z = TDLean.FE.xi (wrefl 1 z) := by
  rw [← RiemannXiEntire.XiC_eq_xi]; exact FE_weight_one z

/-- ORACLE: spectral-theory/SelfDualCenter.v : self_dual_center.
`Re (1 − z) = Re z ↔ Re z = ½`. -/
theorem self_dual_center (z : ℂ) : (wrefl 1 z).re = z.re ↔ z.re = 2⁻¹ := by
  rw [wrefl_center]; norm_num

/-- The self-dual locus is the fixed set of `Sbar z = 1 − z̄`. -/
theorem self_dual_center_iff_Sbar (z : ℂ) :
    (wrefl 1 z).re = z.re ↔ CoherenceSingularity.Sbar z = z := by
  rw [self_dual_center, CoherenceSingularity.Sbar_fixed_iff]

/-- ORACLE: spectral-theory/SelfDualCenter.v : self_dual_is_coherence.
`Re (1 − z) = Re z → Im (XiC z) = 0`. -/
theorem self_dual_is_coherence (z : ℂ) (h : (wrefl 1 z).re = z.re) : (XiC z).im = 0 :=
  CoherenceSingularity.coherence_line z ((self_dual_center z).1 h)

/-- ORACLE: spectral-theory/SelfDualCenter.v : theta_FE_weight_one.
`J s = J (1 − s)` for real `s ≠ 0, 1` (`RiemannThetaFE.J_symmetric`). -/
theorem theta_FE_weight_one (s : ℝ) (h0 : s ≠ 0) (h1 : s ≠ 1) : J s = J (1 - s) :=
  RiemannThetaFE.J_symmetric s h0 h1

/-- `theta_FE_weight_one` read through `J = Λ`: `Λ(1 − s) = Λ(s)` for real `s`. -/
theorem theta_FE_weight_one_completedZeta (s : ℝ) :
    TDLean.FE.completedZeta (1 - (s : ℂ)) = TDLean.FE.completedZeta s :=
  RiemannThetaFE.J_symmetric_completedZeta s

/-- ORACLE: spectral-theory/SelfDualCenter.v : critical_line_pinned.
`Re z = ½ ↔ Re (1 − z) = Re z`. -/
theorem critical_line_pinned (z : ℂ) : z.re = 2⁻¹ ↔ (wrefl 1 z).re = z.re :=
  (self_dual_center z).symm

/-! ## Beyond Rocq: the weight is forced -/

/-- `T s ≥ 0`. -/
theorem T_nonneg (s : ℝ) : 0 ≤ T s :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => MellinTail.wker_nonneg s u

/-- `T s > 0` (`T s ≥ ∫₁² wker s > 0`). -/
theorem T_pos (s : ℝ) : 0 < T s := by
  have h12 : ∫ u in (1 : ℝ)..2, wker s u ≤ T s :=
    CImproperIntegral.pint1_le_improper (wker s) (MellinTail.wker_int s)
      ((ImproperCv1.ImproperCv1_iff _ _).1 (MellinTail.T_spec s))
      (fun x _ => MellinTail.wker_nonneg s x) 2 (by norm_num)
  refine lt_of_lt_of_le ?_ h12
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (MellinTail.wker_int s 1 2)
    (fun u _ => ?_) (by norm_num)
  rw [wker]
  exact mul_pos (Real.rpow_pos_of_pos (MellinElem.clamp_pos u) _)
    (RiemannPsi.Psi_pos _ (MellinElem.clamp_pos u))

/-- For real `s > 1`, `XiC s ≠ ½`. -/
theorem XiC_ne_half {s : ℝ} (hs : 1 < s) : XiC (s : ℂ) ≠ 1 / 2 := by
  intro h
  rw [XiC_agree] at h
  have h' : (2⁻¹ + 2⁻¹ * (s * ((s - 1) * (T s + T (1 - s)))) : ℝ) = 1 / 2 := by
    have := congrArg Complex.re h
    simpa using this
  have hp : 0 < s * ((s - 1) * (T s + T (1 - s))) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith [T_pos s, T_nonneg (1 - s)]))
  linarith

/-- **Beyond Rocq.** The functional equation pins the weight:
`(∀ z, XiC z = XiC (w − z)) ↔ w = 1`. -/
theorem wrefl_symmetry_iff (w : ℝ) : (∀ z, XiC z = XiC (wrefl w z)) ↔ w = 1 := by
  refine ⟨fun H => ?_, fun h => h ▸ FE_weight_one⟩
  by_contra hw
  set q : ℝ := 1 - w with hq
  have hq0 : q ≠ 0 := by intro h0; apply hw; linarith
  -- `x ↦ XiC x` is `q`-periodic on ℝ
  have hper : Function.Periodic (fun x : ℝ => XiC (x : ℂ)) q := by
    intro x
    simp only
    rw [eq_comm, H (x : ℂ), wrefl, XiC_symmetric]
    congr 1; rw [hq]; push_cast; ring
  have hper' : Function.Periodic (fun x : ℝ => XiC (x : ℂ)) |q| := by
    rcases abs_cases q with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hper
    · rw [h]; exact hper.neg
  have hqa : 0 < |q| := abs_pos.2 hq0
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |q|)
  have hs : 1 < (n : ℝ) * |q| := by
    rwa [div_lt_iff₀ hqa] at hn
  have h1 := hper'.nat_mul_eq n
  simp only [Complex.ofReal_zero] at h1
  rw [XiC_zero_one.1] at h1
  exact XiC_ne_half hs (by exact_mod_cast h1)

end TDLean.Spectral.SelfDualCenter
