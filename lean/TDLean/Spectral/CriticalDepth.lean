/-
  TDLean.Spectral.CriticalDepth

  ORACLE: spectral-theory/CriticalDepth.v

  WHAT IS PROVED. All 28 Rocq results and the definitions `logit`, `depth`, `expit`. The
  coordinate `logit s = log(s/(1 − s))` on `(0, 1)` with inverse `expit d = eᵈ/(1 + eᵈ)`:
  `logit ½ = 0`, `logit (1 − s) = −logit s` (`logit_odd`), strict monotonicity
  (`logit_incr`, `logit_lt_iff`, `logit_le_iff`, `logit_inj`), `logit ∘ expit = id`,
  `expit ∘ logit = id` on `(0, 1)`, `expit (−d) = 1 − expit d`, the edges at infinite depth
  (`logit_diverge_right`, `logit_diverge_left`). `depth z = logit (Re z)`: `depth z = 0 ↔
  Re z = ½` on the open strip; `depth (1 − z) = depth (1 − z̄) = −depth z`, `depth z̄ = depth z`.
  With `ZetaOpenStrip.XiC_zeros_in_open_strip` (every zero of `ξ` has `0 < Re z < 1`):
  `RH_iff_depth_zero`, `RH_iff_depth_nonneg`, `zero_free_iff_depth_bound`.

  THE RIEMANN HYPOTHESIS IS NOT PROVED. `RiemannHypothesis` is
  `SpectralReflectionBridge.RiemannHypothesis` (a `def … : Prop`). `RH_iff_depth_zero` and
  `RH_iff_depth_nonneg` are equivalences of unproved statements: a monotone change of
  coordinate applied to `Re z = ½` (resp. `½ ≤ Re z`, `RH_iff_no_left`). They locate no zero.
  `zero_free_iff_depth_bound` likewise rewrites `Re z ≤ s₀` as `depth z ≤ logit s₀`.

  TRANSCRIPTION. `ln` is `Real.log` (only applied to positive arguments), `/ 2` is `2⁻¹`,
  `Cconj` is `starRingEnd ℂ`, `C0` is `0`, `XiC` is `RiemannXiEntire.XiC`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `expit_eq_sigmoid`: `expit = Real.sigmoid` (mathlib's logistic function).
  * `logitOrderIso : Set.Ioo 0 1 ≃o ℝ`, `logit` as an order isomorphism, inverse `expit`.
  * `tendsto_logit_right`, `tendsto_logit_left`: `logit → +∞` at `1⁻`, `→ −∞` at `0⁺`.

  FINDINGS. All true as stated, none vacuous. `logit_odd`'s hypothesis `0 < s < 1` is unused
  (`log` of an inverse, with mathlib's `log`; `logit_odd_all`). `logit_diverge_*` and
  `depth_conj` need no zero of `ξ`; `logit_expit` holds for every real `d`. Nothing here is
  about the location of zeros beyond the already-proved open strip.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SpectralReflectionBridge
import TDLean.Spectral.ZetaOpenStrip
import Mathlib.Analysis.SpecialFunctions.Sigmoid

namespace TDLean.Spectral.CriticalDepth

open Filter Topology
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.SpectralReflectionBridge (RiemannHypothesis Srefl Sbar Re_Srefl
  RH_iff_no_left)

/-! ## A. the coordinate -/

/-- ORACLE (definition): spectral-theory/CriticalDepth.v : logit. `log(s/(1 − s))`. -/
noncomputable def logit (s : ℝ) : ℝ := Real.log (s / (1 - s))

/-- ORACLE (definition): spectral-theory/CriticalDepth.v : depth. `logit (Re z)`. -/
noncomputable def depth (z : ℂ) : ℝ := logit z.re

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_pos_arg. -/
theorem logit_pos_arg (s : ℝ) (hs : 0 < s ∧ s < 1) : 0 < s / (1 - s) :=
  div_pos hs.1 (by linarith [hs.2])

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_half. -/
theorem logit_half : logit 2⁻¹ = 0 := by
  rw [logit, show (2⁻¹ : ℝ) / (1 - 2⁻¹) = 1 by norm_num, Real.log_one]

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_odd. `logit (1 − s) = −logit s`. -/
theorem logit_odd (s : ℝ) (_hs : 0 < s ∧ s < 1) : logit (1 - s) = -logit s := by
  rw [logit, logit, sub_sub_cancel, ← Real.log_inv, inv_div]

/-- `logit (1 − s) = −logit s` for every real `s` (mathlib's `log x⁻¹ = −log x`). -/
theorem logit_odd_all (s : ℝ) : logit (1 - s) = -logit s := by
  rw [logit, logit, sub_sub_cancel, ← Real.log_inv, inv_div]

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_incr. -/
theorem logit_incr (s t : ℝ) (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1) (hst : s < t) :
    logit s < logit t := by
  refine Real.log_lt_log (logit_pos_arg s hs) ?_
  rw [div_lt_div_iff₀ (by linarith [hs.2]) (by linarith [ht.2])]
  nlinarith

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_lt_iff. -/
theorem logit_lt_iff (s t : ℝ) (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1) :
    logit s < logit t ↔ s < t := by
  refine ⟨fun h => ?_, logit_incr s t hs ht⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h' | h'
  · exact absurd h (not_lt.2 (logit_incr t s ht hs h').le)
  · subst h'; exact lt_irrefl _ h

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_le_iff. -/
theorem logit_le_iff (s t : ℝ) (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1) :
    logit s ≤ logit t ↔ s ≤ t := by
  rw [← not_lt, ← not_lt, logit_lt_iff t s ht hs]

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_inj. -/
theorem logit_inj (s t : ℝ) (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1)
    (h : logit s = logit t) : s = t :=
  le_antisymm ((logit_le_iff s t hs ht).1 h.le) ((logit_le_iff t s ht hs).1 h.ge)

/-- ORACLE: spectral-theory/CriticalDepth.v : depth_zero_iff.
On the open strip, `depth z = 0 ↔ Re z = ½`. -/
theorem depth_zero_iff (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) : depth z = 0 ↔ z.re = 2⁻¹ := by
  refine ⟨fun h => logit_inj _ _ hz (by norm_num) (by rw [logit_half]; exact h), fun h => ?_⟩
  rw [depth, h, logit_half]

/-! ## A'. the inverse coordinate -/

/-- ORACLE (definition): spectral-theory/CriticalDepth.v : expit. `eᵈ/(1 + eᵈ)`. -/
noncomputable def expit (d : ℝ) : ℝ := Real.exp d / (1 + Real.exp d)

/-- **`expit` is mathlib's logistic function `Real.sigmoid`.** -/
theorem expit_eq_sigmoid : expit = Real.sigmoid := by
  funext d
  have he := Real.exp_pos d
  rw [expit, Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- ORACLE: spectral-theory/CriticalDepth.v : expit_range. -/
theorem expit_range (d : ℝ) : 0 < expit d ∧ expit d < 1 := by
  rw [expit_eq_sigmoid]; exact ⟨Real.sigmoid_pos d, Real.sigmoid_lt_one d⟩

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_expit. -/
theorem logit_expit (d : ℝ) : logit (expit d) = d := by
  have he := Real.exp_pos d
  rw [logit, expit, show Real.exp d / (1 + Real.exp d) / (1 - Real.exp d / (1 + Real.exp d))
    = Real.exp d by field_simp; ring, Real.log_exp]

/-- ORACLE: spectral-theory/CriticalDepth.v : expit_logit. -/
theorem expit_logit (s : ℝ) (hs : 0 < s ∧ s < 1) : expit (logit s) = s := by
  have h1 : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
  rw [expit, logit, Real.exp_log (logit_pos_arg s hs)]
  field_simp
  ring

/-- ORACLE: spectral-theory/CriticalDepth.v : expit_zero. -/
theorem expit_zero : expit 0 = 2⁻¹ := by rw [expit_eq_sigmoid, Real.sigmoid_zero]

/-- ORACLE: spectral-theory/CriticalDepth.v : expit_odd. -/
theorem expit_odd (d : ℝ) : expit (-d) = 1 - expit d := by
  rw [expit_eq_sigmoid, Real.sigmoid_neg]

/-- ORACLE: spectral-theory/CriticalDepth.v : expit_le_iff. -/
theorem expit_le_iff (a b : ℝ) : expit a ≤ expit b ↔ a ≤ b := by
  rw [expit_eq_sigmoid]; exact Real.sigmoid_le_iff

/-- ORACLE: spectral-theory/CriticalDepth.v : depth_le_value. -/
theorem depth_le_value (s D : ℝ) (hs : 0 < s ∧ s < 1) (h : logit s ≤ D) : s ≤ expit D := by
  rw [← expit_logit s hs]; exact (expit_le_iff _ _).2 h

/-- ORACLE: spectral-theory/CriticalDepth.v : value_le_depth. -/
theorem value_le_depth (s D : ℝ) (hs : 0 < s ∧ s < 1) (h : D ≤ logit s) : expit D ≤ s := by
  rw [← expit_logit s hs]; exact (expit_le_iff _ _).2 h

/-- **`logit` is an order isomorphism `(0, 1) ≃o ℝ`, with inverse `expit`.** -/
noncomputable def logitOrderIso : Set.Ioo (0 : ℝ) 1 ≃o ℝ where
  toFun s := logit s
  invFun d := ⟨expit d, expit_range d⟩
  left_inv s := Subtype.ext (expit_logit s s.2)
  right_inv d := logit_expit d
  map_rel_iff' {s t} := logit_le_iff s t s.2 t.2

/-! ## B. the edges are at infinite depth -/

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_diverge_right. -/
theorem logit_diverge_right (M : ℝ) :
    ∃ d, 0 < d ∧ ∀ s, 1 - d < s ∧ s < 1 → M < logit s := by
  obtain ⟨h0, h1⟩ := expit_range M
  refine ⟨1 - expit M, by linarith, fun s hs => ?_⟩
  have hs' : 0 < s ∧ s < 1 := ⟨by linarith [hs.1], hs.2⟩
  have := logit_incr (expit M) s ⟨h0, h1⟩ hs' (by linarith [hs.1])
  rwa [logit_expit] at this

/-- ORACLE: spectral-theory/CriticalDepth.v : logit_diverge_left. -/
theorem logit_diverge_left (M : ℝ) : ∃ d, 0 < d ∧ ∀ s, 0 < s ∧ s < d → logit s < M := by
  obtain ⟨h0, h1⟩ := expit_range M
  refine ⟨expit M, h0, fun s hs => ?_⟩
  have := logit_incr s (expit M) ⟨hs.1, by linarith [hs.2]⟩ ⟨h0, h1⟩ hs.2
  rwa [logit_expit] at this

/-- `logit s → +∞` as `s → 1⁻`. -/
theorem tendsto_logit_right : Tendsto logit (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨d, hd, H⟩ := logit_diverge_right (M + 1)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - d < 1 by linarith)] with s hs
  exact (H s hs).le.trans' (by linarith)

/-- `logit s → −∞` as `s → 0⁺`. -/
theorem tendsto_logit_left : Tendsto logit (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun M => ?_
  obtain ⟨d, hd, H⟩ := logit_diverge_left (M - 1)
  filter_upwards [Ioo_mem_nhdsGT hd] with s hs
  exact (H s hs).le.trans (by linarith)

/-! ## C. the Klein four-group acts on depth by a sign -/

/-- ORACLE: spectral-theory/CriticalDepth.v : Re_Sbar. -/
theorem Re_Sbar (z : ℂ) : (Sbar z).re = 1 - z.re := by simp [Sbar]

/-- ORACLE: spectral-theory/CriticalDepth.v : Re_Cconj. -/
theorem Re_Cconj (z : ℂ) : (starRingEnd ℂ z).re = z.re := Complex.conj_re z

/-- ORACLE: spectral-theory/CriticalDepth.v : depth_Srefl. -/
theorem depth_Srefl (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) : depth (Srefl z) = -depth z := by
  rw [depth, Re_Srefl, logit_odd _ hz, depth]

/-- ORACLE: spectral-theory/CriticalDepth.v : depth_Sbar. -/
theorem depth_Sbar (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) : depth (Sbar z) = -depth z := by
  rw [depth, Re_Sbar, logit_odd _ hz, depth]

/-- ORACLE: spectral-theory/CriticalDepth.v : depth_conj. -/
theorem depth_conj (z : ℂ) : depth (starRingEnd ℂ z) = depth z := by
  rw [depth, Re_Cconj, depth]

/-- ORACLE: spectral-theory/CriticalDepth.v : depth_fixed_iff. -/
theorem depth_fixed_iff (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) :
    depth (Sbar z) = depth z ↔ z.re = 2⁻¹ := by
  rw [depth_Sbar z hz, ← depth_zero_iff z hz]
  constructor <;> intro h <;> linarith

/-! ## D. depth is total on the zero set -/

/-- ORACLE: spectral-theory/CriticalDepth.v : zero_in_open_strip. -/
theorem zero_in_open_strip (z : ℂ) (hz : XiC z = 0) : 0 < z.re ∧ z.re < 1 :=
  ZetaOpenStrip.XiC_zeros_in_open_strip z hz

/-! ## E. the (unproved) Riemann hypothesis, in depth coordinates -/

/-- ORACLE: spectral-theory/CriticalDepth.v : RH_iff_depth_zero.
An equivalence of unproved statements; RH itself is not proved. -/
theorem RH_iff_depth_zero : RiemannHypothesis ↔ ∀ z, XiC z = 0 → depth z = 0 := by
  constructor
  · intro H z hz; exact (depth_zero_iff z (zero_in_open_strip z hz)).2 (H z hz)
  · intro H z hz; exact (depth_zero_iff z (zero_in_open_strip z hz)).1 (H z hz)

/-- ORACLE: spectral-theory/CriticalDepth.v : RH_iff_depth_nonneg.
An equivalence of unproved statements; RH itself is not proved. -/
theorem RH_iff_depth_nonneg : RiemannHypothesis ↔ ∀ z, XiC z = 0 → 0 ≤ depth z := by
  rw [RH_iff_no_left]
  constructor
  · intro H z hz
    rw [depth, ← logit_half]
    exact (logit_le_iff _ _ (by norm_num) (zero_in_open_strip z hz)).2 (H z hz)
  · intro H z hz
    have := H z hz
    rw [depth, ← logit_half] at this
    exact (logit_le_iff _ _ (by norm_num) (zero_in_open_strip z hz)).1 this

/-! ## F. zero-free region ↔ depth bound -/

/-- ORACLE: spectral-theory/CriticalDepth.v : zero_free_iff_depth_bound. -/
theorem zero_free_iff_depth_bound (s0 : ℝ) (hs0 : 0 < s0 ∧ s0 < 1) :
    (∀ z, XiC z = 0 → z.re ≤ s0) ↔ ∀ z, XiC z = 0 → depth z ≤ logit s0 := by
  constructor
  · intro H z hz; exact (logit_le_iff _ _ (zero_in_open_strip z hz) hs0).2 (H z hz)
  · intro H z hz; exact (logit_le_iff _ _ (zero_in_open_strip z hz) hs0).1 (H z hz)

end TDLean.Spectral.CriticalDepth
