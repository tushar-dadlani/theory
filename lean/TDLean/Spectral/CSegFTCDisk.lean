/-
  TDLean.Spectral.CSegFTCDisk

  ORACLE: spectral-theory/CSegFTCDisk.v

  WHAT THE ROCQ FILE PROVES. One result, `seg_FTC_disk`: the fundamental theorem of calculus
  along a segment with a primitive defined only on a convex set. If `U` is convex, `a, b ∈ U`,
  `f` is continuous (`CcontC f`) and `H' = f` at every point of `U`, then
  `seg_int f a b = H b − H a`. (`CGoursatFTC.seg_FTC` is the case `U = ℂ`.)

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv H z d` is `HasDerivAt H d z`; `seg_int` is
  `CSegInt.seg_int`; Rocq's `Convex` is `CPrimConv.Convex` (= mathlib `Convex ℝ`,
  `CPrimConv.Convex_iff`).

  MATHLIB IDENTIFICATIONS. The proof is `CPathFTC.pathint_FTC_pathint` (mathlib's
  `intervalIntegral.integral_eq_sub_of_hasDerivAt` composed with the segment). The segment
  integral is `TDLean.Newman.chordIntegral` (`CSegInt.seg_int_eq_chordIntegral`); the same
  statement for `edge` with continuity only along the segment is `edge_FTC_disk`.

  FINDINGS. True as stated, not vacuous. Only continuity of `f` along `[a, b]` is used
  (`edge_FTC_disk`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursatFTC
import TDLean.Spectral.CPrimConv

namespace TDLean.Spectral.CSegFTCDisk

open TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle
  TDLean.Spectral.CPrimConv

/-- The segment FTC with continuity of `f` only along the segment, for `edge`. -/
theorem edge_FTC_disk (U : ℂ → Prop) (HU : Convex U) (H f : ℂ → ℂ) (a b : ℂ)
    (hf : Continuous fun u => f (seg a b u)) (ha : U a) (hb : U b)
    (HH : ∀ z, U z → HasDerivAt H (f z) z) : edge f a b = H b - H a := by
  have hc : Continuous fun u => f (seg a b u) * seg' a b u := hf.mul (Ccont_seg' a b)
  have := CPathFTC.pathint_FTC H f (seg a b) (seg' a b) hc 0 1 zero_le_one
    (fun s h0 h1 => HH _ (HU a b ha hb s ⟨h0, h1⟩))
    (fun s _ _ => CGoursatFTC.dseg_Re a b s) (fun s _ _ => CGoursatFTC.dseg_Im a b s)
  rw [seg_1, seg_0] at this
  exact this

/-- ORACLE: spectral-theory/CSegFTCDisk.v : seg_FTC_disk.
On a convex `U`, a primitive `H` of `f` on `U` gives `seg_int f a b = H b − H a` for
`a, b ∈ U`. -/
theorem seg_FTC_disk (U : ℂ → Prop) (HU : Convex U) (H f : ℂ → ℂ) (Hf : CcontC f) (a b : ℂ)
    (ha : U a) (hb : U b) (HH : ∀ z, U z → HasDerivAt H (f z) z) :
    seg_int f a b = H b - H a := by
  rw [seg_int_eq (continuous_seg_of_CcontC Hf a b)]
  exact edge_FTC_disk U HU H f a b (continuous_seg_of_CcontC Hf a b) ha hb HH

/-- Non-vacuity: on the unit disc, `H = z²/2` is a primitive of `f = z`, and the segment
integral from `0` to `1/2` is `1/8`. -/
theorem seg_FTC_disk_example :
    seg_int (fun z => z) 0 (1 / 2) = 1 / 8 := by
  rw [seg_FTC_disk (· ∈ Metric.ball (0 : ℂ) 1) ((Convex_iff _).2 (convex_ball 0 1))
    (fun z => z ^ 2 / 2) (fun z => z) (CcontC_of_continuous continuous_id) 0 (1 / 2)
    (by simp) (by simp; norm_num) fun z _ => by
      simpa using ((hasDerivAt_pow 2 z).div_const 2)]
  norm_num

end TDLean.Spectral.CSegFTCDisk
