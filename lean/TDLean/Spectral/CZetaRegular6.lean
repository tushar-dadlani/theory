/-
  TDLean.Spectral.CZetaRegular6

  ORACLE: spectral-theory/CZetaRegular6.v

  WHAT THE ROCQ FILE PROVES. The total regular part `BfnT s = 1 + BsumT s`, where
  `BsumT s = Bsum s` on `Re s > 0` and `0` elsewhere (`BsumT`, `BfnT`), is holomorphic on all
  of `Re s > 0`, the pole `s = 1` included (`BfnT_holo`):
  * `BfnT 1 = 1` (`BfnT_at1`), and `BfnT s = (s − 1)·zF s` off the pole (`BfnT_eq`, via
    `Bsum_off1`: `Bsum s = (s − 1)·∑ gtermC s n`);
  * at `s = 1` the derivative is `ellsum` (`BfnT_deriv1`), because
    `BfnT(1 + h) − BfnT(1) = h·G(1 + h)` with `G → ellsum` (`CZetaRegular5.G_limit`);
  * off the pole, `BfnT` agrees near `z` with `(w − 1)·zF w` (`is_Cderiv_congr_local`,
    `BfnT_holo_off1`).
  `gtermC_proj_irrel`: the chosen limit of `∑ gtermC s n` does not depend on the proofs.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv F z d` is `HasDerivAt F d z`
  (`Holomorphic.is_Cderiv_iff_hasDerivAt`); `Bsum`, `bterm` are `CZetaRegular`'s; `zF` is
  `ZetaFn.zF`; Rocq's `proj1_sig (gtermC_cv s H0 H1)` is `Classical.choose (gtermC_cv s H0 H1)`
  (in Lean `gtermC_cv` is an `∃`); `ellsum` is `CZetaRegular2.ellsum`; Rocq's
  `Cminus C1 s <> C0` is `1 − s ≠ 0`.

  REPOSITORY / MATHLIB IDENTIFICATIONS. On `Re s > 0`, `BfnT` is wave 4's
  `CZetaRegular.Breg s = 1 + (s − 1)·TDLean.Zeta.zetaDiffSum s` (`BfnT_eq_Breg`), i.e.
  `(s − 1)·TDLean.Zeta.zetaCont s` for `s ≠ 1` (`BfnT_eq_zetaCont`); `ellsum` is Euler's
  constant γ, so `BfnT_deriv1` is `ZetaResidue.hasDerivAt_Breg_one` (`(s − 1)ζ(s)` has slope γ
  at `1`). `BfnT_holo` is `DifferentiableOn ℂ BfnT {s | 0 < Re s}` (`BfnT_differentiableOn`).
  The chosen limit of `∑ gtermC s n` is `TDLean.Zeta.zetaDiffSum s`
  (`CZetaRegular5.Cseries_cv_gtermC_eq`).

  FINDINGS. All true as stated, none vacuous. `gtermC_proj_irrel` is definitional in Lean
  (proof irrelevance); its content — any two limits of the series agree — is
  `gtermC_limit_unique`. `is_Cderiv_congr_local` is mathlib's
  `HasDerivAt.congr_of_eventuallyEq`. Off `Re s > 0` the value `BfnT s = 1` is a convention.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaRegular5
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.ZetaResidue

namespace TDLean.Spectral.CZetaRegular6

open Complex Filter Topology Set TDLean.Spectral.CSeries TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CZetaRegular TDLean.Spectral.CZetaRegular2 TDLean.Spectral.ZetaFn

/-- ORACLE: spectral-theory/CZetaRegular6.v : gtermC_proj_irrel.
The chosen limit does not depend on the domain proofs (definitional: proof irrelevance). -/
theorem gtermC_proj_irrel (s : ℂ) (Ha : 0 < s.re) (Hb : 1 - s ≠ 0) (Hc : 0 < s.re)
    (Hd : 1 - s ≠ 0) :
    Classical.choose (gtermC_cv s Ha Hb) = Classical.choose (gtermC_cv s Hc Hd) := rfl

/-- The content behind `gtermC_proj_irrel`: any two limits of `∑ gtermC s n` agree (both are
`TDLean.Zeta.zetaDiffSum s`). -/
theorem gtermC_limit_unique (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (G G' : ℂ)
    (hG : Cseries_cv (gtermC s) G) (hG' : Cseries_cv (gtermC s) G') : G = G' := by
  rw [CZetaRegular5.Cseries_cv_gtermC_eq s H0 H1 G hG,
    CZetaRegular5.Cseries_cv_gtermC_eq s H0 H1 G' hG']

/-- The chosen limit is `TDLean.Zeta.zetaDiffSum s`. -/
theorem choose_gtermC_cv_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Classical.choose (gtermC_cv s H0 H1) = TDLean.Zeta.zetaDiffSum s :=
  CZetaRegular5.Cseries_cv_gtermC_eq s H0 H1 _ (Classical.choose_spec (gtermC_cv s H0 H1))

/-- ORACLE: spectral-theory/CZetaRegular6.v : Bsum_off1.
Off the pole, `Bsum s = (s − 1)·∑ gtermC s n`. -/
theorem Bsum_off1 (s : ℂ) (H : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Bsum s H = (s - 1) * Classical.choose (gtermC_cv s H H1) := by
  rw [choose_gtermC_cv_eq s H H1, Bsum_eq]

/-! ## The total wrapper -/

/-- ORACLE: spectral-theory/CZetaRegular6.v : BsumT. `Bsum` on `Re s > 0`, `0` elsewhere. -/
noncomputable def BsumT (s : ℂ) : ℂ :=
  open Classical in if h : 0 < s.re then Bsum s h else 0

/-- ORACLE: spectral-theory/CZetaRegular6.v : BfnT. `1 + BsumT`. -/
noncomputable def BfnT (s : ℂ) : ℂ := 1 + BsumT s

/-- On `Re s > 0`, `BfnT` is wave 4's `CZetaRegular.Breg`. -/
theorem BfnT_eq_Breg (s : ℂ) (hs : 0 < s.re) : BfnT s = Breg s := by
  rw [BfnT, BsumT, dif_pos hs, Bsum_eq, Breg]

/-- Off `Re s > 0`, `BfnT s = 1` (a convention). -/
theorem BfnT_of_re_nonpos (s : ℂ) (hs : ¬ 0 < s.re) : BfnT s = 1 := by
  rw [BfnT, BsumT, dif_neg hs, add_zero]

/-- ORACLE: spectral-theory/CZetaRegular6.v : BfnT_at1. -/
theorem BfnT_at1 : BfnT 1 = 1 := by
  rw [BfnT_eq_Breg 1 (by simp)]; simp [Breg]

/-- ORACLE: spectral-theory/CZetaRegular6.v : BfnT_eq. Off the pole `BfnT s = (s − 1)·zF s`. -/
theorem BfnT_eq (s : ℂ) (H : 0 < s.re) (Hne : 1 - s ≠ 0) : BfnT s = (s - 1) * zF s := by
  have hs1 : s ≠ 1 := fun h => Hne (by rw [h]; ring)
  rw [zF_eq_zetaCont ⟨H, Hne⟩, BfnT_eq_Breg s H, ← Bfn_eq_Breg s H, Bfn_eq s H hs1]

/-- `BfnT s = (s − 1)·ζ(s)` with ζ the repository's `TDLean.Zeta.zetaCont`, `Re s > 0`,
`s ≠ 1`. -/
theorem BfnT_eq_zetaCont (s : ℂ) (H : 0 < s.re) (hs1 : s ≠ 1) :
    BfnT s = (s - 1) * TDLean.Zeta.zetaCont s := by
  rw [BfnT_eq_Breg s H, ← Bfn_eq_Breg s H, Bfn_eq s H hs1]

/-! ## Holomorphy -/

/-- `{s | 0 < Re s}` is a neighbourhood of each of its points. -/
theorem re_pos_mem_nhds {z : ℂ} (hz : 0 < z.re) : {s : ℂ | 0 < s.re} ∈ 𝓝 z :=
  (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hz

/-- `BfnT` has the derivative of `Breg` at every point of `Re s > 0`. -/
theorem BfnT_hasDerivAt_Breg {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt BfnT (deriv Breg z) z :=
  (differentiableAt_Breg hz).hasDerivAt.congr_of_eventuallyEq
    (by filter_upwards [re_pos_mem_nhds hz] with s hs using BfnT_eq_Breg s hs)

/-- ORACLE: spectral-theory/CZetaRegular6.v : BfnT_deriv1.
At the pole, `BfnT` has derivative `ellsum` (= γ). -/
theorem BfnT_deriv1 : HasDerivAt BfnT ((ellsum : ℝ) : ℂ) 1 := by
  rw [ellsum_eq_eulerMascheroniConstant]
  exact ZetaResidue.hasDerivAt_Breg_one.congr_of_eventuallyEq
    (by filter_upwards [re_pos_mem_nhds (z := 1) (by simp)] with s hs using BfnT_eq_Breg s hs)

/-- ORACLE: spectral-theory/CZetaRegular6.v : is_Cderiv_congr_local.
Functions agreeing on a ball around `z` have the same derivative at `z`. -/
theorem is_Cderiv_congr_local (F G : ℂ → ℂ) (z d : ℂ) (r : ℝ) (hr : 0 < r)
    (hagree : ∀ w, ‖w - z‖ < r → F w = G w) (HG : HasDerivAt G d z) : HasDerivAt F d z :=
  HG.congr_of_eventuallyEq (by
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact hagree w (by rwa [Metric.mem_ball, dist_eq_norm] at hw))

/-- ORACLE: spectral-theory/CZetaRegular6.v : BfnT_holo_off1. -/
theorem BfnT_holo_off1 (z : ℂ) (hz : 0 < z.re) (hne : 1 - z ≠ 0) :
    ∃ d, HasDerivAt BfnT d z := by
  have hz1 : z ≠ 1 := fun h => hne (by rw [h]; ring)
  have hr : 0 < min (z.re / 2) ‖z - 1‖ := lt_min (by linarith) (norm_pos_iff.2 (sub_ne_zero.2 hz1))
  refine ⟨_, is_Cderiv_congr_local BfnT (fun w => (w - 1) * zF w) z _ _ hr (fun w hw => ?_)
    (((hasDerivAt_id z).sub_const 1).mul (zF_hasDerivAt ⟨hz, hne⟩))⟩
  have hw1 : ‖w - z‖ < z.re / 2 := hw.trans_le (min_le_left _ _)
  have hw2 : ‖w - z‖ < ‖z - 1‖ := hw.trans_le (min_le_right _ _)
  have hre : 0 < w.re := by
    have := abs_re_le_norm (w - z); rw [sub_re] at this
    linarith [neg_abs_le (w.re - z.re)]
  have hwne : 1 - w ≠ 0 := by
    intro h
    have hw' : w = 1 := by linear_combination -h
    rw [hw', norm_sub_rev] at hw2; exact lt_irrefl _ hw2
  exact BfnT_eq w hre hwne

/-- ORACLE: spectral-theory/CZetaRegular6.v : BfnT_holo.
`BfnT` is complex-differentiable at every point of `Re s > 0`, including `s = 1`. -/
theorem BfnT_holo (z : ℂ) (hz : 0 < z.re) : ∃ d, HasDerivAt BfnT d z := by
  by_cases h : 1 - z = 0
  · have hz1 : z = 1 := by linear_combination -h
    exact ⟨_, hz1 ▸ BfnT_deriv1⟩
  · exact BfnT_holo_off1 z hz h

/-- `BfnT_holo` in mathlib's form. -/
theorem BfnT_differentiableOn : DifferentiableOn ℂ BfnT {s : ℂ | 0 < s.re} :=
  fun _ hz => (BfnT_hasDerivAt_Breg hz).differentiableAt.differentiableWithinAt

/-- `deriv BfnT 1 = γ`. -/
theorem deriv_BfnT_one : deriv BfnT 1 = (Real.eulerMascheroniConstant : ℂ) := by
  rw [BfnT_deriv1.deriv, ellsum_eq_eulerMascheroniConstant]

end TDLean.Spectral.CZetaRegular6
