/-
  TDLean.Spectral.BfnUniform

  ORACLE: spectral-theory/BfnUniform.v

  WHAT THE ROCQ FILE PROVES. For `Rb > 0`:
  * **`BfnT_ne0_unif`**: one `δ > 0` with `BfnT s ≠ 0` whenever `|Re s − 1| < δ` and
    `|Im s| ≤ Rb` (`BfnT s = (s − 1) ζ(s)` off the pole, `CZetaRegular6.BfnT_eq`);
  * **`gext_holo_strip`**: one `δ > 0` such that Newman's `gext` is holomorphic at every `z`
    with `|Re z| < δ`, `|Im z| ≤ Rb`.
  Method (Rocq): a "good box radius" `deln t` at each height `t` (the sup of the radii `z ≤ 1`
  with `BfnT ≠ 0` on the box of half-width `z` around `1 + it`), the discs of radius `deln/2`
  cover `[−Rb, Rb]`, and a finite subcover (`compact_P3`) gives the uniform `δ`. Helpers
  `Nbox_bound`, `Nbox_ne`, `deln_lub`, `deln_pos`, `halfdeln_pos`, `Nbox_down`, `Nbox_half`,
  `nfam_cond`, `nffam_cover_open`. All 11 Rocq results and the definitions `Nbox`, `deln`,
  `posdeln`, `nfam`, `nffam` are ported with their names.

  TRANSCRIPTION. `bound E` is `BddAbove E`; `is_lub` is `IsLUB`; `completeness` is `sSup`;
  `posreal` is `{r : ℝ // 0 < r}`; `disc x δ y` is `|y − x| < δ`; a Rocq `family` is an
  indexed family of sets with a domain predicate, here `nffam : ℝ → Set ℝ` (members
  `nfam ts`); `covering_open_set` is "every `t ∈ [−Rb, Rb]` lies in some member, and every
  member is open". `BfnT_ne0_unif` is proved by mathlib compactness
  (`IsCompact.exists_thickening_subset_open`) rather than by `deln`; the `deln` lemmas are
  ported separately and are all true.

  BEYOND ROCQ. `BfnT_ne0_thickening`: for EVERY compact `K ⊆ {Re s ≥ 1}` there is `δ > 0` with
  `BfnT ≠ 0` (and `Re > 0`) on the `δ`-thickening of `K`. `zF_ne0_unif`: the zero-free box
  for ζ itself: `ζ(s) ≠ 0` for `s ≠ 1`, `|Re s − 1| < δ`, `|Im s| ≤ Rb` (`zF` the repository's
  ζ); `zetaPoleFactor_ne0_unif`: the same for `TDLean.Zeta.zetaPoleFactor` (`= BfnT` on
  `Re s > 0`, `NewmanGExt.BfnT_eq_zetaPoleFactor`). `gext_holo_strip_gNewman`: on that strip
  `gext = TDLean.PNT.gNewman` and both are differentiable.

  FINDINGS. All true as stated, none vacuous. The hypothesis `0 < Rb` is not needed (for
  `Rb < 0` the conclusions are empty); Lean keeps it in the Rocq-named results. This is a
  qualitative zero-free region on compact pieces of `Re s = 1` (no explicit `δ(T)`), which
  is all Newman's contour needs.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanGExt
import Mathlib.Topology.MetricSpace.Thickening

namespace TDLean.Spectral.BfnUniform

open Complex Set Metric Filter Topology
open TDLean.Spectral.CZetaRegular6 (BfnT BfnT_holo)
open TDLean.Spectral.NewmanGExt (gext gext_holo BfnT_ne0_re_ge1)
open TDLean.Spectral.ZetaFn (zF)

/-! ## A. good box radii -/

/-- ORACLE (definition): spectral-theory/BfnUniform.v : Nbox.
`z ∈ (0, 1]` and `BfnT ≠ 0` on the open box of half-width `z` around `1 + it`. -/
def Nbox (t z : ℝ) : Prop :=
  (0 < z ∧ z ≤ 1) ∧ ∀ s : ℂ, |s.im - t| < z → |s.re - 1| < z → BfnT s ≠ 0

/-- ORACLE: spectral-theory/BfnUniform.v : Nbox_bound. -/
theorem Nbox_bound (t : ℝ) : BddAbove {z | Nbox t z} :=
  ⟨1, fun _ hz => hz.1.2⟩

/-- ORACLE: spectral-theory/BfnUniform.v : Nbox_ne. Some good radius exists at every height. -/
theorem Nbox_ne (t : ℝ) : ∃ z, Nbox t z := by
  have hre : (0 : ℝ) < (⟨1, t⟩ : ℂ).re := by simp
  have hne : BfnT ⟨1, t⟩ ≠ 0 := BfnT_ne0_re_ge1 _ (by simp)
  obtain ⟨d, hd⟩ := BfnT_holo _ hre
  obtain ⟨del, hdel, hnb⟩ := CHoloCalculus.Cderiv_nonzero_nbhd hd hne
  refine ⟨min (del / 2) 1, ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, fun s him hre' => ?_⟩
  have hm := min_le_left (del / 2) 1
  have e : s = (⟨1, t⟩ : ℂ) + (s - ⟨1, t⟩) := by ring
  rw [e]
  refine hnb _ ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
  simp only [sub_re, sub_im]
  linarith

/-- ORACLE (definition): spectral-theory/BfnUniform.v : deln. The sup of the good radii. -/
noncomputable def deln (t : ℝ) : ℝ := sSup {z | Nbox t z}

/-- ORACLE: spectral-theory/BfnUniform.v : deln_lub. -/
theorem deln_lub (t : ℝ) : IsLUB {z | Nbox t z} (deln t) :=
  isLUB_csSup (Nbox_ne t) (Nbox_bound t)

/-- ORACLE: spectral-theory/BfnUniform.v : deln_pos. -/
theorem deln_pos (t : ℝ) : 0 < deln t := by
  obtain ⟨z, hz⟩ := Nbox_ne t
  exact hz.1.1.trans_le ((deln_lub t).1 hz)

/-- ORACLE: spectral-theory/BfnUniform.v : halfdeln_pos. -/
theorem halfdeln_pos (t : ℝ) : 0 < deln t / 2 := by linarith [deln_pos t]

/-- ORACLE (definition): spectral-theory/BfnUniform.v : posdeln. `deln t / 2` as a posreal. -/
noncomputable def posdeln (t : ℝ) : {r : ℝ // 0 < r} := ⟨deln t / 2, halfdeln_pos t⟩

/-- ORACLE: spectral-theory/BfnUniform.v : Nbox_down. -/
theorem Nbox_down (t z z' : ℝ) (h : Nbox t z) (h1 : 0 < z') (h2 : z' ≤ z) : Nbox t z' :=
  ⟨⟨h1, h2.trans h.1.2⟩, fun s him hre => h.2 s (him.trans_le h2) (hre.trans_le h2)⟩

/-- ORACLE: spectral-theory/BfnUniform.v : Nbox_half. Half the sup is a good radius. -/
theorem Nbox_half (t : ℝ) : Nbox t (deln t / 2) := by
  have hpos := deln_pos t
  obtain ⟨z, hz, hlt⟩ := (lt_isLUB_iff (deln_lub t)).1 (show deln t / 2 < deln t by linarith)
  exact Nbox_down t z _ hz (halfdeln_pos t) hlt.le

/-! ## B. the open cover of `[−Rb, Rb]` -/

section Uniform

variable (Rb : ℝ)

/-- ORACLE (definition): spectral-theory/BfnUniform.v : nfam.
`ts ∈ [−Rb, Rb]` and `t` in the disc of radius `deln ts / 2` around `ts`. -/
def nfam (ts t : ℝ) : Prop := (-Rb ≤ ts ∧ ts ≤ Rb) ∧ |t - ts| < (posdeln ts).1

/-- ORACLE: spectral-theory/BfnUniform.v : nfam_cond. -/
theorem nfam_cond (ts : ℝ) (h : ∃ t, nfam Rb ts t) : -Rb ≤ ts ∧ ts ≤ Rb := by
  obtain ⟨_, h⟩ := h; exact h.1

/-- ORACLE (definition): spectral-theory/BfnUniform.v : nffam.
The family `ts ↦ {t | nfam Rb ts t}` (Rocq's domain predicate is `ts ∈ [−Rb, Rb]`). -/
def nffam (ts : ℝ) : Set ℝ := {t | nfam Rb ts t}

/-- ORACLE: spectral-theory/BfnUniform.v : nffam_cover_open.
`nffam` covers `[−Rb, Rb]` and each member is open. -/
theorem nffam_cover_open :
    (∀ t, -Rb ≤ t ∧ t ≤ Rb → ∃ ts, t ∈ nffam Rb ts) ∧ ∀ ts, IsOpen (nffam Rb ts) := by
  refine ⟨fun t ht => ⟨t, ht, by simpa [posdeln] using halfdeln_pos t⟩, fun ts => ?_⟩
  by_cases hin : -Rb ≤ ts ∧ ts ≤ Rb
  · have : nffam Rb ts = ball ts (deln ts / 2) := by
      ext t; simp [nffam, nfam, hin, posdeln, Real.dist_eq]
    rw [this]; exact isOpen_ball
  · have : nffam Rb ts = ∅ := by
      ext t; simp only [nffam, nfam, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => hin h.1
    rw [this]; exact isOpen_empty

end Uniform

/-! ## C. the uniform `δ` -/

/-- The open set where `Re s > 0` and `BfnT s ≠ 0`. -/
theorem isOpen_BfnT_ne : IsOpen {s : ℂ | 0 < s.re ∧ BfnT s ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  obtain ⟨d, hd⟩ := BfnT_holo s hs.1
  filter_upwards [CZetaRegular6.re_pos_mem_nhds hs.1,
    hd.continuousAt.eventually_ne hs.2] with w h1 h2 using ⟨h1, h2⟩

/-- **Beyond Rocq.** For every compact `K ⊆ {Re s ≥ 1}` some `δ`-thickening of `K` lies in
`{Re s > 0, BfnT s ≠ 0}`. -/
theorem BfnT_ne0_thickening {K : Set ℂ} (hK : IsCompact K) (h1 : ∀ s ∈ K, 1 ≤ s.re) :
    ∃ del, 0 < del ∧ thickening del K ⊆ {s : ℂ | 0 < s.re ∧ BfnT s ≠ 0} :=
  hK.exists_thickening_subset_open isOpen_BfnT_ne fun s hs =>
    ⟨by linarith [h1 s hs], BfnT_ne0_re_ge1 s (h1 s hs)⟩

/-- The segment `{1 + it : |t| ≤ Rb}` is compact. -/
theorem isCompact_seg (Rb : ℝ) : IsCompact ((fun t : ℝ => (⟨1, t⟩ : ℂ)) '' Icc (-Rb) Rb) :=
  isCompact_Icc.image (by
    have e : (fun t : ℝ => (⟨1, t⟩ : ℂ)) = fun t : ℝ => 1 + (t : ℂ) * I := by
      funext t; apply Complex.ext <;> simp
    rw [e]; fun_prop)

/-- ORACLE: spectral-theory/BfnUniform.v : BfnT_ne0_unif.
**One `δ > 0` with `BfnT s ≠ 0` on `|Re s − 1| < δ`, `|Im s| ≤ Rb`.** -/
theorem BfnT_ne0_unif (Rb : ℝ) (_HRb : 0 < Rb) : ∃ del, 0 < del ∧
    ∀ s : ℂ, |s.re - 1| < del → |s.im| ≤ Rb → BfnT s ≠ 0 := by
  obtain ⟨del, hdel, H⟩ := BfnT_ne0_thickening (isCompact_seg Rb)
    (by rintro _ ⟨t, -, rfl⟩; simp)
  refine ⟨del, hdel, fun s hre him => (H ?_).2⟩
  refine mem_thickening_iff.2 ⟨⟨1, s.im⟩, ⟨s.im, abs_le.1 him, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have e : s - ⟨1, s.im⟩ = ((s.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact hre

/-- **Beyond Rocq: a zero-free box for ζ.** One `δ > 0` with `ζ(s) ≠ 0` (the repository's `zF`)
for every `s ≠ 1` with `|Re s − 1| < δ`, `|Im s| ≤ Rb`. -/
theorem zF_ne0_unif (Rb : ℝ) (HRb : 0 < Rb) : ∃ del, 0 < del ∧
    ∀ s : ℂ, s ≠ 1 → |s.re - 1| < del → |s.im| ≤ Rb → zF s ≠ 0 := by
  obtain ⟨del, hdel, H⟩ := BfnT_ne0_unif Rb HRb
  refine ⟨min del 1, lt_min hdel one_pos, fun s hs1 hre him hz => ?_⟩
  have hpos : 0 < s.re := by
    have := (abs_lt.1 (hre.trans_le (min_le_right _ _))).1; linarith
  have hne : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  exact H s (hre.trans_le (min_le_left _ _)) him
    (by rw [CZetaRegular6.BfnT_eq s hpos hne, hz, mul_zero])

/-- **Beyond Rocq.** The same box for `TDLean.Zeta.zetaPoleFactor` (`= (s − 1) ζ(s)`). -/
theorem zetaPoleFactor_ne0_unif (Rb : ℝ) (HRb : 0 < Rb) : ∃ del, 0 < del ∧
    ∀ s : ℂ, |s.re - 1| < del → |s.im| ≤ Rb → TDLean.Zeta.zetaPoleFactor s ≠ 0 := by
  obtain ⟨del, hdel, H⟩ := BfnT_ne0_unif Rb HRb
  refine ⟨min del 1, lt_min hdel one_pos, fun s hre him => ?_⟩
  have hpos : 0 < s.re := by
    have := (abs_lt.1 (hre.trans_le (min_le_right _ _))).1; linarith
  rw [← NewmanGExt.BfnT_eq_zetaPoleFactor s hpos]
  exact H s (hre.trans_le (min_le_left _ _)) him

/-- ORACLE: spectral-theory/BfnUniform.v : gext_holo_strip.
**`gext` is holomorphic on `|Re z| < δ`, `|Im z| ≤ Rb`** for one `δ > 0`. -/
theorem gext_holo_strip (Rb : ℝ) (HRb : 0 < Rb) : ∃ del, 0 < del ∧
    ∀ z : ℂ, |z.re| < del → |z.im| ≤ Rb → ∃ d, HasDerivAt gext d z := by
  obtain ⟨del, hdel, Hne⟩ := BfnT_ne0_unif Rb HRb
  refine ⟨min del 1, lt_min hdel one_pos, fun z hre him => ?_⟩
  have h1 := hre.trans_le (min_le_right _ _)
  have h2 := hre.trans_le (min_le_left _ _)
  refine gext_holo z (by simp; linarith [(abs_lt.1 h1).1]) (Hne _ ?_ (by simpa using him))
  simpa using h2

/-- **Beyond Rocq.** On the strip of `gext_holo_strip`, `gext` is Newman's `g` of the complete
PNT proof (`TDLean.PNT.gNewman`), differentiable there. -/
theorem gext_holo_strip_gNewman (Rb : ℝ) (HRb : 0 < Rb) : ∃ del, 0 < del ∧
    ∀ z : ℂ, |z.re| < del → |z.im| ≤ Rb →
      gext z = TDLean.PNT.gNewman z ∧ DifferentiableAt ℂ gext z := by
  obtain ⟨del, hdel, H⟩ := gext_holo_strip Rb HRb
  refine ⟨min del 1, lt_min hdel one_pos, fun z hre him => ⟨?_, ?_⟩⟩
  · refine NewmanGExt.gext_eq_gNewman z ?_
    have := (abs_lt.1 (hre.trans_le (min_le_right _ _))).1
    simp; linarith
  · obtain ⟨d, hd⟩ := H z (hre.trans_le (min_le_left _ _)) him
    exact hd.differentiableAt

end TDLean.Spectral.BfnUniform
