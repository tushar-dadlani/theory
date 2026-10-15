/-
  TDLean.Spectral.CTruncKernel

  ORACLE: spectral-theory/CTruncKernel.v

  WHAT THE ROCQ FILE PROVES. Zagier's kernel `K_R(z) = 1/z + z/R²` (`CNewmanKernel`) on the
  truncated contour (arc `|z| = R`, `arg z ∈ [−α, α]`, then the chord back, `π/2 < α < π`):
  for `F` ε–δ continuous everywhere and holomorphic on an open convex `U ∋ 0` carrying the
  contour,
    `∫_arc F·K_R dz + ∫_chord F·K_R dz = F(0)·2πi`   (`trunc_kernel_dom`).
  The `1/z` half is `CTruncCauchyDom.trunc_cauchy_dom`; the `z/R²` half `Klin` is holomorphic
  on `U` (`Klin_holo`, `Klin_CcontC`) and its loop integral vanishes. Helpers `Ccont_congr`,
  `CcontC_mul`, `CcontC_id`. All 6 Rocq results and the definition `Klin` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `pathint`, `arc`, `seg` are `CPathIntegral`'s; `Convex`,
  `Open` are `CPrimConv`'s (= `Convex ℝ`, `IsOpen`); `newman_kernel` is `CNewmanKernel`'s
  (= `TDLean.Newman.newmanKernel`). Lean's `pathint` takes no continuity witness, so the Rocq
  witnesses `HfaK`, `HfcK` of `trunc_kernel_dom` are dropped (they are provable anyway).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `pathint_trunc_eq_truncContour`: the Rocq arc-plus-chord sum is
    `TDLean.Newman.truncContour g R α` for any `g` continuous along both pieces.
  * `truncContour_mul_newmanKernel`: the unconditional form
    `truncContour (F · newmanKernel R) R α = 2πi F(0)` for `F` differentiable on an open
    star-shaped `U ∋ 0` containing the contour (no global continuity, no convexity);
    `trunc_kernel_dom` is derived from it.

  FINDINGS. All true as stated, nothing vacuous. `Fptc` (continuity on all of `ℂ`) is an
  artifact of the Rocq `CcontC` interface; convexity can be weakened to star-shapedness about
  `0`; `α = π` is also allowed. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CNewmanKernel
import TDLean.Spectral.CTruncCauchy
import TDLean.Spectral.CTruncCauchyDom
import TDLean.Spectral.CTruncWind
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.PerronRemovable
import TDLean.Newman.TruncCauchy
import TDLean.Newman.Split

namespace TDLean.Spectral.CTruncKernel

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CPrimConv TDLean.Spectral.CNewmanKernel

/-! ## Two closure lemmas -/

/-- ORACLE: spectral-theory/CTruncKernel.v : Ccont_congr. -/
theorem Ccont_congr (f g : ℝ → ℂ) (Heq : ∀ u, f u = g u) (Hf : Ccont f) : Ccont g := by
  rwa [← funext Heq]

/-- ORACLE: spectral-theory/CTruncKernel.v : CcontC_mul. -/
theorem CcontC_mul (f g : ℂ → ℂ) (Hf : CcontC f) (Hg : CcontC g) :
    CcontC fun z => f z * g z := fun h Hh =>
  (Ccont_iff _).2 (((Ccont_iff _).1 (Hf h Hh)).mul ((Ccont_iff _).1 (Hg h Hh)))

/-- ORACLE: spectral-theory/CTruncKernel.v : CcontC_id. -/
theorem CcontC_id : CcontC fun z : ℂ => z := fun _ Hh => Hh

/-! ## The holomorphic half of the kernel -/

/-- ORACLE: spectral-theory/CTruncKernel.v : Klin. `F(z) · z/(R R)`. -/
noncomputable def Klin (Rr : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := F z * (z * ((Rr * Rr)⁻¹ : ℝ))

/-- ORACLE: spectral-theory/CTruncKernel.v : Klin_CcontC. -/
theorem Klin_CcontC (Rr : ℝ) (F : ℂ → ℂ) (HFc : CcontC F) : CcontC (Klin Rr F) :=
  CcontC_mul _ _ HFc (CcontC_mul _ _ CcontC_id (CcontC_of_continuous continuous_const))

/-- ORACLE: spectral-theory/CTruncKernel.v : Klin_holo. -/
theorem Klin_holo (Rr : ℝ) (F : ℂ → ℂ) (U : ℂ → Prop)
    (Fholo : ∀ z, U z → ∃ d, HasDerivAt F d z) (z : ℂ) (HUz : U z) :
    ∃ d, HasDerivAt (Klin Rr F) d z := by
  obtain ⟨d, hd⟩ := Fholo z HUz
  exact ⟨_, hd.mul ((hasDerivAt_id z).mul_const _)⟩

/-! ## Beyond Rocq: the unconditional contour identity -/

/-- The Rocq arc-plus-chord sum is `TDLean.Newman.truncContour`. -/
theorem pathint_trunc_eq_truncContour (g : ℂ → ℂ) (Rr alpha : ℝ)
    (hA : Continuous fun u => g (arc Rr u) * arc' Rr u)
    (hC : Continuous fun u => g (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
      ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ u)) :
    pathint (arc Rr) (arc' Rr) g (-alpha) alpha
      + pathint (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                    ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩)
          (seg' ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩) g 0 1
      = TDLean.Newman.truncContour g Rr alpha := by
  rw [pathint_arc_eq_arcIntegral Rr alpha g hA, TDLean.Newman.truncContour,
    CTruncWind.arcTop_eq, CTruncWind.arcBot_eq, ← seg_int_eq_chordIntegral hC]
  rfl

/-- **Zagier's kernel on the truncated contour, unconditionally**: for `F` differentiable on
an open star-shaped `U ∋ 0` containing the contour,
`∮_C F(z) (1/z + z/R²) dz = 2πi F(0)`. -/
theorem truncContour_mul_newmanKernel {F : ℂ → ℂ} {U : Set ℂ} {R α : ℝ} (hR : 0 < R)
    (hα : Real.pi / 2 < α) (hα2 : α ≤ Real.pi) (hU : IsOpen U)
    (hstar : TDLean.Newman.StarAboutZero U) (h0 : (0 : ℂ) ∈ U) (hF : DifferentiableOn ℂ F U)
    (hsub : TDLean.Newman.contourSet R α ⊆ U) :
    TDLean.Newman.truncContour (fun z => F z * TDLean.Newman.newmanKernel R z) R α
      = 2 * Real.pi * I * F 0 := by
  have hzero := TDLean.Newman.zero_not_mem_contourSet hR hα hα2
  have hne : ∀ z ∈ TDLean.Newman.contourSet R α, z ≠ 0 := fun z hz h => hzero (h ▸ hz)
  have hsplit : (fun z => F z * TDLean.Newman.newmanKernel R z)
      = fun z => F z / z + F z * z / ((R ^ 2 : ℝ) : ℂ) := by
    funext z; simp only [TDLean.Newman.newmanKernel]; ring
  have hlin : DifferentiableOn ℂ (fun z => F z * z / ((R ^ 2 : ℝ) : ℂ)) U :=
    (hF.mul differentiableOn_id).div_const _
  have h1 : ContinuousOn (fun z => F z / z) (TDLean.Newman.contourSet R α) :=
    (hF.continuousOn.mono hsub).div continuousOn_id hne
  rw [hsplit, TDLean.Newman.truncContour_add h1 (hlin.continuousOn.mono hsub),
    TDLean.Newman.trunc_cauchy hR hα hα2 hU hstar h0 hF hsub hzero,
    TDLean.Newman.truncContour_eq_zero_of_starAboutZero hU hstar hlin hsub, add_zero]

/-- A Rocq-convex `U ∋ 0` is star-shaped about `0`. -/
theorem starAboutZero_of_convex {U : ℂ → Prop} (HUc : Convex U) (HU0 : U 0) :
    TDLean.Newman.StarAboutZero {z | U z} := by
  intro z hz t ht
  have := HUc 0 z HU0 hz t ⟨ht.1, ht.2⟩
  simpa [seg] using this

/-! ## The Rocq contour identity -/

/-- ORACLE: spectral-theory/CTruncKernel.v : trunc_kernel_dom.
`∫_arc F·K_R + ∫_chord F·K_R = F(0)·2πi` for `F` continuous and holomorphic on the open
convex `U ∋ 0` carrying the contour. (Rocq witnesses `HfaK`, `HfcK` dropped.) -/
theorem trunc_kernel_dom (Rr alpha : ℝ) (HR : 0 < Rr)
    (Halpha : Real.pi / 2 < alpha ∧ alpha < Real.pi) (U : ℂ → Prop) (HUc : Convex U)
    (HUo : Open U) (HU0 : U 0) (HarcU : ∀ s, -alpha ≤ s ∧ s ≤ alpha → U (arc Rr s))
    (HchordU : ∀ s, 0 ≤ s ∧ s ≤ 1 → U (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
      ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s))
    (F : ℂ → ℂ)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (Fholo : ∀ z, U z → ∃ d, HasDerivAt F d z) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * newman_kernel Rr z) (-alpha) alpha
      + pathint (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                    ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩)
          (seg' ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩)
          (fun z => F z * newman_kernel Rr z) 0 1
      = F 0 * ⟨0, 2 * Real.pi⟩ := by
  have hFc : Continuous F := Metric.continuous_iff.2 fun z eps heps => by
    obtain ⟨del, hdel, h⟩ := Fptc z eps heps
    exact ⟨del, hdel, fun z' hz' => by rw [dist_eq_norm] at hz' ⊢; exact h z' hz'⟩
  have hcos := CTruncWind.cos_neg_on_quad2 alpha Halpha
  have Harc_ne : ∀ s, arc Rr s ≠ 0 := fun s h => by
    have := Cmod_arc Rr s HR.le
    rw [← arc_eq_circleMap, h, norm_zero] at this; linarith
  have Hchord_ne : ∀ s, seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
      ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s ≠ 0 := fun s h => by
    have := congrArg re h
    simp only [seg, add_re, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, zero_re] at this
    have : Rr * Real.cos alpha = 0 := by linarith
    exact (mul_ne_zero HR.ne' hcos.ne) this
  have hK : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ s, γ s ≠ 0) →
      Continuous fun u => F (γ u) * newman_kernel Rr (γ u) := fun hγ hγ0 =>
    (hFc.comp hγ).mul ((hγ.inv₀ hγ0).add (hγ.mul continuous_const))
  have harc : Continuous (arc Rr) := by rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr
  have harc' : Continuous (arc' Rr) := by rw [arc'_eq_deriv_circleMap]; exact Ccont_arc' Rr
  rw [pathint_trunc_eq_truncContour _ Rr alpha ((hK harc Harc_ne).mul harc')
    (hK (Ccont_seg _ _) Hchord_ne)]
  have hKe : (fun z => F z * newman_kernel Rr z)
      = fun z => F z * TDLean.Newman.newmanKernel Rr z := by
    funext z; rw [newman_kernel_eq]
  have hUo : IsOpen {z | U z} := (Open_iff {z | U z}).1 HUo
  have hF : DifferentiableOn ℂ F {z | U z} := fun z hz => by
    obtain ⟨d, hd⟩ := Fholo z hz
    exact hd.differentiableAt.differentiableWithinAt
  have hsub : TDLean.Newman.contourSet Rr alpha ⊆ {z | U z} := by
    rintro _ (⟨θ, hθ, rfl⟩ | ⟨t, ht, rfl⟩)
    · rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have := HarcU θ ⟨hθ.1, hθ.2⟩
      rwa [arc_eq_circleMap] at this
    · rw [uIcc_of_le zero_le_one] at ht
      have := HchordU t ⟨ht.1, ht.2⟩
      rwa [CTruncWind.arcTop_eq, CTruncWind.arcBot_eq, ← seg_eq_chord]
  rw [hKe, truncContour_mul_newmanKernel HR Halpha.1 Halpha.2.le hUo
    (starAboutZero_of_convex HUc HU0) HU0 hF hsub]
  apply Complex.ext <;> simp <;> ring

end TDLean.Spectral.CTruncKernel
