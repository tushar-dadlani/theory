/-
  TDLean.Spectral.PerronKernel

  ORACLE: spectral-theory/PerronKernel.v

  WHAT THE ROCQ FILE PROVES. The Perron kernel `y^s/s` (Rocq: `Cmul (Cpw y s) (Cinv s)`,
  here `PerronPower.Kperron y s`) integrated around the rectangle
  `c − iT → c + iT → −U + iT → −U − iT → c − iT` (`c, U, T > 0`) gives `2πi`
  (`perron_rect_residue`): on each edge (which avoids `0`, `seg_ne0_v`, `seg_ne0_h`) the kernel
  splits as `phi_ext y s + 1/s` (`edge_split`), the `phi_ext` loop vanishes
  (`PerronRemovable.phi_ext_rect_loop`) and the `1/s` loop is `2πi` (`RectWinding.rect_winding`).
  Helpers: `continuity_pt_ext`, `Cnorm2_ne0`, `Ccont_Cnorm2_comp`, `Ccont_Cinv_comp` (`1/g` is
  continuous along a path `g` avoiding `0`). All 8 Rocq results are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cpw` is `CexpFull.Cpw`, `Cinv` is `⁻¹`, `Cnorm2` is
  `Complex.normSq`, `continuity_pt` is `CoqReals.continuity_pt`, `Ccont` is `CIntegral2.Ccont`,
  `pathint`, `seg`, `seg'` are `CPathIntegral`'s (no witness argument; the Rocq continuity
  witnesses become hypotheses), `mkC a b` is `⟨a, b⟩`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `perron_rect_boundary`: for `y > 0`, the boundary integral of `(y : ℂ) ^ s / s` over the
    rectangle `[−U, c] × [−T, T]`, in the form of mathlib's
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, is `2πi`.
  * `perron_rect_eq_circleIntegral`: the rectangle integral equals
    `∮ z in C(0, R), (y : ℂ) ^ z / z` for every `R > 0` (`y > 0`).
  * `Ccont_Cinv_comp_iff`: the Rocq continuity predicate is `Continuous`, so
    `Ccont_Cinv_comp` is `Continuous.inv₀`.

  FINDINGS. All true as stated, none vacuous. The four continuity witnesses of
  `perron_rect_residue` and the three of `edge_split` are unnecessary (they always hold when
  the segment avoids `0`): `perron_rect_residue_all`, `edge_split_all`. The hypothesis
  `0 < y` is also unnecessary for the transcribed statement (Rocq's `ln y = 0` for `y ≤ 0`, so
  `Cpw y ≡ 1` and the kernel is `1/s`; `perron_rect_residue_all` holds for every real `y`);
  it matters only for reading `Cpw y s` as `(y : ℂ) ^ s`. `0 < c, U, T` is needed (the pole
  must be inside). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.RectWinding
import TDLean.Spectral.PerronRemovable

namespace TDLean.Spectral.PerronKernel

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.PerronPower
  TDLean.Spectral.PerronRemovable TDLean.Spectral.RectWinding

/-- ORACLE: spectral-theory/PerronKernel.v : continuity_pt_ext. -/
theorem continuity_pt_ext (f g : ℝ → ℝ) (t : ℝ) (Hfg : ∀ x, f x = g x)
    (Hf : continuity_pt f t) : continuity_pt g t := by
  have : f = g := funext Hfg
  exact this ▸ Hf

/-! ## `1/z` is continuous along any path that avoids `0` -/

/-- ORACLE: spectral-theory/PerronKernel.v : Cnorm2_ne0. -/
theorem Cnorm2_ne0 (c : ℂ) (Hc : c ≠ 0) : normSq c ≠ 0 := normSq_eq_zero.not.2 Hc

/-- ORACLE: spectral-theory/PerronKernel.v : Ccont_Cnorm2_comp. -/
theorem Ccont_Cnorm2_comp (g : ℝ → ℂ) (Hg : Ccont g) (x : ℝ) :
    continuity_pt (fun u => normSq (g u)) x :=
  (continuity_pt_iff _ _).2
    (Complex.continuous_normSq.comp ((Ccont_iff g).1 Hg)).continuousAt

/-- ORACLE: spectral-theory/PerronKernel.v : Ccont_Cinv_comp.
`1/g` is continuous when `g` is and never vanishes. -/
theorem Ccont_Cinv_comp (g : ℝ → ℂ) (Hg : Ccont g) (Hg0 : ∀ u, g u ≠ 0) :
    Ccont fun u => (g u)⁻¹ :=
  (Ccont_iff _).2 (((Ccont_iff g).1 Hg).inv₀ Hg0)

/-- `Ccont_Cinv_comp` in mathlib's words: `Continuous.inv₀`. -/
theorem Ccont_Cinv_comp_iff (g : ℝ → ℂ) (Hg0 : ∀ u, g u ≠ 0) :
    Ccont (fun u => (g u)⁻¹) ↔ Ccont g := by
  rw [Ccont_iff, Ccont_iff]
  refine ⟨fun h => ?_, fun h => h.inv₀ Hg0⟩
  simpa using h.inv₀ fun u => inv_ne_zero (Hg0 u)

/-! ## The rectangle edges avoid `0` -/

/-- ORACLE: spectral-theory/PerronKernel.v : seg_ne0_v. -/
theorem seg_ne0_v (a p q u : ℝ) (Ha : a ≠ 0) : seg ⟨a, p⟩ ⟨a, q⟩ u ≠ 0 := vseg_ne a p q u Ha

/-- ORACLE: spectral-theory/PerronKernel.v : seg_ne0_h. -/
theorem seg_ne0_h (p q b u : ℝ) (Hb : b ≠ 0) : seg ⟨p, b⟩ ⟨q, b⟩ u ≠ 0 := hseg_ne p q b u Hb

/-! ## Per-edge split `∫ y^s/s = ∫ phi_ext + ∫ 1/s` -/

/-- The kernel integrand along a segment avoiding `0` is continuous. -/
theorem Ccont_Kperron_edge (y : ℝ) (P Q : ℂ) (H0 : ∀ u, seg P Q u ≠ 0) :
    Ccont fun u => Kperron y (seg P Q u) * seg' P Q u :=
  (Ccont_iff _).2 ((((differentiable_Cpw y).continuous.comp (Ccont_seg P Q)).mul
    ((Ccont_seg P Q).inv₀ H0)).mul (Ccont_seg' P Q))

/-- The `1/s` integrand along a segment avoiding `0` is continuous. -/
theorem Ccont_inv_edge (P Q : ℂ) (H0 : ∀ u, seg P Q u ≠ 0) :
    Ccont fun u => (seg P Q u)⁻¹ * seg' P Q u :=
  (Ccont_iff _).2 (((Ccont_seg P Q).inv₀ H0).mul (Ccont_seg' P Q))

/-- `edge_split` with no continuity witnesses (they always hold). -/
theorem edge_split_all (y : ℝ) (P Q : ℂ) (H0 : ∀ u, seg P Q u ≠ 0) :
    pathint (seg P Q) (seg' P Q) (Kperron y) 0 1
      = pathint (seg P Q) (seg' P Q) (phi_ext y) 0 1
        + pathint (seg P Q) (seg' P Q) (fun z => z⁻¹) 0 1 := by
  rw [pathint_eq (Ccont_Kperron_edge y P Q H0), pathint_eq (Ccont_edge y P Q),
    pathint_eq (Ccont_inv_edge P Q H0), ← intervalIntegral.integral_add
      (((Ccont_iff _).1 (Ccont_edge y P Q)).intervalIntegrable _ _)
      (((Ccont_iff _).1 (Ccont_inv_edge P Q H0)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Kperron_eq_phi_ext_add y _ (H0 u)]; ring

/-- ORACLE: spectral-theory/PerronKernel.v : edge_split.
`∫_{[P,Q]} y^s/s = ∫_{[P,Q]} phi_ext y + ∫_{[P,Q]} 1/s` when the segment avoids `0`.
(The three witnesses are unused: `edge_split_all`.) -/
theorem edge_split (y : ℝ) (P Q : ℂ) (H0 : ∀ u, seg P Q u ≠ 0)
    (_HfF : Ccont fun u => Cpw y (seg P Q u) * (seg P Q u)⁻¹ * seg' P Q u)
    (_Hfp : Ccont fun u => phi_ext y (seg P Q u) * seg' P Q u)
    (_Hfi : Ccont fun u => (seg P Q u)⁻¹ * seg' P Q u) :
    pathint (seg P Q) (seg' P Q) (fun z => Cpw y z * z⁻¹) 0 1
      = pathint (seg P Q) (seg' P Q) (phi_ext y) 0 1
        + pathint (seg P Q) (seg' P Q) (fun z => z⁻¹) 0 1 :=
  edge_split_all y P Q H0

/-! ## The Perron residue `∮_rect y^s/s = 2πi` -/

/-- `perron_rect_residue` for **every** real `y`, with no continuity witnesses. -/
theorem perron_rect_residue_all (y c Uu T : ℝ) (Hc : 0 < c) (HU : 0 < Uu) (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (Kperron y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (Kperron y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (Kperron y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (Kperron y) 0 1))
      = ⟨0, 2 * Real.pi⟩ := by
  rw [edge_split_all y _ _ fun u => seg_ne0_v c (-T) T u Hc.ne',
    edge_split_all y _ _ fun u => seg_ne0_h c (-Uu) T u HT.ne',
    edge_split_all y _ _ fun u => seg_ne0_v (-Uu) T (-T) u (by linarith),
    edge_split_all y _ _ fun u => seg_ne0_h (-Uu) c (-T) u (by linarith),
    ← rect_winding c Uu T Hc HU HT]
  have h := phi_ext_rect_loop_all y c Uu T
  linear_combination h

/-- ORACLE: spectral-theory/PerronKernel.v : perron_rect_residue.
**`∮_rect y^s/s = 2πi`** over `c − iT → c + iT → −U + iT → −U − iT → c − iT`, `c, U, T > 0`.
(`0 < y` and the four witnesses are unused: `perron_rect_residue_all`.) -/
theorem perron_rect_residue (y c Uu T : ℝ) (_Hy : 0 < y) (Hc : 0 < c) (HU : 0 < Uu)
    (HT : 0 < T)
    (_HfF1 : Ccont fun u => Cpw y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * (seg ⟨c, -T⟩ ⟨c, T⟩ u)⁻¹
      * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (_HfF2 : Ccont fun u => Cpw y (seg ⟨c, T⟩ ⟨-Uu, T⟩ u) * (seg ⟨c, T⟩ ⟨-Uu, T⟩ u)⁻¹
      * seg' ⟨c, T⟩ ⟨-Uu, T⟩ u)
    (_HfF3 : Ccont fun u => Cpw y (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u) * (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)⁻¹
      * seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)
    (_HfF4 : Ccont fun u => Cpw y (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u) * (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u)⁻¹
      * seg' ⟨-Uu, -T⟩ ⟨c, -T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (fun z => Cpw y z * z⁻¹) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩)
          (fun z => Cpw y z * z⁻¹) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩)
          (fun z => Cpw y z * z⁻¹) 0 1))
      = ⟨0, 2 * Real.pi⟩ :=
  perron_rect_residue_all y c Uu T Hc HU HT

/-! ## Mathlib forms -/

/-- For `y > 0`, the rectangle integral of `(y : ℂ) ^ z / z` equals the circle integral
`∮ z in C(0, R), (y : ℂ) ^ z / z` for every `R > 0` (both are `2πi`). -/
theorem perron_rect_eq_circleIntegral {y : ℝ} (hy : 0 < y) (c Uu T R : ℝ) (Hc : 0 < c)
    (HU : 0 < Uu) (HT : 0 < T) (HR : 0 < R) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (fun z => (y : ℂ) ^ z / z) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (fun z => (y : ℂ) ^ z / z) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩)
          (fun z => (y : ℂ) ^ z / z) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩)
          (fun z => (y : ℂ) ^ z / z) 0 1))
      = ∮ z in C(0, R), (y : ℂ) ^ z / z := by
  have hK : (fun z : ℂ => (y : ℂ) ^ z / z) = Kperron y :=
    funext fun z => (Kperron_eq_cpow hy z).symm
  rw [perron_residue_circleIntegral hy HR, hK, perron_rect_residue_all y c Uu T Hc HU HT]
  apply Complex.ext <;> simp

/-- **mathlib boundary form**: for `y > 0`, `c, U, T > 0`, the boundary integral of
`(y : ℂ) ^ s / s` over the rectangle with corners `z = −U − iT`, `w = c + iT`, in the form of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, is `2πi` (the pole at `0`). -/
theorem perron_rect_boundary {y : ℝ} (hy : 0 < y) (c U T : ℝ) (Hc : 0 < c) (HU : 0 < U)
    (HT : 0 < T) :
    let z : ℂ := ⟨-U, -T⟩
    let w : ℂ := ⟨c, T⟩
    (∫ x : ℝ in z.re..w.re, (y : ℂ) ^ ((x : ℂ) + z.im * I) / ((x : ℂ) + z.im * I))
      - (∫ x : ℝ in z.re..w.re, (y : ℂ) ^ ((x : ℂ) + w.im * I) / ((x : ℂ) + w.im * I))
      + I • (∫ t : ℝ in z.im..w.im, (y : ℂ) ^ ((w.re : ℂ) + t * I) / ((w.re : ℂ) + t * I))
      - I • (∫ t : ℝ in z.im..w.im, (y : ℂ) ^ ((z.re : ℂ) + t * I) / ((z.re : ℂ) + t * I))
      = 2 * Real.pi * I := by
  intro z w
  -- the four edge lines avoid `0`
  have hh : ∀ b : ℝ, b ≠ 0 → ∀ x : ℝ, (x : ℂ) + b * I ≠ 0 := fun b hb x h => by
    have := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, zero_im] at this
    exact hb this
  have hv : ∀ a : ℝ, a ≠ 0 → ∀ t : ℝ, (a : ℂ) + t * I ≠ 0 := fun a ha t h => by
    have := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero, zero_re] at this
    exact ha this
  have hsplit : ∀ s : ℂ, s ≠ 0 → (y : ℂ) ^ s / s = phi_ext y s + s⁻¹ := fun s hs => by
    rw [← Kperron_eq_cpow hy, Kperron_eq_phi_ext_add y s hs]
  have hpe := continuous_phi_ext y
  -- split each edge integral
  have eh : ∀ b : ℝ, b ≠ 0 → ∀ p q : ℝ,
      (∫ x : ℝ in p..q, (y : ℂ) ^ ((x : ℂ) + b * I) / ((x : ℂ) + b * I))
        = (∫ x : ℝ in p..q, phi_ext y ((x : ℂ) + b * I))
          + ∫ x : ℝ in p..q, ((x : ℂ) + b * I)⁻¹ := by
    intro b hb p q
    have hc : Continuous fun x : ℝ => (x : ℂ) + b * I := by fun_prop
    have h1 : Continuous fun x : ℝ => phi_ext y ((x : ℂ) + b * I) := hpe.comp hc
    rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _)
      ((hc.inv₀ (hh b hb)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ => hsplit _ (hh b hb x)
  have ev : ∀ a : ℝ, a ≠ 0 → ∀ p q : ℝ,
      (∫ t : ℝ in p..q, (y : ℂ) ^ ((a : ℂ) + t * I) / ((a : ℂ) + t * I))
        = (∫ t : ℝ in p..q, phi_ext y ((a : ℂ) + t * I))
          + ∫ t : ℝ in p..q, ((a : ℂ) + t * I)⁻¹ := by
    intro a ha p q
    have hc : Continuous fun t : ℝ => (a : ℂ) + t * I := by fun_prop
    have h1 : Continuous fun t : ℝ => phi_ext y ((a : ℂ) + t * I) := hpe.comp hc
    rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _)
      ((hc.inv₀ (hv a ha)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => hsplit _ (hv a ha t)
  have hz : z.im ≠ 0 := show -T ≠ 0 by linarith
  have hw : w.im ≠ 0 := show T ≠ 0 by linarith
  have hwr : w.re ≠ 0 := show c ≠ 0 by linarith
  have hzr : z.re ≠ 0 := show -U ≠ 0 by linarith
  rw [eh _ hz, eh _ hw, ev _ hwr, ev _ hzr]
  have h1 := phi_ext_rect_boundary y z w
  have h2 := rect_winding_boundary c U T Hc HU HT
  simp only [smul_eq_mul] at h1 h2 ⊢
  simp only [z, w] at h1 h2 ⊢
  linear_combination h1 + h2

end TDLean.Spectral.PerronKernel
