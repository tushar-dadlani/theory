/-
  TDLean.Spectral.ZetaInvHolo

  ORACLE: spectral-theory/ZetaInvHolo.v

  WHAT IS PROVED. For the total zeta `ZetaFn.zF` (= ζ on `inDom = {Re s > 0, s ≠ 1}`):
  `1 + it ∈ inDom` for `t ≠ 0` (`line_inDom`), `zF (1 + it) ≠ 0` (`zF_line_nonzero`, from
  `ZetaLineNonzero.zetaC_line_nonzero`), `1/zF` is complex-differentiable wherever `zF ≠ 0` on
  the domain (`zF_inv_holo`, `zF_inv_holomorphic`, the reciprocal rule
  `CHoloCalculus.Cderiv_invc`), and `zF ≠ 0` on a disc around each `1 + it`, `t ≠ 0`
  (`zeta_line_open_nonzero`, `CHoloCalculus.Cderiv_nonzero_nbhd`). All 5 Rocq results ported.

  TRANSCRIPTION. `Cinv` is `⁻¹`, `Cmod` is `‖·‖`, `Cadd (mkC 1 t) h` is `⟨1, t⟩ + h`;
  `is_Cderiv`, `HolomorphicOn` are wave 1's `Holomorphic.is_Cderiv`, `HolomorphicOn`.

  IDENTIFICATIONS AND BEYOND ROCQ (repository ζ = `TDLean.Zeta.zetaCont`).
  * `zetaCont_inv_hasDerivAt`: `HasDerivAt (ζ⁻¹) (−ζ'(z)/ζ(z)²) z` on the domain where
    `ζ z ≠ 0`; `differentiableOn_inv_zeroFree`: `DifferentiableOn ℂ ζ⁻¹ zeroFreeSet`, where
    `zeroFreeSet = {s ∈ inDom | ζ s ≠ 0}` is open (`isOpen_zeroFreeSet`).
  * `closedHalfPlane_subset_zeroFreeSet`: `{Re s ≥ 1} \ {1} ⊆ zeroFreeSet` — so there is one
    open set containing the whole closed half-plane minus the pole on which ζ has no zero,
    a uniform form of `zeta_line_open_nonzero`.
  * `differentiableOn_logDeriv`: `−ζ'/ζ` is complex-differentiable on `zeroFreeSet`. The Rocq
    header defers this ("needs the second derivative"); in mathlib it is immediate because a
    function complex-differentiable on an open set has a differentiable derivative.

  FINDINGS. All true as stated, none vacuous. `zF_inv_holo` needs `inDom z`: off the domain
  `zF = 0`, so `zF z ≠ 0` already forces `inDom z`, and the hypothesis is redundant
  (`inDom_of_zF_ne_zero`). Nothing about zeros of ζ off `Re s ≥ 1`, nor about RH.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.ZetaLineNonzero
import TDLean.Spectral.CHoloCalculus

namespace TDLean.Spectral.ZetaInvHolo

open Complex Set TDLean.Spectral.ZetaFn TDLean.Spectral.Holomorphic

/-- ORACLE: spectral-theory/ZetaInvHolo.v : line_inDom. -/
theorem line_inDom (t : ℝ) (ht : t ≠ 0) : inDom ⟨1, t⟩ := by
  refine ⟨by simp, fun h => ht ?_⟩
  simpa using (congrArg Complex.im h).symm

/-- ORACLE: spectral-theory/ZetaInvHolo.v : zF_line_nonzero. -/
theorem zF_line_nonzero (t : ℝ) (ht : t ≠ 0) : zF ⟨1, t⟩ ≠ 0 := by
  obtain ⟨H0, H1⟩ := line_inDom t ht
  rw [zF_eq _ H0 H1]; exact ZetaLineNonzero.zetaC_line_nonzero t ht H0 H1

/-- ORACLE: spectral-theory/ZetaInvHolo.v : zF_inv_holo. -/
theorem zF_inv_holo (z : ℂ) (hdom : inDom z) (hnz : zF z ≠ 0) :
    ∃ d, is_Cderiv (fun s => (zF s)⁻¹) z d :=
  ⟨_, (is_Cderiv_iff_hasDerivAt _ _ _).2
    (CHoloCalculus.Cderiv_invc (zF_hasDerivAt hdom) hnz)⟩

/-- ORACLE: spectral-theory/ZetaInvHolo.v : zF_inv_holomorphic. -/
theorem zF_inv_holomorphic :
    HolomorphicOn (fun s => (zF s)⁻¹) (fun s => inDom s ∧ zF s ≠ 0) :=
  fun z hz => zF_inv_holo z hz.1 hz.2

/-- ORACLE: spectral-theory/ZetaInvHolo.v : zeta_line_open_nonzero. -/
theorem zeta_line_open_nonzero (t : ℝ) (ht : t ≠ 0) :
    ∃ del, 0 < del ∧ ∀ h : ℂ, ‖h‖ < del → zF (⟨1, t⟩ + h) ≠ 0 := by
  obtain ⟨del, hdel, H⟩ :=
    CHoloCalculus.Cderiv_nonzero_nbhd (zF_hasDerivAt (line_inDom t ht)) (zF_line_nonzero t ht)
  exact ⟨del, hdel, H⟩

/-! ## Beyond Rocq -/

/-- `zF z ≠ 0` forces `z ∈ inDom` (`zF = 0` off the domain). -/
theorem inDom_of_zF_ne_zero {z : ℂ} (h : zF z ≠ 0) : inDom z := by
  by_contra hd
  exact h (by rw [zF_eq_indicator]; exact indicator_of_notMem (show z ∉ inDomSet from hd) _)

/-- The zero-free part of the domain: `{s | inDom s ∧ ζ s ≠ 0}`. -/
def zeroFreeSet : Set ℂ := {s | inDom s ∧ TDLean.Zeta.zetaCont s ≠ 0}

theorem isOpen_zeroFreeSet : IsOpen zeroFreeSet := by
  have hc : ContinuousOn TDLean.Zeta.zetaCont inDomSet := fun s hs =>
    (TDLean.Zeta.differentiableAt_zetaCont hs.1 ((inDom_iff s).1 hs).2).continuousAt
      |>.continuousWithinAt
  exact hc.isOpen_inter_preimage isOpen_inDomSet isOpen_compl_singleton

/-- `ζ⁻¹` has derivative `−ζ'(z)/ζ(z)²` where `ζ z ≠ 0` on the domain. -/
theorem zetaCont_inv_hasDerivAt {z : ℂ} (hz : z ∈ zeroFreeSet) :
    HasDerivAt (fun s => (TDLean.Zeta.zetaCont s)⁻¹)
      (-(TDLean.Zeta.zetaCont z * TDLean.Zeta.zetaCont z)⁻¹ * deriv TDLean.Zeta.zetaCont z)
      z :=
  CHoloCalculus.Cderiv_invc
    (TDLean.Zeta.differentiableAt_zetaCont hz.1.1 ((inDom_iff z).1 hz.1).2).hasDerivAt hz.2

/-- `1/ζ` is holomorphic on `zeroFreeSet` (mathlib form). -/
theorem differentiableOn_inv_zeroFree :
    DifferentiableOn ℂ (fun s => (TDLean.Zeta.zetaCont s)⁻¹) zeroFreeSet := fun _ hz =>
  (zetaCont_inv_hasDerivAt hz).differentiableAt.differentiableWithinAt

/-- **One open set for the whole closed half-plane**: `{Re s ≥ 1} \ {1} ⊆ zeroFreeSet`. -/
theorem closedHalfPlane_subset_zeroFreeSet :
    {s : ℂ | 1 ≤ s.re ∧ s ≠ 1} ⊆ zeroFreeSet := fun s ⟨hs, hs1⟩ =>
  ⟨(inDom_iff s).2 ⟨by linarith, hs1⟩, ZetaLineNonzero.zetaCont_ne_zero_of_one_le_re' hs hs1⟩

/-- **`−ζ'/ζ` is holomorphic on `zeroFreeSet`** (the step the Rocq header defers). -/
theorem differentiableOn_logDeriv :
    DifferentiableOn ℂ
      (fun s => -deriv TDLean.Zeta.zetaCont s / TDLean.Zeta.zetaCont s) zeroFreeSet := by
  have hζ : DifferentiableOn ℂ TDLean.Zeta.zetaCont zeroFreeSet := fun s hs =>
    (TDLean.Zeta.differentiableAt_zetaCont hs.1.1 ((inDom_iff s).1 hs.1).2)
      |>.differentiableWithinAt
  have hd : DifferentiableOn ℂ (deriv TDLean.Zeta.zetaCont) zeroFreeSet :=
    hζ.deriv isOpen_zeroFreeSet
  exact hd.neg.div hζ fun s hs => hs.2

end TDLean.Spectral.ZetaInvHolo
