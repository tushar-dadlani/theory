/-
  TDLean.Spectral.DepthBound

  ORACLE: spectral-theory/DepthBound.v

  WHAT THE ROCQ FILE PROVES. With `depth z = logit (Re z)` (`CriticalDepth`):
  * `dmax l = max_{z ∈ l} |depth z|` (`0` for `[]`), `dmax_nonneg`, `dmax_ub`, and the helper
    `abs_le_split` (`|x| ≤ a → −a ≤ x ≤ a`);
  * `depth_bounded_on_disk`: for each `r > 0` a `D ≥ 0` with `|depth ρ| ≤ D` for every zero `ρ`
    of `ξ` with `|ρ| < r` (the finite list of `XiZeroCount.xi_zero_count` at `8(r + 1)`);
  * `zero_free_substrip_on_disk`: hence `s₀ = expit D ∈ [½, 1)` with `1 − s₀ ≤ Re ρ ≤ s₀` for
    those zeros, and `zero_free_region_on_disk`: `ξ(z) ≠ 0` for `Re z > s₀`, `|z| < r`;
  * `RH_iff_depth_bound_zero`: the (unproved) `RiemannHypothesis` is equivalent to the bound
    `D = 0` at every radius. All 7 Rocq results and the definition `dmax` are ported.

  THE RIEMANN HYPOTHESIS IS NOT PROVED. `RiemannHypothesis` is
  `SpectralReflectionBridge.RiemannHypothesis`, a `def … : Prop`; `RH_iff_depth_bound_zero` is
  an equivalence between unproved statements (via `CriticalDepth.RH_iff_depth_zero`).

  BEYOND ROCQ.
  * `dmax_eq_foldr`: `dmax` is the `foldr max 0` of `|depth|` over the list.
  * `zero_free_substrip_of_finite`: the same strict sub-strip directly from the FINITE SET of
    zeros in `|z| < r` (`XiZeroCount.xi_zeros_ncard_le`), via `Set.Finite.bddAbove`, with
    `s₀ < 1` given as `expit D`.

  FINDINGS. All true, none vacuous. The content is exactly what the Rocq header says: finitely
  many zeros in a disc, each in the open strip (`ZetaOpenStrip.XiC_zeros_in_open_strip`), have
  a maximum depth. `D` depends on `r` and nothing bounds its growth; no zero-free strip
  `Re z ≤ s₀ < 1` uniform in height is proved. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CriticalDepth
import TDLean.Spectral.XiZeroCount

namespace TDLean.Spectral.DepthBound

open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.SpectralReflectionBridge (RiemannHypothesis)
open TDLean.Spectral.CriticalDepth (depth logit expit expit_zero expit_le_iff expit_range
  expit_odd value_le_depth depth_le_value RH_iff_depth_zero)
open TDLean.Spectral.ZetaOpenStrip (XiC_zeros_in_open_strip)

/-! ## A. the maximum depth over a finite list -/

/-- ORACLE (definition): spectral-theory/DepthBound.v : dmax. `max_{z ∈ l} |depth z|`. -/
noncomputable def dmax : List ℂ → ℝ
  | [] => 0
  | z :: t => max |depth z| (dmax t)

/-- `dmax` is the `foldr max 0` of `|depth|`. -/
theorem dmax_eq_foldr (l : List ℂ) : dmax l = l.foldr (fun z m => max |depth z| m) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [dmax, ih]

/-- ORACLE: spectral-theory/DepthBound.v : abs_le_split. -/
theorem abs_le_split (x a : ℝ) (H : |x| ≤ a) : -a ≤ x ∧ x ≤ a := abs_le.1 H

/-- ORACLE: spectral-theory/DepthBound.v : dmax_nonneg. -/
theorem dmax_nonneg (l : List ℂ) : 0 ≤ dmax l := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih => exact ih.trans (le_max_right _ _)

/-- ORACLE: spectral-theory/DepthBound.v : dmax_ub. -/
theorem dmax_ub (l : List ℂ) (z : ℂ) (H : z ∈ l) : |depth z| ≤ dmax l := by
  induction l with
  | nil => simp at H
  | cons a t ih =>
    rcases List.mem_cons.1 H with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-! ## B. the depth is bounded on every disc -/

/-- ORACLE: spectral-theory/DepthBound.v : depth_bounded_on_disk.
For `r > 0`, a `D ≥ 0` with `|depth ρ| ≤ D` for every zero `ρ` of `ξ` with `|ρ| < r`
(`D` depends on `r`). -/
theorem depth_bounded_on_disk (r : ℝ) (Hr : 0 < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z, XiC z = 0 → ‖z‖ < r → |depth z| ≤ D := by
  obtain ⟨l, Rj, _, _, HRjlo, _, _, Hcomp, _⟩ :=
    XiZeroCount.xi_zero_count (8 * (r + 1)) (by linarith)
  exact ⟨dmax l, dmax_nonneg l, fun z Hz Hmod =>
    dmax_ub l z (Hcomp z (by linarith) Hz)⟩

/-! ## C. hence a strict sub-strip, symmetric about the critical line -/

/-- From `|depth ρ| ≤ D` (`ρ` in the open strip) to `1 − expit D ≤ Re ρ ≤ expit D`. -/
theorem strip_of_depth (z : ℂ) (D : ℝ) (Hz : XiC z = 0) (H : |depth z| ≤ D) :
    1 - expit D ≤ z.re ∧ z.re ≤ expit D := by
  have Hstrip := XiC_zeros_in_open_strip z Hz
  obtain ⟨Hlo, Hhi⟩ := abs_le_split _ _ H
  exact ⟨by rw [← expit_odd]; exact value_le_depth _ _ Hstrip Hlo,
    depth_le_value _ _ Hstrip Hhi⟩

theorem expit_mem (D : ℝ) (HD : 0 ≤ D) : 2⁻¹ ≤ expit D ∧ expit D < 1 :=
  ⟨by rw [← expit_zero]; exact (expit_le_iff 0 D).2 HD, (expit_range D).2⟩

/-- ORACLE: spectral-theory/DepthBound.v : zero_free_substrip_on_disk.
For `r > 0`, an `s₀ ∈ [½, 1)` with `1 − s₀ ≤ Re ρ ≤ s₀` for every zero `ρ` of `ξ` in
`|ρ| < r` (`s₀` depends on `r`). -/
theorem zero_free_substrip_on_disk (r : ℝ) (Hr : 0 < r) :
    ∃ s0 : ℝ, (2⁻¹ ≤ s0 ∧ s0 < 1) ∧
      ∀ z, XiC z = 0 → ‖z‖ < r → 1 - s0 ≤ z.re ∧ z.re ≤ s0 := by
  obtain ⟨D, HD0, HD⟩ := depth_bounded_on_disk r Hr
  exact ⟨expit D, expit_mem D HD0, fun z Hz Hmod => strip_of_depth z D Hz (HD z Hz Hmod)⟩

/-! ## D. the same statement read as a zero-free region -/

/-- ORACLE: spectral-theory/DepthBound.v : zero_free_region_on_disk.
For `r > 0`, an `s₀ ∈ [½, 1)` with `ξ(z) ≠ 0` for `Re z > s₀`, `|z| < r`. -/
theorem zero_free_region_on_disk (r : ℝ) (Hr : 0 < r) :
    ∃ s0 : ℝ, (2⁻¹ ≤ s0 ∧ s0 < 1) ∧ ∀ z, s0 < z.re → ‖z‖ < r → XiC z ≠ 0 := by
  obtain ⟨s0, Hs0, H⟩ := zero_free_substrip_on_disk r Hr
  exact ⟨s0, Hs0, fun z Hgt Hmod Hz => by linarith [(H z Hz Hmod).2]⟩

/-- ORACLE: spectral-theory/DepthBound.v : RH_iff_depth_bound_zero.
An equivalence of unproved statements: RH ↔ the depth bound is `0` at every radius.
RH itself is not proved. -/
theorem RH_iff_depth_bound_zero :
    RiemannHypothesis ↔ ∀ r : ℝ, 0 < r → ∀ z, XiC z = 0 → ‖z‖ < r → |depth z| ≤ 0 := by
  rw [RH_iff_depth_zero]
  constructor
  · intro H r _ z Hz _
    rw [H z Hz, abs_zero]
  · intro H z Hz
    have Hb := H (‖z‖ + 1) (by positivity) z Hz (by linarith)
    exact abs_nonpos_iff.1 Hb

/-! ## Beyond Rocq: from the finite set of zeros in a disc -/

/-- The strict sub-strip from the finite set `{z : |z| < r, ξ(z) = 0}`
(`XiZeroCount.xi_zeros_ncard_le`), without the Jensen list. -/
theorem zero_free_substrip_of_finite (r : ℝ) (Hr : 0 < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z, XiC z = 0 → ‖z‖ < r →
      1 - expit D ≤ z.re ∧ z.re ≤ expit D ∧ expit D < 1 := by
  have Hfin := (XiZeroCount.xi_zeros_ncard_le r Hr).1
  obtain ⟨D, HD⟩ := (Hfin.image fun z => |depth z|).bddAbove
  refine ⟨max D 0, le_max_right _ _, fun z Hz Hmod => ?_⟩
  have h : |depth z| ≤ max D 0 := (HD ⟨z, ⟨Hmod, Hz⟩, rfl⟩).trans (le_max_left _ _)
  exact ⟨(strip_of_depth z _ Hz h).1, (strip_of_depth z _ Hz h).2, (expit_range _).2⟩

end TDLean.Spectral.DepthBound
