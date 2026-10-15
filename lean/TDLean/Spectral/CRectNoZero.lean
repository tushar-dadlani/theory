/-
  TDLean.Spectral.CRectNoZero

  ORACLE: spectral-theory/CRectNoZero.v

  WHAT THE ROCQ FILE PROVES. For `F = prodfac l · G` with `G` holomorphic and zero-free on a
  convex open `U` containing the corners of the box `[x0, x1] × [y0, y1]` (`x0 < x1`,
  `y0 < y1`), `h = G'/G` on `U`, and no point of `l` on the four boundary lines (`OffLines`):
  * `rect_split_filter`: the four edge integrals, each split as `log`-modulus change `+ i·`
    turning, sum to `#(filter insideb l) · 2πi`;
  * `rect_turning_count_filter`: the four turnings sum to `2π · #(filter insideb l)`;
  * with `Re F > 0` on all four edges: `rect_filter_empty` (no point of `l` is inside),
    `rect_no_listed_zero`, and `rect_no_zero` (no zero of `F` inside, under the completeness
    hypothesis `Hcomplete`);
  * `rect_turn_deform`: two boxes enclosing the same number of listed points have equal total
    turning (no nesting needed).
  Helpers: `insideb_of_inside`, `edgeU`, `edgeFd`, `edgeFne_AB/BD/DE/EA`, `EdgeCont`.

  TRANSCRIPTION (`DICTIONARY.md`). As in `CRectTurning`: `is_Cderiv` is `HasDerivAt`, `Cmod`
  is `‖·‖`, `mkC x y` is `⟨x, y⟩`, `0 ≤ u ≤ 1` is `u ∈ Icc 0 1`; Lean's `eturn` takes no
  witness, but the witnesses `M1`–`M4` are kept (they are used by `CRectTurning.edge_int`).
  The section hypotheses are explicit arguments. `RA, RB, RD, RE` are `⟨x1, y0⟩, ⟨x1, y1⟩,
  ⟨x0, y1⟩, ⟨x0, y0⟩`. The Lean proofs reuse `CRectTurning.rect_turning_count_filter` and
  `CRectStretch.rect_no_inside_filter`, which were already proved there beyond Rocq.

  BEYOND ROCQ. `inside_U`: a convex `U` holding the four corners holds the open box.
  `rect_complete`: hence `Hcomplete` is automatic, and `rect_no_zero'` drops it.

  FINDINGS. All true as stated, none vacuous. `rect_no_zero`'s hypothesis `Hcomplete` is
  redundant: every zero of `F = prodfac l · G` in the box lies in `U` (convexity), where
  `G ≠ 0`, so it is a member of `l` (`rect_complete`). As the Rocq header says, this proves
  absence only; it says nothing about `ζ`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CRectStretch

namespace TDLean.Spectral.CRectNoZero

open Complex Set
open TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CArgPrincipleRect (Inside rectLoop)
open TDLean.Spectral.CArgPrincipleFilter (OffLines insideb offlines_edge_ne)
open TDLean.Spectral.CRectTurning (eturn)

/-- ORACLE: spectral-theory/CRectNoZero.v : insideb_of_inside. -/
theorem insideb_of_inside (x0 x1 y0 y1 : ℝ) (w : ℂ) (H : Inside x0 x1 y0 y1 w) :
    insideb x0 x1 y0 y1 w = true :=
  (CArgPrincipleFilter.insideb_iff x0 x1 y0 y1 w).2 H

/-- ORACLE: spectral-theory/CRectNoZero.v : edgeU. -/
theorem edgeU (U : ℂ → Prop) (HU : Convex U) (P Q : ℂ) (HP : U P) (HQ : U Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, U (seg P Q u) := fun u hu => HU P Q HP HQ u ⟨hu.1, hu.2⟩

/-- ORACLE: spectral-theory/CRectNoZero.v : edgeFd. -/
theorem edgeFd (U : ℂ → Prop) (HU : Convex U) (F Fd : ℂ → ℂ)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (P Q : ℂ) (HP : U P) (HQ : U Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u) :=
  fun u hu => HFdU _ (edgeU U HU P Q HP HQ u hu)

/-- ORACLE: spectral-theory/CRectNoZero.v : edgeFne_AB. -/
theorem edgeFne_AB (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) ≠ 0 :=
  CRectTurning.edge_Fne U HU F G l Hfac HGne _ _ HUA HUB fun w hw u =>
    (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).1

/-- ORACLE: spectral-theory/CRectNoZero.v : edgeFne_BD. -/
theorem edgeFne_BD (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) ≠ 0 :=
  CRectTurning.edge_Fne U HU F G l Hfac HGne _ _ HUB HUD fun w hw u =>
    (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.1

/-- ORACLE: spectral-theory/CRectNoZero.v : edgeFne_DE. -/
theorem edgeFne_DE (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩) (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) ≠ 0 :=
  CRectTurning.edge_Fne U HU F G l Hfac HGne _ _ HUD HUE fun w hw u =>
    (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.2.1

/-- ORACLE: spectral-theory/CRectNoZero.v : edgeFne_EA. -/
theorem edgeFne_EA (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUE : U ⟨x0, y0⟩) (HUA : U ⟨x1, y0⟩) (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) ≠ 0 :=
  CRectTurning.edge_Fne U HU F G l Hfac HGne _ _ HUE HUA fun w hw u =>
    (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.2.2

/-- ORACLE: spectral-theory/CRectNoZero.v : EdgeCont.
The continuity witness of the edge integrand `F'/F · seg'` along `P → Q`. -/
def EdgeCont (F Fd : ℂ → ℂ) (P Q : ℂ) : Prop :=
  Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u

/-- ORACLE: spectral-theory/CRectNoZero.v : rect_split_filter.
The filtered argument principle with each edge split into log-modulus change and turning. -/
theorem rect_split_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩) :
    (⟨Real.log ‖F ⟨x1, y1⟩‖ - Real.log ‖F ⟨x1, y0⟩‖, eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩⟩ : ℂ) +
      ((⟨Real.log ‖F ⟨x0, y1⟩‖ - Real.log ‖F ⟨x1, y1⟩‖, eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩⟩ : ℂ) +
      ((⟨Real.log ‖F ⟨x0, y0⟩‖ - Real.log ‖F ⟨x0, y1⟩‖, eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩⟩ : ℂ) +
      (⟨Real.log ‖F ⟨x1, y0⟩‖ - Real.log ‖F ⟨x0, y0⟩‖, eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩⟩ : ℂ))) =
      (((l.filter (insideb x0 x1 y0 y1)).length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  rw [← CRectTurning.edge_int F Fd _ _ (edgeFd U HU F Fd HFdU _ _ HUA HUB)
      (edgeFne_AB x0 x1 y0 y1 U HU F G l Hfac HGne HUA HUB Hoff) M1,
    ← CRectTurning.edge_int F Fd _ _ (edgeFd U HU F Fd HFdU _ _ HUB HUD)
      (edgeFne_BD x0 x1 y0 y1 U HU F G l Hfac HGne HUB HUD Hoff) M2,
    ← CRectTurning.edge_int F Fd _ _ (edgeFd U HU F Fd HFdU _ _ HUD HUE)
      (edgeFne_DE x0 x1 y0 y1 U HU F G l Hfac HGne HUD HUE Hoff) M3,
    ← CRectTurning.edge_int F Fd _ _ (edgeFd U HU F Fd HFdU _ _ HUE HUA)
      (edgeFne_EA x0 x1 y0 y1 U HU F G l Hfac HGne HUE HUA Hoff) M4]
  have H := CArgPrincipleFilter.arg_principle_rect_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l
    Hcont HU HO HUA HUB HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hoff
  simpa only [rectLoop] using H

/-- ORACLE: spectral-theory/CRectNoZero.v : rect_turning_count_filter.
The four turnings sum to `2π · #(filter insideb l)` (`CRectTurning.rect_turning_count_filter`).
-/
theorem rect_turning_count_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩) :
    eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩ + eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩ +
      eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩ + eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩ =
      2 * Real.pi * (l.filter (insideb x0 x1 y0 y1)).length :=
  CRectTurning.rect_turning_count_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO
    HUA HUB HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hoff M1 M2 M3 M4

/-- ORACLE: spectral-theory/CRectNoZero.v : rect_filter_empty.
`Re F > 0` on the four edges leaves no point of `l` inside the box. -/
theorem rect_filter_empty (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re) :
    l.filter (insideb x0 x1 y0 y1) = [] :=
  CRectStretch.rect_no_inside_filter U F G Fd Gd h l Hcont HU HO Hfac HFdU HGdU HGne Hhol
    Hhag x0 x1 y0 y1 Hbx Hby HUA HUB HUD HUE Hoff Hp1 Hp2 Hp3 Hp4 M1 M2 M3 M4

/-- ORACLE: spectral-theory/CRectNoZero.v : rect_no_listed_zero.
Under `rect_filter_empty`'s hypotheses, no point of the box is in `l`. -/
theorem rect_no_listed_zero (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re) :
    ∀ z, Inside x0 x1 y0 y1 z → z ∉ l := by
  intro z Hz Hin
  have Hf : z ∈ l.filter (insideb x0 x1 y0 y1) :=
    List.mem_filter.2 ⟨Hin, insideb_of_inside x0 x1 y0 y1 z Hz⟩
  rw [rect_filter_empty x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO Hfac HFdU HGdU HGne
    Hhol Hhag HUA HUB HUD HUE Hoff M1 M2 M3 M4 Hp1 Hp2 Hp3 Hp4] at Hf
  exact List.not_mem_nil Hf

/-- ORACLE: spectral-theory/CRectNoZero.v : rect_no_zero.
`Re F > 0` on the boundary and `l` complete on the box: `F` has no zero inside. -/
theorem rect_no_zero (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re)
    (Hcomplete : ∀ z, Inside x0 x1 y0 y1 z → F z = 0 → z ∈ l) :
    ∀ z, Inside x0 x1 y0 y1 z → F z ≠ 0 := fun z Hz Hc =>
  rect_no_listed_zero x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO Hfac HFdU HGdU HGne
    Hhol Hhag HUA HUB HUD HUE Hoff M1 M2 M3 M4 Hp1 Hp2 Hp3 Hp4 z Hz (Hcomplete z Hz Hc)

/-- ORACLE: spectral-theory/CRectNoZero.v : rect_turn_deform.
Two boxes enclosing the same number of listed points have equal total turning. -/
theorem rect_turn_deform (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ)
    (Hcont : CcontC h) (HU : Convex U) (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (x0 x1 y0 y1 x0' x1' y0' y1' : ℝ)
    (Hbx : x0 < x1) (Hby : y0 < y1) (Hbx' : x0' < x1') (Hby' : y0' < y1')
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (HUA' : U ⟨x1', y0'⟩) (HUB' : U ⟨x1', y1'⟩) (HUD' : U ⟨x0', y1'⟩) (HUE' : U ⟨x0', y0'⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) (Hoff' : ∀ w ∈ l, OffLines x0' x1' y0' y1' w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩)
    (N1 : EdgeCont F Fd ⟨x1', y0'⟩ ⟨x1', y1'⟩) (N2 : EdgeCont F Fd ⟨x1', y1'⟩ ⟨x0', y1'⟩)
    (N3 : EdgeCont F Fd ⟨x0', y1'⟩ ⟨x0', y0'⟩) (N4 : EdgeCont F Fd ⟨x0', y0'⟩ ⟨x1', y0'⟩)
    (Hcount : (l.filter (insideb x0 x1 y0 y1)).length =
      (l.filter (insideb x0' x1' y0' y1')).length) :
    eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩ + eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩ +
        eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩ + eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩ =
      eturn F Fd ⟨x1', y0'⟩ ⟨x1', y1'⟩ + eturn F Fd ⟨x1', y1'⟩ ⟨x0', y1'⟩ +
        eturn F Fd ⟨x0', y1'⟩ ⟨x0', y0'⟩ + eturn F Fd ⟨x0', y0'⟩ ⟨x1', y0'⟩ := by
  rw [rect_turning_count_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO Hfac HFdU
      HGdU HGne Hhol Hhag HUA HUB HUD HUE Hoff M1 M2 M3 M4,
    rect_turning_count_filter x0' x1' y0' y1' Hbx' Hby' U F G Fd Gd h l Hcont HU HO Hfac HFdU
      HGdU HGne Hhol Hhag HUA' HUB' HUD' HUE' Hoff' N1 N2 N3 N4, Hcount]

/-! ## Beyond Rocq: the completeness hypothesis is automatic -/

/-- A Rocq-convex `U` holding the four corners holds the open box. -/
theorem inside_U (U : ℂ → Prop) (HU : Convex U) (x0 x1 y0 y1 : ℝ)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (z : ℂ) (Hz : Inside x0 x1 y0 y1 z) : U z := by
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := Hz
  set s := (z.re - x0) / (x1 - x0) with hs
  set t := (z.im - y0) / (y1 - y0) with ht
  have hx : 0 < x1 - x0 := by linarith
  have hy : 0 < y1 - y0 := by linarith
  have hs01 : 0 ≤ s ∧ s ≤ 1 := ⟨div_nonneg (by linarith) hx.le,
    (div_le_one hx).2 (by linarith)⟩
  have ht01 : 0 ≤ t ∧ t ≤ 1 := ⟨div_nonneg (by linarith) hy.le,
    (div_le_one hy).2 (by linarith)⟩
  have H1 := HU _ _ HUE HUA s hs01
  have H2 := HU _ _ HUD HUB s hs01
  have H := HU _ _ H1 H2 t ht01
  have es : s * (x1 - x0) = z.re - x0 := by rw [hs]; field_simp
  have et : t * (y1 - y0) = z.im - y0 := by rw [ht]; field_simp
  convert H using 1
  apply Complex.ext
  · simp [seg]; linear_combination -es
  · simp [seg]; linear_combination -et

/-- `rect_no_zero`'s `Hcomplete` holds automatically: a zero of `F = prodfac l · G` in the box
lies in `U`, where `G ≠ 0`, so it is a member of `l`. -/
theorem rect_complete (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ) (l : List ℂ)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0) (x0 x1 y0 y1 : ℝ)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩) :
    ∀ z, Inside x0 x1 y0 y1 z → F z = 0 → z ∈ l := fun z Hz Hc => by
  rw [Hfac] at Hc
  have hp := (mul_eq_zero.1 Hc).resolve_right
    (HGne z (inside_U U HU x0 x1 y0 y1 HUA HUB HUD HUE z Hz))
  by_contra hz
  exact CRectTurning.prodfac_ne0_gen l z (fun w hw e => hz (by
    rw [sub_eq_zero] at e; exact e ▸ hw)) hp

/-- `rect_no_zero` without `Hcomplete`: `Re F > 0` on the four edges of the box already
forces `F ≠ 0` throughout the open box. -/
theorem rect_no_zero' (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (Hfac : ∀ u, F u = prodfac l u * G u)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z)
    (HGne : ∀ z, U z → G z ≠ 0) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z)
    (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : EdgeCont F Fd ⟨x1, y0⟩ ⟨x1, y1⟩) (M2 : EdgeCont F Fd ⟨x1, y1⟩ ⟨x0, y1⟩)
    (M3 : EdgeCont F Fd ⟨x0, y1⟩ ⟨x0, y0⟩) (M4 : EdgeCont F Fd ⟨x0, y0⟩ ⟨x1, y0⟩)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re) :
    ∀ z, Inside x0 x1 y0 y1 z → F z ≠ 0 :=
  rect_no_zero x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO Hfac HFdU HGdU HGne Hhol Hhag
    HUA HUB HUD HUE Hoff M1 M2 M3 M4 Hp1 Hp2 Hp3 Hp4
    (rect_complete U HU F G l Hfac HGne x0 x1 y0 y1 HUA HUB HUD HUE)

end TDLean.Spectral.CRectNoZero
