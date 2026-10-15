/-
  TDLean.Spectral.CRectStretch

  ORACLE: spectral-theory/CRectStretch.v

  What the Rocq file proves. Two facts about `CRectTurning.rect_turning_count`.
  (a) Stretch: two rectangles, the inner one containing every point of `l` strictly inside,
  have the same total turning `2π·#l` (`Inside_stretch`, `rect_turn_stretch`).
  (b) No winding: if `Re F > 0` on each edge, `CTurnLock.turn_is_seed_diff` pins each edge
  turning to `argseed (F end) − argseed (F start)` (`edge_ne_of_pos`, `edge_turn_seed`), and
  round the rectangle these telescope to `0` (`rect_no_winding`); with `rect_turning_count`,
  `2π·#l = 0`, so `l = []` (`rect_empty_list`, contrapositive
  `rect_zero_forces_sign_change`). Non-vacuity: for `F = exp` on `[-1,1]²` the hypotheses hold
  (`Im_seg`, `Re_Cexpf_pos`, `Mwit`, `exp_box_hypotheses_hold`) and the four turnings of
  `exp` sum to `0` (`exp_box_turning_zero`). Helpers: `edge_in_U'`, `edge_Fd'`.

  Transcription. `Cexpf` is `Complex.exp`, `mkC x y` is `⟨x, y⟩`, `is_Cderiv` is
  `HasDerivAt`. Lean's `CRectTurning.eturn` takes no continuity witness; the witnesses
  `M`, `M1`–`M4` are still hypotheses here, as they are used (through `CArgPathInt`).

  Beyond Rocq. `edge_turn_arg`: on a right-half-plane edge the turning is mathlib's
  `arg (F Q) − arg (F P)`. `rect_no_inside_filter`: with `l` only off the four lines of a
  genuine box (`CArgPrincipleFilter`), `Re F > 0` on the boundary forces
  `filter insideb l = []`: no point of `l` inside, whatever lies outside. `exp_box_edges_pos`:
  the honest content of `exp_box_hypotheses_hold`.

  Findings. All true as stated. `exp_box_hypotheses_hold` states `@nil C = nil`, which is
  `rfl`; its meaning is in the proof (rect_empty_list's hypotheses are satisfiable for a
  non-constant `F`), so the hypotheses are also stated and proved as `exp_box_edges_pos`.
  `rect_no_winding` uses neither `l` nor the factorisation: positivity on the edges alone
  forces zero total turning. The header's remark that there is "no filtered form of the
  argument principle" is out of date in this repository: `CArgPrincipleFilter` (wave 37) is
  that form, giving `rect_no_inside_filter`; the box therefore also "stretches inward" past
  points of `l` that are off its lines.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CRectTurning
import TDLean.Spectral.CTurnLock
import Mathlib.Analysis.Real.Pi.Bounds

namespace TDLean.Spectral.CRectStretch

open Complex Set
open TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv TDLean.Spectral.CArgPath TDLean.Spectral.CArgSeed
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CArgPrincipleRect (Inside)
open TDLean.Spectral.CArgPrincipleFilter (OffLines insideb)
open TDLean.Spectral.CRectTurning (eturn eph Rle_0_1' Hq1e Hq2e rect_turning_count
  rect_turning_count_filter)

/-! ## One edge -/

/-- ORACLE: spectral-theory/CRectStretch.v : edge_ne_of_pos.
Positivity of `Re F` on the edge gives non-vanishing. -/
theorem edge_ne_of_pos (F : ℂ → ℂ) (P Q : ℂ)
    (HRe : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg P Q u)).re) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg P Q u) ≠ 0 := fun u hu hc => by
  have := HRe u hu; rw [hc] at this; simp at this

/-- ORACLE: spectral-theory/CRectStretch.v : edge_turn_seed.
With `Re F > 0` on the edge, `eturn = argseed (F Q) − argseed (F P)`. -/
theorem edge_turn_seed (F Fd : ℂ → ℂ) (P Q : ℂ)
    (HFd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u))
    (HRe : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg P Q u)).re)
    (M : Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u) :
    eturn F Fd P Q = argseed (F Q) - argseed (F P) := by
  have h := CTurnLock.turn_is_seed_diff F Fd (seg P Q) (seg' P Q) Rle_0_1'
    (fun u _ => hasDerivAt_seg P Q u) HFd (edge_ne_of_pos F P Q HRe) (Hq1e F Fd P Q M)
    (Hq2e F Fd P Q M) HRe
  rw [seg_0, seg_1] at h
  exact h

/-- Beyond Rocq: the same with mathlib's principal argument. -/
theorem edge_turn_arg (F Fd : ℂ → ℂ) (P Q : ℂ)
    (HFd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u))
    (HRe : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg P Q u)).re)
    (M : Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u) :
    eturn F Fd P Q = arg (F Q) - arg (F P) := by
  have hne := edge_ne_of_pos F P Q HRe
  have h1 := hne 1 ⟨zero_le_one, le_rfl⟩
  have h0 := hne 0 ⟨le_rfl, zero_le_one⟩
  rw [seg_1] at h1; rw [seg_0] at h0
  rw [edge_turn_seed F Fd P Q HFd HRe M, argseed_eq_arg _ h1, argseed_eq_arg _ h0]

/-! ## (a) Stretching outward -/

/-- ORACLE: spectral-theory/CRectStretch.v : Inside_stretch. -/
theorem Inside_stretch (x0 x1 y0 y1 x0' x1' y0' y1' : ℝ) (w : ℂ)
    (H1 : x0' ≤ x0) (H2 : x1 ≤ x1') (H3 : y0' ≤ y0) (H4 : y1 ≤ y1')
    (Hw : Inside x0 x1 y0 y1 w) : Inside x0' x1' y0' y1' w := by
  obtain ⟨⟨a, b⟩, c, d⟩ := Hw
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- ORACLE: spectral-theory/CRectStretch.v : rect_turn_stretch.
Pushing the rectangle outward does not change the total turning (both are `2π·#l`). -/
theorem rect_turn_stretch (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ)
    (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (x0 x1 y0 y1 x0' x1' y0' y1' : ℝ)
    (H1 : x0' ≤ x0) (H2 : x1 ≤ x1') (H3 : y0' ≤ y0) (H4 : y1 ≤ y1')
    (Ua : U ⟨x1, y0⟩) (Ub : U ⟨x1, y1⟩) (Ud : U ⟨x0, y1⟩) (Ue : U ⟨x0, y0⟩)
    (Ua' : U ⟨x1', y0'⟩) (Ub' : U ⟨x1', y1'⟩) (Ud' : U ⟨x0', y1'⟩) (Ue' : U ⟨x0', y0'⟩)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u)
    (N1 : Ccont fun u => Fd (seg ⟨x1', y0'⟩ ⟨x1', y1'⟩ u) *
      (F (seg ⟨x1', y0'⟩ ⟨x1', y1'⟩ u))⁻¹ * seg' ⟨x1', y0'⟩ ⟨x1', y1'⟩ u)
    (N2 : Ccont fun u => Fd (seg ⟨x1', y1'⟩ ⟨x0', y1'⟩ u) *
      (F (seg ⟨x1', y1'⟩ ⟨x0', y1'⟩ u))⁻¹ * seg' ⟨x1', y1'⟩ ⟨x0', y1'⟩ u)
    (N3 : Ccont fun u => Fd (seg ⟨x0', y1'⟩ ⟨x0', y0'⟩ u) *
      (F (seg ⟨x0', y1'⟩ ⟨x0', y0'⟩ u))⁻¹ * seg' ⟨x0', y1'⟩ ⟨x0', y0'⟩ u)
    (N4 : Ccont fun u => Fd (seg ⟨x0', y0'⟩ ⟨x1', y0'⟩ u) *
      (F (seg ⟨x0', y0'⟩ ⟨x1', y0'⟩ u))⁻¹ * seg' ⟨x0', y0'⟩ ⟨x1', y0'⟩ u) :
    eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩ + eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩ +
        eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩ + eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩ =
      eturn F Fd ⟨x1', y0'⟩ ⟨x1', y1'⟩ + eturn F Fd ⟨x1', y1'⟩ ⟨x0', y1'⟩ +
        eturn F Fd ⟨x0', y1'⟩ ⟨x0', y0'⟩ + eturn F Fd ⟨x0', y0'⟩ ⟨x1', y0'⟩ := by
  rw [rect_turning_count x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO Ua Ub Ud Ue Hfac HFdU HGdU
      HGne Hhol Hhag Hin M1 M2 M3 M4,
    rect_turning_count x0' x1' y0' y1' U F G Fd Gd h l Hcont HU HO Ua' Ub' Ud' Ue' Hfac HFdU
      HGdU HGne Hhol Hhag
      (fun w hw => Inside_stretch x0 x1 y0 y1 x0' x1' y0' y1' w H1 H2 H3 H4 (Hin w hw))
      N1 N2 N3 N4]

/-! ## (b) A half-plane on the boundary forbids winding -/

/-- ORACLE: spectral-theory/CRectStretch.v : edge_in_U'. -/
theorem edge_in_U' (U : ℂ → Prop) (HU : Convex U) (P Q : ℂ) (HP : U P) (HQ : U Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, U (seg P Q u) := fun u hu => HU P Q HP HQ u ⟨hu.1, hu.2⟩

/-- ORACLE: spectral-theory/CRectStretch.v : edge_Fd'. -/
theorem edge_Fd' (U : ℂ → Prop) (HU : Convex U) (F Fd : ℂ → ℂ)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (P Q : ℂ) (HP : U P) (HQ : U Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u) :=
  fun u hu => HFdU _ (edge_in_U' U HU P Q HP HQ u hu)

/-- ORACLE: spectral-theory/CRectStretch.v : rect_no_winding.
If `Re F > 0` on the four edges, the four turnings sum to `0` (no `l`, no factorisation). -/
theorem rect_no_winding (U : ℂ → Prop) (F Fd : ℂ → ℂ) (HU : Convex U)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (x0 x1 y0 y1 : ℝ)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u) :
    eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩ + eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩ +
      eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩ + eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩ = 0 := by
  rw [edge_turn_seed F Fd _ _ (edge_Fd' U HU F Fd HFdU _ _ HUA HUB) Hp1 M1,
    edge_turn_seed F Fd _ _ (edge_Fd' U HU F Fd HFdU _ _ HUB HUD) Hp2 M2,
    edge_turn_seed F Fd _ _ (edge_Fd' U HU F Fd HFdU _ _ HUD HUE) Hp3 M3,
    edge_turn_seed F Fd _ _ (edge_Fd' U HU F Fd HFdU _ _ HUE HUA) Hp4 M4]
  ring

/-- ORACLE: spectral-theory/CRectStretch.v : rect_empty_list.
`Re F > 0` on the boundary and every point of `l` inside force `l = []`. -/
theorem rect_empty_list (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ)
    (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (x0 x1 y0 y1 : ℝ)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u) :
    l = [] := by
  have Hc := rect_turning_count x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO HUA HUB HUD HUE Hfac
    HFdU HGdU HGne Hhol Hhag Hin M1 M2 M3 M4
  rw [rect_no_winding U F Fd HU HFdU x0 x1 y0 y1 HUA HUB HUD HUE Hp1 Hp2 Hp3 Hp4 M1 M2 M3 M4]
    at Hc
  have hpi := Real.pi_pos
  have : (l.length : ℝ) = 0 := by
    rcases mul_eq_zero.1 Hc.symm with h | h
    · linarith
    · exact h
  exact List.length_eq_zero_iff.1 (by exact_mod_cast this)

/-- ORACLE: spectral-theory/CRectStretch.v : rect_zero_forces_sign_change.
If `l ≠ []` lies inside, `Re F > 0` fails somewhere on the boundary. -/
theorem rect_zero_forces_sign_change (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ)
    (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (x0 x1 y0 y1 : ℝ)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u)
    (Hne : l ≠ []) :
    ¬ ((∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re)) := by
  rintro ⟨H1, H2, H3, H4⟩
  exact Hne (rect_empty_list U F G Fd Gd h l Hcont HU HO Hfac HFdU HGdU HGne Hhol Hhag
    x0 x1 y0 y1 HUA HUB HUD HUE Hin H1 H2 H3 H4 M1 M2 M3 M4)

/-- Beyond Rocq (filtered form, `CArgPrincipleFilter`): for a genuine box and `l` off its four
lines, `Re F > 0` on the boundary leaves no point of `l` inside, whatever lies outside. -/
theorem rect_no_inside_filter (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ)
    (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (Hp1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u)).re)
    (Hp2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u)).re)
    (Hp3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u)).re)
    (Hp4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u)).re)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u) :
    l.filter (insideb x0 x1 y0 y1) = [] := by
  have Hc := rect_turning_count_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO HUA HUB
    HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hoff M1 M2 M3 M4
  rw [rect_no_winding U F Fd HU HFdU x0 x1 y0 y1 HUA HUB HUD HUE Hp1 Hp2 Hp3 Hp4 M1 M2 M3 M4]
    at Hc
  have hpi := Real.pi_pos
  have : ((l.filter (insideb x0 x1 y0 y1)).length : ℝ) = 0 := by
    rcases mul_eq_zero.1 Hc.symm with h | h
    · linarith
    · exact h
  exact List.length_eq_zero_iff.1 (by exact_mod_cast this)

/-! ## Non-vacuity: `F = exp` on `[-1, 1]²` -/

/-- ORACLE: spectral-theory/CRectStretch.v : Im_seg. -/
theorem Im_seg (P Q : ℂ) (u : ℝ) : (seg P Q u).im = P.im + u * (Q.im - P.im) := by
  simp [seg]

/-- ORACLE: spectral-theory/CRectStretch.v : Re_Cexpf_pos. `Re (exp w) > 0` for `|Im w| ≤ 1`. -/
theorem Re_Cexpf_pos (w : ℂ) (Hw : -1 ≤ w.im ∧ w.im ≤ 1) : 0 < (Complex.exp w).re := by
  rw [Complex.exp_re]
  have hp := Real.pi_gt_three
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- ORACLE: spectral-theory/CRectStretch.v : Mwit. The integrand `exp'/exp · seg'` is the
constant `Q − P`, hence continuous. -/
theorem Mwit (P Q : ℂ) :
    Ccont fun u => Complex.exp (seg P Q u) * (Complex.exp (seg P Q u))⁻¹ * seg' P Q u := by
  rw [Ccont_iff]
  simp only [ne_eq, Complex.exp_ne_zero, not_false_eq_true, mul_inv_cancel₀, one_mul, seg']
  exact continuous_const

private theorem exp_edge (P Q : ℂ) (hP : -1 ≤ P.im ∧ P.im ≤ 1) (hQ : -1 ≤ Q.im ∧ Q.im ≤ 1) :
    ∀ u ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (seg P Q u)).re := fun u hu => by
  apply Re_Cexpf_pos
  rw [Im_seg]
  obtain ⟨h0, h1⟩ := hu
  constructor <;> nlinarith [hP.1, hP.2, hQ.1, hQ.2]

/-- The honest content of `exp_box_hypotheses_hold`: `Re exp > 0` on the four edges of
`[-1, 1]²`, and `exp` has the global derivative `exp`. -/
theorem exp_box_edges_pos :
    (∀ u ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (seg ⟨1, -1⟩ ⟨1, 1⟩ u)).re) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (seg ⟨1, 1⟩ ⟨-1, 1⟩ u)).re) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (seg ⟨-1, 1⟩ ⟨-1, -1⟩ u)).re) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (seg ⟨-1, -1⟩ ⟨1, -1⟩ u)).re) ∧
    (∀ z, HasDerivAt Complex.exp (Complex.exp z) z) :=
  ⟨exp_edge _ _ (by norm_num) (by norm_num), exp_edge _ _ (by norm_num) (by norm_num),
    exp_edge _ _ (by norm_num) (by norm_num), exp_edge _ _ (by norm_num) (by norm_num),
    Complex.hasDerivAt_exp⟩

/-- ORACLE: spectral-theory/CRectStretch.v : exp_box_hypotheses_hold.
Finding: the statement `@nil C = nil` is `rfl`; as in Rocq it is proved by instantiating
`rect_empty_list` for `exp` on `[-1, 1]²` (honest content: `exp_box_edges_pos`). -/
theorem exp_box_hypotheses_hold : ([] : List ℂ) = [] := by
  obtain ⟨H1, H2, H3, H4, Hd⟩ := exp_box_edges_pos
  exact rect_empty_list (fun _ => True) Complex.exp Complex.exp Complex.exp Complex.exp
    (fun _ => 1) [] (fun _ _ => (Ccont_iff _).2 continuous_const)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩)
    (fun u => by simp [prodfac]) (fun z _ => Hd z) (fun z _ => Hd z)
    (fun z _ => Complex.exp_ne_zero z) (fun z _ => ⟨0, hasDerivAt_const z 1⟩)
    (fun z _ => by simp [Complex.exp_ne_zero])
    (-1) 1 (-1) 1 trivial trivial trivial trivial (fun _ hw => by simp at hw)
    H1 H2 H3 H4 (Mwit _ _) (Mwit _ _) (Mwit _ _) (Mwit _ _)

/-- ORACLE: spectral-theory/CRectStretch.v : exp_box_turning_zero.
The total turning of `exp` round the boundary of `[-1, 1]²` is `0`. -/
theorem exp_box_turning_zero :
    eturn Complex.exp Complex.exp ⟨1, -1⟩ ⟨1, 1⟩ + eturn Complex.exp Complex.exp ⟨1, 1⟩ ⟨-1, 1⟩ +
      eturn Complex.exp Complex.exp ⟨-1, 1⟩ ⟨-1, -1⟩ +
      eturn Complex.exp Complex.exp ⟨-1, -1⟩ ⟨1, -1⟩ = 0 := by
  obtain ⟨H1, H2, H3, H4, Hd⟩ := exp_box_edges_pos
  exact rect_no_winding (fun _ => True) Complex.exp Complex.exp (fun _ _ _ _ _ _ => trivial)
    (fun z _ => Hd z) (-1) 1 (-1) 1 trivial trivial trivial trivial H1 H2 H3 H4
    (Mwit _ _) (Mwit _ _) (Mwit _ _) (Mwit _ _)

end TDLean.Spectral.CRectStretch
