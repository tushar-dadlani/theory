/-
  TDLean.Spectral.CRectTurning

  ORACLE: spectral-theory/CRectTurning.v

  What the Rocq file proves. Along one edge `P → Q` with `F' = Fd` and `F ≠ 0` on the edge and
  the integrand `Fd/F · seg'` continuous (`M`), `∮_{[P,Q]} F'/F = (log‖F Q‖ − log‖F P‖) +
  i·eturn` (`edge_int`), where `eturn = eph 1 − eph 0` is the increment of the real phase
  `CArgPath.phfun` (seed `argseed (F P)` plus `∫₀ᵘ Im(F'/F · seg')`). On the rectangle, with
  the hypotheses of `CArgPrincipleRect.arg_principle_rect` (every point of `l` strictly
  inside), the four edge identities and the argument principle give `rect_split`, hence
  `eturn AB + eturn BD + eturn DE + eturn EA = 2π · #l` (`rect_turning_count`) and the
  telescoping of the log-moduli (`rect_logmod_zero`). Helpers: `prodfac_ne0_gen`, `seg_dR`,
  `seg_dI` (and primed forms), `Hq1e`, `Hq2e`, `edge_in_U`, `edge_Fd`, `edge_Fne_*`.

  Transcription. `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is `ContinuousAt`,
  `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `ln` is `Real.log`, `mkC x y` is `⟨x, y⟩`.
  Rocq's `eph`/`eturn` take the witness `M` (through `Hq2e`); Lean's `CArgPath.phfun` takes no
  continuity proof, so `eph F Fd P Q` and `eturn F Fd P Q` do not take `M` (same value). The
  rectangle's corners are `RA = x1+iy0`, `RB = x1+iy1`, `RD = x0+iy1`, `RE = x0+iy0`.

  Beyond Rocq. `eturn_eq_integral`: `eturn = ∫₀¹ Im(F'(seg u)/F(seg u) · seg' u) du`, with no
  hypotheses (the seed cancels identically, as the header says). `eturn_coe_angle`: modulo
  `2π`, `eturn ≡ arg (F Q) − arg (F P)` (mathlib's `Complex.arg`, `Real.Angle`).
  `rect_turning_count_filter`: with `l` only off the four lines (`CArgPrincipleFilter`), the
  four turnings sum to `2π · #(filter insideb l)`.

  Findings. All true as stated. `rect_logmod_zero` is vacuous as a consequence of the section
  hypotheses: it is the ring identity `(b−a)+(d−b)+(e−d)+(a−e) = 0`, proved here for every `F`
  and every rectangle with no hypotheses. The witnesses `M1`–`M4` are genuinely used (through
  `CArgPathInt`, which needs the integrand continuous on all of `ℝ`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CArgPathInt
import TDLean.Spectral.CArgPrincipleFilter

namespace TDLean.Spectral.CRectTurning

open Complex Set
open TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv TDLean.Spectral.CPathLift TDLean.Spectral.CArgPath
  TDLean.Spectral.CArgPathInt
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CArgPrincipleRect (Inside rectLoop edge_ne arg_principle_rect)
open TDLean.Spectral.CArgPrincipleFilter (OffLines insideb offlines_edge_ne
  arg_principle_rect_filter)

/-- ORACLE: spectral-theory/CRectTurning.v : Rle_0_1'. -/
theorem Rle_0_1' : (0 : ℝ) ≤ 1 := zero_le_one

/-- ORACLE: spectral-theory/CRectTurning.v : prodfac_ne0_gen.
`prodfac l z ≠ 0` when `z` is none of the roots. -/
theorem prodfac_ne0_gen (l : List ℂ) (z : ℂ) (H : ∀ w ∈ l, z - w ≠ 0) : prodfac l z ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons r l ih =>
    exact mul_ne_zero (H r List.mem_cons_self)
      (ih fun w hw => H w (List.mem_cons_of_mem _ hw))

/-! ## One edge -/

/-- ORACLE: spectral-theory/CRectTurning.v : seg_dR. -/
theorem seg_dR (P Q : ℂ) (u : ℝ) :
    HasDerivAt (fun s => (seg P Q s).re) (seg' P Q u).re u := by
  simpa using reCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_seg P Q u)

/-- ORACLE: spectral-theory/CRectTurning.v : seg_dI. -/
theorem seg_dI (P Q : ℂ) (u : ℝ) :
    HasDerivAt (fun s => (seg P Q s).im) (seg' P Q u).im u := by
  simpa using imCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_seg P Q u)

/-- ORACLE: spectral-theory/CRectTurning.v : seg_dR'. -/
theorem seg_dR' (P Q : ℂ) (u : ℝ) (_hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (seg P Q s).re) (seg' P Q u).re u := seg_dR P Q u

/-- ORACLE: spectral-theory/CRectTurning.v : seg_dI'. -/
theorem seg_dI' (P Q : ℂ) (u : ℝ) (_hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (seg P Q s).im) (seg' P Q u).im u := seg_dI P Q u

/-- ORACLE: spectral-theory/CRectTurning.v : Hq1e. The real part of the integrand is
continuous on `[0, 1]`, by the witness `M`. -/
theorem Hq1e (F Fd : ℂ → ℂ) (P Q : ℂ)
    (M : Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u) :
    ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (q1 F Fd (seg P Q) (seg' P Q)) u :=
  fun _ _ => (Complex.continuous_re.comp ((Ccont_iff _).1 M)).continuousAt

/-- ORACLE: spectral-theory/CRectTurning.v : Hq2e. -/
theorem Hq2e (F Fd : ℂ → ℂ) (P Q : ℂ)
    (M : Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u) :
    ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (q2 F Fd (seg P Q) (seg' P Q)) u :=
  fun _ _ => (Complex.continuous_im.comp ((Ccont_iff _).1 M)).continuousAt

/-- ORACLE: spectral-theory/CRectTurning.v : eph. The phase along the edge `P → Q`
(`argseed (F P) + ∫₀ᵘ Im(F'/F · seg')`; Rocq's witness `M` is not needed). -/
noncomputable def eph (F Fd : ℂ → ℂ) (P Q : ℂ) : ℝ → ℝ :=
  phfun F Fd (seg P Q) (seg' P Q) Rle_0_1'

/-- ORACLE: spectral-theory/CRectTurning.v : eturn. The turning along the edge. -/
noncomputable def eturn (F Fd : ℂ → ℂ) (P Q : ℂ) : ℝ := eph F Fd P Q 1 - eph F Fd P Q 0

/-- Beyond Rocq: the turning is seed-free, `eturn = ∫₀¹ Im(F'(seg u)/F(seg u) · seg' u) du`,
with no hypotheses. -/
theorem eturn_eq_integral (F Fd : ℂ → ℂ) (P Q : ℂ) :
    eturn F Fd P Q = ∫ u in (0 : ℝ)..1, (Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u).im := by
  simp only [eturn, eph, phfun, primitive_at_a, add_sub_add_left_eq_sub, sub_zero]
  rw [primitive_eq_integral _ Rle_0_1' 1 ⟨zero_le_one, le_rfl⟩]
  rfl

/-- ORACLE: spectral-theory/CRectTurning.v : edge_int.
`∮_{[P,Q]} F'/F = (log‖F Q‖ − log‖F P‖) + i · eturn`. -/
theorem edge_int (F Fd : ℂ → ℂ) (P Q : ℂ)
    (HFd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u))
    (HFne : ∀ u ∈ Icc (0 : ℝ) 1, F (seg P Q u) ≠ 0)
    (M : Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u) :
    pathint (seg P Q) (seg' P Q) (fun z => Fd z * (F z)⁻¹) 0 1 =
      ⟨Real.log ‖F Q‖ - Real.log ‖F P‖, eturn F Fd P Q⟩ := by
  have Hf := (Ccont_iff _).1 M
  apply Complex.ext
  · rw [path_logderiv_mod F Fd (seg P Q) (seg' P Q) Rle_0_1'
      (fun u _ => hasDerivAt_seg P Q u) HFd HFne (Hq1e F Fd P Q M) (Hq2e F Fd P Q M) Hf,
      seg_0, seg_1]
  · rw [path_logderiv_int F Fd (seg P Q) (seg' P Q) Rle_0_1' (Hq1e F Fd P Q M)
      (Hq2e F Fd P Q M) Hf]
    rfl

/-- Beyond Rocq: modulo `2π` the turning is the change of mathlib's principal argument,
`eturn ≡ arg (F Q) − arg (F P)`. -/
theorem eturn_coe_angle (F Fd : ℂ → ℂ) (P Q : ℂ)
    (HFd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u))
    (HFne : ∀ u ∈ Icc (0 : ℝ) 1, F (seg P Q u) ≠ 0)
    (M : Ccont fun u => Fd (seg P Q u) * (F (seg P Q u))⁻¹ * seg' P Q u) :
    (eturn F Fd P Q : Real.Angle) = (arg (F Q) : Real.Angle) - (arg (F P) : Real.Angle) := by
  have h1 := phfun_coe_angle F Fd (seg P Q) (seg' P Q) Rle_0_1' (Hq1e F Fd P Q M)
    (Hq2e F Fd P Q M) HFne (fun u _ => hasDerivAt_seg P Q u) HFd 1 ⟨zero_le_one, le_rfl⟩
  have h0 := phfun_coe_angle F Fd (seg P Q) (seg' P Q) Rle_0_1' (Hq1e F Fd P Q M)
    (Hq2e F Fd P Q M) HFne (fun u _ => hasDerivAt_seg P Q u) HFd 0 ⟨le_rfl, zero_le_one⟩
  rw [seg_1] at h1; rw [seg_0] at h0
  simp only [eturn, eph]; rw [Real.Angle.coe_sub, h1, h0]

/-! ## The rectangle -/

/-- ORACLE: spectral-theory/CRectTurning.v : edge_in_U. -/
theorem edge_in_U (U : ℂ → Prop) (HU : Convex U) (P Q : ℂ) (HP : U P) (HQ : U Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, U (seg P Q u) := fun u hu => HU P Q HP HQ u ⟨hu.1, hu.2⟩

/-- ORACLE: spectral-theory/CRectTurning.v : edge_Fd. -/
theorem edge_Fd (U : ℂ → Prop) (HU : Convex U) (F Fd : ℂ → ℂ)
    (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z) (P Q : ℂ) (HP : U P) (HQ : U Q) :
    ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (Fd (seg P Q u)) (seg P Q u) :=
  fun u hu => HFdU _ (edge_in_U U HU P Q HP HQ u hu)

/-- `F = prodfac l · G` does not vanish on an edge in `U` (where `G ≠ 0`) missing `l`. -/
theorem edge_Fne (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ) (l : List ℂ)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0) (P Q : ℂ) (HP : U P)
    (HQ : U Q) (Hoff : ∀ w ∈ l, ∀ u : ℝ, seg P Q u - w ≠ 0) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg P Q u) ≠ 0 := fun u hu => by
  rw [Hfac]
  exact mul_ne_zero (prodfac_ne0_gen l _ fun w hw => Hoff w hw u)
    (HGne _ (edge_in_U U HU P Q HP HQ u hu))

/-- ORACLE: spectral-theory/CRectTurning.v : edge_Fne_AB. -/
theorem edge_Fne_AB (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) ≠ 0 :=
  edge_Fne U HU F G l Hfac HGne _ _ HUA HUB fun w hw u => (edge_ne _ _ _ _ w (Hin w hw) u).1

/-- ORACLE: spectral-theory/CRectTurning.v : edge_Fne_BD. -/
theorem edge_Fne_BD (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) ≠ 0 :=
  edge_Fne U HU F G l Hfac HGne _ _ HUB HUD fun w hw u => (edge_ne _ _ _ _ w (Hin w hw) u).2.1

/-- ORACLE: spectral-theory/CRectTurning.v : edge_Fne_DE. -/
theorem edge_Fne_DE (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩) (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) ≠ 0 :=
  edge_Fne U HU F G l Hfac HGne _ _ HUD HUE fun w hw u =>
    (edge_ne _ _ _ _ w (Hin w hw) u).2.2.1

/-- ORACLE: spectral-theory/CRectTurning.v : edge_Fne_EA. -/
theorem edge_Fne_EA (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (HU : Convex U) (F G : ℂ → ℂ)
    (l : List ℂ) (Hfac : ∀ u, F u = prodfac l u * G u) (HGne : ∀ z, U z → G z ≠ 0)
    (HUE : U ⟨x0, y0⟩) (HUA : U ⟨x1, y0⟩) (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    ∀ u ∈ Icc (0 : ℝ) 1, F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) ≠ 0 :=
  edge_Fne U HU F G l Hfac HGne _ _ HUE HUA fun w hw u =>
    (edge_ne _ _ _ _ w (Hin w hw) u).2.2.2

/-- ORACLE: spectral-theory/CRectTurning.v : rect_split.
The argument principle with each edge split into log-modulus change and turning. -/
theorem rect_split (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ)
    (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u) :
    (⟨Real.log ‖F ⟨x1, y1⟩‖ - Real.log ‖F ⟨x1, y0⟩‖, eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩⟩ : ℂ) +
      (⟨Real.log ‖F ⟨x0, y1⟩‖ - Real.log ‖F ⟨x1, y1⟩‖, eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩⟩ +
      (⟨Real.log ‖F ⟨x0, y0⟩‖ - Real.log ‖F ⟨x0, y1⟩‖, eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩⟩ +
      ⟨Real.log ‖F ⟨x1, y0⟩‖ - Real.log ‖F ⟨x0, y0⟩‖, eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩⟩)) =
      ((l.length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  rw [← edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUA HUB)
      (edge_Fne_AB x0 x1 y0 y1 U HU F G l Hfac HGne HUA HUB Hin) M1,
    ← edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUB HUD)
      (edge_Fne_BD x0 x1 y0 y1 U HU F G l Hfac HGne HUB HUD Hin) M2,
    ← edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUD HUE)
      (edge_Fne_DE x0 x1 y0 y1 U HU F G l Hfac HGne HUD HUE Hin) M3,
    ← edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUE HUA)
      (edge_Fne_EA x0 x1 y0 y1 U HU F G l Hfac HGne HUE HUA Hin) M4]
  exact arg_principle_rect x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO HUA HUB HUD HUE Hfac HFdU
    HGdU HGne Hhol Hhag Hin

/-- ORACLE: spectral-theory/CRectTurning.v : rect_turning_count.
The four edge turnings sum to `2π · #l` (every point of `l` strictly inside). -/
theorem rect_turning_count (x0 x1 y0 y1 : ℝ) (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ)
    (l : List ℂ) (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u) :
    eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩ + eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩ +
      eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩ + eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩ =
      2 * Real.pi * l.length :=
  (CPolarPath.count_eq_phase l.length _ _ _ _ _ _ _ _
    (rect_split x0 x1 y0 y1 U F G Fd Gd h l Hcont HU HO HUA HUB HUD HUE Hfac HFdU HGdU HGne
      Hhol Hhag Hin M1 M2 M3 M4)).1

/-- ORACLE: spectral-theory/CRectTurning.v : rect_logmod_zero.
The four log-modulus changes telescope to `0`. Finding: a ring identity, true for every `F`
and every rectangle; Rocq's section hypotheses are not needed and are dropped. -/
theorem rect_logmod_zero (x0 x1 y0 y1 : ℝ) (F : ℂ → ℂ) :
    (Real.log ‖F ⟨x1, y1⟩‖ - Real.log ‖F ⟨x1, y0⟩‖) +
      (Real.log ‖F ⟨x0, y1⟩‖ - Real.log ‖F ⟨x1, y1⟩‖) +
      (Real.log ‖F ⟨x0, y0⟩‖ - Real.log ‖F ⟨x0, y1⟩‖) +
      (Real.log ‖F ⟨x1, y0⟩‖ - Real.log ‖F ⟨x0, y0⟩‖) = 0 := by ring

/-- Beyond Rocq: with `l` only off the four lines of a genuine box, the four turnings sum to
`2π · #(filter insideb l)` (the points outside contribute nothing). -/
theorem rect_turning_count_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ)
    (l : List ℂ) (Hcont : CcontC h) (HU : Convex U) (HO : Open U)
    (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFdU : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGdU : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w)
    (M1 : Ccont fun u => Fd (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u) * (F (seg ⟨x1, y0⟩ ⟨x1, y1⟩ u))⁻¹ *
      seg' ⟨x1, y0⟩ ⟨x1, y1⟩ u)
    (M2 : Ccont fun u => Fd (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u) * (F (seg ⟨x1, y1⟩ ⟨x0, y1⟩ u))⁻¹ *
      seg' ⟨x1, y1⟩ ⟨x0, y1⟩ u)
    (M3 : Ccont fun u => Fd (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u) * (F (seg ⟨x0, y1⟩ ⟨x0, y0⟩ u))⁻¹ *
      seg' ⟨x0, y1⟩ ⟨x0, y0⟩ u)
    (M4 : Ccont fun u => Fd (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u) * (F (seg ⟨x0, y0⟩ ⟨x1, y0⟩ u))⁻¹ *
      seg' ⟨x0, y0⟩ ⟨x1, y0⟩ u) :
    eturn F Fd ⟨x1, y0⟩ ⟨x1, y1⟩ + eturn F Fd ⟨x1, y1⟩ ⟨x0, y1⟩ +
      eturn F Fd ⟨x0, y1⟩ ⟨x0, y0⟩ + eturn F Fd ⟨x0, y0⟩ ⟨x1, y0⟩ =
      2 * Real.pi * (l.filter (insideb x0 x1 y0 y1)).length := by
  have Hne := fun P Q (HP : U P) (HQ : U Q) (k : ∀ w ∈ l, ∀ u : ℝ, seg P Q u - w ≠ 0) =>
    edge_Fne U HU F G l Hfac HGne P Q HP HQ k
  have H := arg_principle_rect_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO HUA HUB
    HUD HUE Hfac HFdU HGdU HGne Hhol Hhag Hoff
  simp only [rectLoop] at H
  rw [edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUA HUB)
      (Hne _ _ HUA HUB fun w hw u => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).1) M1,
    edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUB HUD)
      (Hne _ _ HUB HUD fun w hw u => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.1) M2,
    edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUD HUE)
      (Hne _ _ HUD HUE fun w hw u => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.2.1) M3,
    edge_int F Fd _ _ (edge_Fd U HU F Fd HFdU _ _ HUE HUA)
      (Hne _ _ HUE HUA fun w hw u => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.2.2) M4] at H
  exact (CPolarPath.count_eq_phase _ _ _ _ _ _ _ _ _ H).1

end TDLean.Spectral.CRectTurning
