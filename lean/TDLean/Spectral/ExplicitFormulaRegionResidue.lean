/-
  TDLean.Spectral.ExplicitFormulaRegionResidue

  ORACLE: spectral-theory/ExplicitFormulaRegionResidue.v

  WHAT IS PROVED. The residue theorem for one simple pole with a holomorphic part that is
  holomorphic only on a convex open region `U` (not entire). (1) `rect_cauchy_region`: for `h`
  continuous and holomorphic on a convex open `U`, the boundary integral of `h` around any
  quadrilateral `P0 → P1 → P2 → P3 → P0` with corners in `U` vanishes (two triangles from
  `CPrimConv.tri_int_conv_all`, the diagonal cancelling). (2) `residue_theorem_1pole_region`:
  if `U` contains the four corners of the `a`-centred rectangle
  `a + (c − iT → c + iT → −U + iT → −U − iT → c − iT)`, the rectangle integral of
  `h(s) + y^s/(s − a)` is `2πi·y^a`. Both Rocq results are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `KpoleC y a s = Cpw y s · (s − a)⁻¹`, `Cpw y s = (y : ℂ)^s`
  for `y > 0`; `pathint`, `seg`, `seg'`, `seg_int` are `CPathIntegral`/`CSegInt`'s; `tri_int`
  is `CTriangle.tri_int`; `Convex`/`Open` are `CPrimConv`'s (`Convex ℝ`, `IsOpen` via
  `Convex_iff`, `Open_iff`). Lean's `pathint` takes no witness, so `Hs1`–`Hs4` are dropped.

  MATHLIB IDENTIFICATIONS. `residue_theorem_1pole_region_cpow` states the result with mathlib's
  `(y : ℂ)^s / (s − a)` and value `2πi·(y : ℂ)^a`, over `Convex ℝ U`, `IsOpen U`,
  `DifferentiableOn ℂ h U`.

  FINDINGS. True as stated, not vacuous. `Open U` is not used (`rect_cauchy_region'`; Goursat
  on a convex set needs only holomorphy on it), and `0 < y` is not used (Rocq's `Cpw y` is
  defined for every real `y`). This is the residue theorem for integrands
  `h + y^s/(s − a)` with `h` holomorphic near the rectangle: no zero of `ζ`, no `ζ'/ζ` and no
  explicit formula appears in any statement. The header's "Stage C" inputs (a clamp of
  `−ζ'/ζ`, its holomorphy off the zeros, growth bounds on the far edges) are not addressed.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.ExplicitFormulaResidueThm

namespace TDLean.Spectral.ExplicitFormulaRegionResidue

open Complex Metric TDLean.Spectral.CexpFull TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.PerronKernel
  TDLean.Spectral.ExplicitFormulaPoleZero TDLean.Spectral.ExplicitFormulaResidueThm
  TDLean.Spectral.CTriangle TDLean.Spectral.CPrimConv

/-- `rect_cauchy_region` without `Open U`. -/
theorem rect_cauchy_region' (U : ℂ → Prop) (HU : Convex U) (h : ℂ → ℂ) (Hcont : CcontC h)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (P0 P1 P2 P3 : ℂ) (H0 : U P0) (H1 : U P1)
    (H2 : U P2) (H3 : U P3) :
    seg_int h P0 P1 + (seg_int h P1 P2 + (seg_int h P2 P3 + seg_int h P3 P0)) = 0 := by
  have G1 := tri_int_conv_all' U HU h Hcont P0 P1 P2 H0 H1 H2 Hhol
  have G2 := tri_int_conv_all' U HU h Hcont P0 P2 P3 H0 H2 H3 Hhol
  have hc := continuous_seg_of_CcontC Hcont
  rw [tri_int_eq_seg_int _ _ _ _ (hc _ _) (hc _ _) (hc _ _)] at G1 G2
  have hrev : seg_int h P2 P0 = -seg_int h P0 P2 := by
    rw [seg_int_eq (hc _ _), seg_int_eq (hc _ _)]
    exact seg_reverse h P0 P2
  rw [hrev] at G1
  linear_combination G1 + G2

/-- ORACLE: spectral-theory/ExplicitFormulaRegionResidue.v : rect_cauchy_region.
Cauchy for a quadrilateral with corners in a convex open region where `h` is holomorphic
(`Open U` unused: `rect_cauchy_region'`). -/
theorem rect_cauchy_region (U : ℂ → Prop) (HU : Convex U) (_HO : Open U) (h : ℂ → ℂ)
    (Hcont : CcontC h) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (P0 P1 P2 P3 : ℂ)
    (H0 : U P0) (H1 : U P1) (H2 : U P2) (H3 : U P3) :
    seg_int h P0 P1 + (seg_int h P1 P2 + (seg_int h P2 P3 + seg_int h P3 P0)) = 0 :=
  rect_cauchy_region' U HU h Hcont Hhol P0 P1 P2 P3 H0 H1 H2 H3

/-- `residue_theorem_1pole_region` for every real `y`, without `Open U`. -/
theorem residue_theorem_1pole_region' (U : ℂ → Prop) (HU : Convex U) (h : ℂ → ℂ)
    (Hcont : CcontC h) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (y : ℝ) (a : ℂ)
    (c Uu T : ℝ) (Hc : 0 < c) (HUu : 0 < Uu) (HT : 0 < T)
    (HUa1 : U (a + ⟨c, -T⟩)) (HUa2 : U (a + ⟨c, T⟩)) (HUa3 : U (a + ⟨-Uu, T⟩))
    (HUa4 : U (a + ⟨-Uu, -T⟩)) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩))
        (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1))
      = ⟨0, 2 * Real.pi⟩ * Cpw y a := by
  have Hh : ∀ P Q : ℂ, Ccont fun u => h (seg P Q u) * seg' P Q u := fun P Q =>
    (Ccont_iff _).2 ((continuous_seg_of_CcontC Hcont P Q).mul (Ccont_seg' P Q))
  have Hk : ∀ P Q : ℂ, (∀ u, seg P Q u ≠ 0) →
      Ccont fun u => KpoleC y a (seg (a + P) (a + Q) u) * seg' (a + P) (a + Q) u :=
    fun P Q H => (Ccont_iff _).2 (continuous_KpoleC_edge y a _ _ fun u => by
      rw [seg_add_sub]; exact H u)
  rw [pathint_split_hK h y a _ _ (Hh _ _) (Hk _ _ fun u => seg_ne0_v c (-T) T u Hc.ne'),
    pathint_split_hK h y a _ _ (Hh _ _) (Hk _ _ fun u => seg_ne0_h c (-Uu) T u HT.ne'),
    pathint_split_hK h y a _ _ (Hh _ _)
      (Hk _ _ fun u => seg_ne0_v (-Uu) T (-T) u (by linarith)),
    pathint_split_hK h y a _ _ (Hh _ _)
      (Hk _ _ fun u => seg_ne0_h (-Uu) c (-T) u (by linarith))]
  have HC := rect_cauchy_region' U HU h Hcont Hhol _ _ _ _ HUa1 HUa2 HUa3 HUa4
  have HP := rect_residue_poleC_all y a c Uu T Hc HUu HT
  simp only [seg_int_is_pathint] at HC
  linear_combination HC + HP

/-- ORACLE: spectral-theory/ExplicitFormulaRegionResidue.v : residue_theorem_1pole_region.
**Residue theorem, one simple pole, region form**: for `h` continuous and holomorphic on a
convex open `U` containing the corners of the `a`-centred rectangle, the rectangle integral of
`h(s) + y^s/(s − a)` is `2πi·y^a`. (Witnesses `Hs1`–`Hs4` dropped; `Open U` and `0 < y` are
unused: `residue_theorem_1pole_region'`.) -/
theorem residue_theorem_1pole_region (U : ℂ → Prop) (HU : Convex U) (_HO : Open U)
    (h : ℂ → ℂ) (Hcont : CcontC h) (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (y : ℝ) (a : ℂ)
    (c Uu T : ℝ) (_Hy : 0 < y) (Hc : 0 < c) (HUu : 0 < Uu) (HT : 0 < T)
    (HUa1 : U (a + ⟨c, -T⟩)) (HUa2 : U (a + ⟨c, T⟩)) (HUa3 : U (a + ⟨-Uu, T⟩))
    (HUa4 : U (a + ⟨-Uu, -T⟩)) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩))
        (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1))
      = ⟨0, 2 * Real.pi⟩ * Cpw y a :=
  residue_theorem_1pole_region' U HU h Hcont Hhol y a c Uu T Hc HUu HT HUa1 HUa2 HUa3 HUa4

/-- **mathlib form**: for `h` continuous, holomorphic on a convex `V ⊆ ℂ` containing the
rectangle's corners, and `y > 0`, the rectangle integral of `h s + (y : ℂ)^s/(s − a)` is
`2πi·(y : ℂ)^a`. -/
theorem residue_theorem_1pole_region_cpow {V : Set ℂ} (hV : _root_.Convex ℝ V) (hO : IsOpen V)
    (h : ℂ → ℂ) (hc : Continuous h) (hh : DifferentiableOn ℂ h V) {y : ℝ} (Hy : 0 < y)
    (a : ℂ) (c Uu T : ℝ) (Hc : 0 < c) (HUu : 0 < Uu) (HT : 0 < T)
    (HUa1 : a + ⟨c, -T⟩ ∈ V) (HUa2 : a + ⟨c, T⟩ ∈ V) (HUa3 : a + ⟨-Uu, T⟩ ∈ V)
    (HUa4 : a + ⟨-Uu, -T⟩ ∈ V) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩))
        (fun s => h s + (y : ℂ) ^ s / (s - a)) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (fun s => h s + (y : ℂ) ^ s / (s - a)) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (fun s => h s + (y : ℂ) ^ s / (s - a)) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (fun s => h s + (y : ℂ) ^ s / (s - a)) 0 1))
      = 2 * Real.pi * I * (y : ℂ) ^ a := by
  have hK : (fun s : ℂ => h s + (y : ℂ) ^ s / (s - a)) = fun s => h s + KpoleC y a s :=
    funext fun s => by rw [KpoleC_eq_cpow Hy]
  rw [hK, residue_theorem_1pole_region' (· ∈ V) ((Convex_iff V).2 hV) h
    (CcontC_of_continuous hc)
    (fun z hz => ⟨_, ((hh z hz).differentiableAt (hO.mem_nhds hz)).hasDerivAt⟩)
    y a c Uu T Hc HUu HT HUa1 HUa2 HUa3 HUa4, Cpw_eq_cpow Hy]
  congr 1
  apply Complex.ext <;> simp

end TDLean.Spectral.ExplicitFormulaRegionResidue
