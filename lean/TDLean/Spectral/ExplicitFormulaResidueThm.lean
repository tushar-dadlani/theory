/-
  TDLean.Spectral.ExplicitFormulaResidueThm

  ORACLE: spectral-theory/ExplicitFormulaResidueThm.v

  WHAT THE ROCQ FILE PROVES. For an entire `h`, real `y > 0`, `a ∈ ℂ`, `c, U, T > 0`: the
  integral of `h(s) + y^s/(s − a)` around the `a`-centred rectangle
  `a + (c − iT → c + iT → −U + iT → −U − iT → c − iT)` is `2πi·y^a`
  (`residue_theorem_1pole`): the `h` part vanishes (`CauchyRectangle.rect_cauchy`) and the pole
  part is `ExplicitFormulaPoleZero.rect_residue_poleC`. Helpers `seg_add_sub`
  (`seg (a+P) (a+Q) u − a = seg P Q u`), `seg_int_is_pathint`, `pathint_split_hK` (the
  integral of `h + KpoleC` along an edge splits). All 4 Rocq results are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `KpoleC y a s = Cpw y s · (s − a)⁻¹`
  (`ExplicitFormulaPoleZero`), `Cpw y s = (y : ℂ)^s` for `y > 0`; `pathint`, `seg`, `seg'`,
  `seg_int` are `CPathIntegral`/`CSegInt`'s; `Cadd a (mkC c d)` is `a + ⟨c, d⟩`. Lean's
  `pathint` takes no continuity witness, so the witnesses `Hs1`–`Hs4` (and `Hf`, `Hp`, `Hs`)
  are dropped; `pathint_split_hK` keeps the two edge-continuity hypotheses it needs.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `residue_theorem_1pole_cpow`: for `y > 0` the integrand is `h s + (y : ℂ)^s/(s − a)` and
    the value `2πi·(y : ℂ)^a`.
  * `residue_theorem_1pole_eq_circleIntegral`: the rectangle integral equals
    `∮ z in C(a, R), (h z + KpoleC y a z)` for every `R > 0` (mathlib's Cauchy theorem and
    integral formula).

  FINDINGS. True as stated. The witnesses `Hs1`–`Hs4` and `CcontC h` are redundant
  (`residue_theorem_1pole_all`), and so is `0 < y` (Rocq's `Cpw y` is defined for every real
  `y`; `y > 0` matters only for reading it as `(y : ℂ)^s`). This is the residue theorem only
  for integrands `entire + y^s/(s − a)` (one simple pole, residue `y^a`): no zero of `ζ`, no
  `ζ'/ζ` and no explicit formula appears in any statement; the "Stage C" global input named
  in the header is not addressed. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegInt
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.PerronPower
import TDLean.Spectral.CauchyRectangle
import TDLean.Spectral.CTruncCauchy
import TDLean.Spectral.ExplicitFormulaPole01
import TDLean.Spectral.ExplicitFormulaPoleZero
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.ExplicitFormulaResidueThm

open Complex Metric TDLean.Spectral.CexpFull TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.PerronKernel
  TDLean.Spectral.ExplicitFormulaPoleZero

/-- ORACLE: spectral-theory/ExplicitFormulaResidueThm.v : seg_add_sub.
`seg (a + P) (a + Q) u − a = seg P Q u`. -/
theorem seg_add_sub (a P0 Q0 : ℂ) (u : ℝ) : seg (a + P0) (a + Q0) u - a = seg P0 Q0 u := by
  simp only [seg]; ring

/-- ORACLE: spectral-theory/ExplicitFormulaResidueThm.v : seg_int_is_pathint.
Definitional (no witnesses in Lean). -/
theorem seg_int_is_pathint (f : ℂ → ℂ) (P Q : ℂ) :
    seg_int f P Q = pathint (seg P Q) (seg' P Q) f 0 1 := rfl

/-- ORACLE: spectral-theory/ExplicitFormulaResidueThm.v : pathint_split_hK.
Along an edge, `∫ (h + y^s/(s−a)) = ∫ h + ∫ y^s/(s−a)` (both integrands continuous). -/
theorem pathint_split_hK (h : ℂ → ℂ) (y : ℝ) (a P Q : ℂ)
    (Hh : Ccont fun u => h (seg P Q u) * seg' P Q u)
    (Hk : Ccont fun u => KpoleC y a (seg P Q u) * seg' P Q u) :
    pathint (seg P Q) (seg' P Q) (fun s => h s + KpoleC y a s) 0 1
      = pathint (seg P Q) (seg' P Q) h 0 1 + pathint (seg P Q) (seg' P Q) (KpoleC y a) 0 1 := by
  have hh := (Ccont_iff _).1 Hh
  have hk := (Ccont_iff _).1 Hk
  have hs : Continuous fun u => (h (seg P Q u) + KpoleC y a (seg P Q u)) * seg' P Q u :=
    (hh.add hk).congr fun u => by simp only [Pi.add_apply]; ring
  rw [pathint_eq ((Ccont_iff _).2 hs), pathint_eq Hh, pathint_eq Hk,
    ← intervalIntegral.integral_add (hh.intervalIntegrable _ _) (hk.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => by ring

/-- The `KpoleC` edge integrand is continuous when the edge avoids the pole. -/
theorem continuous_KpoleC_edge (y : ℝ) (a P Q : ℂ) (H : ∀ u, seg P Q u - a ≠ 0) :
    Continuous fun u => KpoleC y a (seg P Q u) * seg' P Q u :=
  (((PerronPower.differentiable_Cpw y).continuous.comp (Ccont_seg P Q)).mul
    (((Ccont_seg P Q).sub continuous_const).inv₀ H)).mul (Ccont_seg' P Q)

/-- `residue_theorem_1pole` for every real `y`, entire `h`, with no witnesses. -/
theorem residue_theorem_1pole_all (h : ℂ → ℂ) (hh : Differentiable ℂ h) (y : ℝ) (a : ℂ)
    (c Uu T : ℝ) (Hc : 0 < c) (HU : 0 < Uu) (HT : 0 < T) :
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
    (Ccont_iff _).2 ((hh.continuous.comp (Ccont_seg P Q)).mul (Ccont_seg' P Q))
  have Hk : ∀ P Q : ℂ, (∀ u, seg P Q u ≠ 0) →
      Ccont fun u => KpoleC y a (seg (a + P) (a + Q) u) * seg' (a + P) (a + Q) u :=
    fun P Q H => (Ccont_iff _).2 (continuous_KpoleC_edge y a _ _ fun u => by
      rw [seg_add_sub]; exact H u)
  rw [pathint_split_hK h y a _ _ (Hh _ _) (Hk _ _ fun u => seg_ne0_v c (-T) T u Hc.ne'),
    pathint_split_hK h y a _ _ (Hh _ _) (Hk _ _ fun u => seg_ne0_h c (-Uu) T u HT.ne'),
    pathint_split_hK h y a _ _ (Hh _ _) (Hk _ _ fun u => seg_ne0_v (-Uu) T (-T) u (by linarith)),
    pathint_split_hK h y a _ _ (Hh _ _) (Hk _ _ fun u => seg_ne0_h (-Uu) c (-T) u (by linarith))]
  have HC := CauchyRectangle.rect_cauchy_of_differentiable hh (a + ⟨c, -T⟩) (a + ⟨c, T⟩)
    (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)
  have HP := rect_residue_poleC_all y a c Uu T Hc HU HT
  simp only [seg_int_is_pathint] at HC
  linear_combination HC + HP

/-- ORACLE: spectral-theory/ExplicitFormulaResidueThm.v : residue_theorem_1pole.
**Residue theorem, one simple pole**: for entire `h`, `y > 0`, the integral of
`h(s) + y^s/(s − a)` around the `a`-centred rectangle is `2πi·y^a`. (Rocq witnesses
`Hs1`–`Hs4` dropped; `Hcont`, `0 < y` unused: `residue_theorem_1pole_all`.) -/
theorem residue_theorem_1pole (h : ℂ → ℂ) (_Hcont : CcontC h)
    (Hhol : ∀ z, ∃ d, HasDerivAt h d z) (y : ℝ) (a : ℂ) (c Uu T : ℝ) (_Hy : 0 < y)
    (Hc : 0 < c) (HU : 0 < Uu) (HT : 0 < T) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩))
        (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1))
      = ⟨0, 2 * Real.pi⟩ * Cpw y a :=
  residue_theorem_1pole_all h (fun z => (Hhol z).choose_spec.differentiableAt) y a c Uu T
    Hc HU HT

/-! ## mathlib forms -/

/-- **mathlib form**: for `y > 0` and entire `h`, the rectangle integral of
`h s + (y : ℂ)^s/(s − a)` is `2πi·(y : ℂ)^a`. -/
theorem residue_theorem_1pole_cpow (h : ℂ → ℂ) (hh : Differentiable ℂ h) {y : ℝ} (Hy : 0 < y)
    (a : ℂ) (c Uu T : ℝ) (Hc : 0 < c) (HU : 0 < Uu) (HT : 0 < T) :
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
  rw [hK, residue_theorem_1pole_all h hh y a c Uu T Hc HU HT, Cpw_eq_cpow Hy]
  congr 1
  apply Complex.ext <;> simp

/-- The rectangle integral equals `∮ z in C(a, R), (h z + KpoleC y a z)` for every `R > 0`. -/
theorem residue_theorem_1pole_eq_circleIntegral (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (y : ℝ) (a : ℂ) (c Uu T R : ℝ) (Hc : 0 < c) (HU : 0 < Uu) (HT : 0 < T) (HR : 0 < R) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩))
        (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (fun s => h s + KpoleC y a s) 0 1))
      = ∮ z in C(a, R), (h z + KpoleC y a z) := by
  have hKc : ContinuousOn (KpoleC y a) (sphere a R) := fun z hz => by
    have hza : z - a ≠ 0 := fun h0 => by
      rw [mem_sphere, dist_eq_norm, h0, norm_zero] at hz; linarith
    exact (((PerronPower.differentiable_Cpw y).continuous.continuousAt).mul
      ((continuousAt_id.sub continuousAt_const).inv₀ hza)).continuousWithinAt
  rw [circleIntegral.integral_add (hh.continuous.continuousOn.circleIntegrable HR.le)
      (hKc.circleIntegrable HR.le),
    circleIntegral_eq_zero_of_differentiable_on_off_countable HR.le Set.countable_empty
      hh.continuous.continuousOn fun z _ => hh z,
    circleIntegral_KpoleC y a HR, residue_theorem_1pole_all h hh y a c Uu T Hc HU HT]
  apply Complex.ext <;> simp

end TDLean.Spectral.ExplicitFormulaResidueThm
