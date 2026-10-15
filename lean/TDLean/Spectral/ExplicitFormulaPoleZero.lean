/-
  TDLean.Spectral.ExplicitFormulaPoleZero

  ORACLE: spectral-theory/ExplicitFormulaPoleZero.v

  WHAT THE ROCQ FILE PROVES. The contour computation of `ExplicitFormulaMainTerm` with the
  pole at an arbitrary complex `a`: the kernel `KpoleC y a s = y^s/(s − a)` integrated around
  the `a`-centred rectangle `a + (c − iT → c + iT → −U + iT → −U − iT → c − iT)`
  (`c, U, T > 0`, `y > 0`) gives `2πi·y^a` (`rect_residue_poleC`). Mechanism: `seg_shiftC`,
  `segp_shiftC`, `shift_back` (translation by `a` is pointwise on the segment parameter) and
  `edge_shiftC` (`∫_{[P,Q]} y^s/(s−a) = y^a·∫_{[P−a,Q−a]} y^w/w`, via `Cpw_split`), reducing
  to `PerronKernel.perron_rect_residue`. All 5 Rocq results and the definition `KpoleC` are
  ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). As in `ExplicitFormulaMainTerm`: `Cpw` is `CexpFull.Cpw`,
  `Cinv` is `⁻¹`, `Ccont` is `CIntegral2.Ccont`, `pathint`, `seg`, `seg'` are
  `CPathIntegral`'s, `Cadd a (mkC c d)` is `a + ⟨c, d⟩`, `mkC 0 (2π)` is `⟨0, 2π⟩`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `KpoleC_eq_cpow`: for `y > 0`, `KpoleC y a s = (y : ℂ) ^ s / (s − a)`.
  * `rect_residue_poleC_eq_circleIntegral`: the rectangle integral equals
    `∮ z in C(a, R), KpoleC y a z` for every `R > 0` (mathlib's Cauchy integral formula,
    `DifferentiableOn.circleIntegral_sub_inv_smul`); `rect_residue_poleC_cpow` is the `cpow`
    form `2πi·(y : ℂ)^a`.
  * `K1_eq_KpoleC`, `rect_residue_pole1_of_poleC`: `ExplicitFormulaMainTerm`'s kernel and
    result are the case `a = 1` (rectangle `1 + [−(U+1), c−1] × [−T, T]`).

  FINDINGS. True as stated. The eight continuity witnesses of `rect_residue_poleC` are
  unnecessary (`rect_residue_poleC_all`: the shifted edges avoid `0`), and so is `0 < y`
  (Rocq's `Cpw y` is `exp (s · ln y)` for every real `y`, and `Cpw_split` holds for all `y`);
  `y > 0` matters only for reading `Cpw y a` as `(y : ℂ) ^ a`. The file computes the residue of
  `y^s/(s − a)` only: no zero of `ζ`, no `ζ'/ζ` and no explicit formula appears in any
  statement (the "per-zero term" reading is the header's). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.ExplicitFormulaMainTerm
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.ExplicitFormulaPoleZero

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.PerronPower TDLean.Spectral.PerronKernel

/-- ORACLE (definition): spectral-theory/ExplicitFormulaPoleZero.v : KpoleC.
The Perron kernel with a complex pole `a`: `y^s · (s − a)⁻¹`. -/
noncomputable def KpoleC (y : ℝ) (a s : ℂ) : ℂ := Cpw y s * (s - a)⁻¹

/-- For `y > 0`, `KpoleC y a s = (y : ℂ) ^ s / (s − a)`. -/
theorem KpoleC_eq_cpow {y : ℝ} (hy : 0 < y) (a s : ℂ) :
    KpoleC y a s = (y : ℂ) ^ s / (s - a) := by
  rw [KpoleC, Cpw_eq_cpow hy, div_eq_mul_inv]

/-- ORACLE: spectral-theory/ExplicitFormulaPoleZero.v : seg_shiftC. -/
theorem seg_shiftC (a P Q : ℂ) (u : ℝ) : seg P Q u = seg (P - a) (Q - a) u + a := by
  simp only [seg]; ring

/-- ORACLE: spectral-theory/ExplicitFormulaPoleZero.v : segp_shiftC. -/
theorem segp_shiftC (a P Q : ℂ) (u : ℝ) : seg' P Q u = seg' (P - a) (Q - a) u := by
  simp only [seg']; ring

/-- ORACLE: spectral-theory/ExplicitFormulaPoleZero.v : shift_back. -/
theorem shift_back (a P0 : ℂ) : P0 = a + P0 - a := by ring

/-- Rocq's componentwise integral commutes with a constant factor on continuous integrands. -/
theorem Cintf_const_mul (k : ℂ) (g : ℝ → ℂ) (hg : Continuous g) (a b : ℝ) :
    Cintf (fun u => k * g u) a b = k * Cintf g a b := by
  have hc : Continuous fun u => k * g u := continuous_const.mul hg
  rw [Cintf_eq_of_intervalIntegrable (hc.intervalIntegrable a b),
    Cintf_eq_of_intervalIntegrable (hg.intervalIntegrable a b)]
  exact intervalIntegral.integral_const_mul k g

/-- The integrand identity behind `edge_shiftC` (every real `y`). -/
theorem KpoleC_integrand_shift (y : ℝ) (a P Q : ℂ) (u : ℝ) :
    KpoleC y a (seg P Q u) * seg' P Q u
      = Cpw y a * (Cpw y (seg (P - a) (Q - a) u) * (seg (P - a) (Q - a) u)⁻¹
          * seg' (P - a) (Q - a) u) := by
  rw [KpoleC, seg_shiftC a P Q u, segp_shiftC a P Q u, add_sub_cancel_right, Cpw_split]
  ring

/-- `edge_shiftC` with the one witness that matters: continuity of the shifted integrand. -/
theorem edge_shiftC_of_continuous (y : ℝ) (a P Q : ℂ)
    (Hg : Continuous fun u => Kperron y (seg (P - a) (Q - a) u) * seg' (P - a) (Q - a) u) :
    pathint (seg P Q) (seg' P Q) (KpoleC y a) 0 1
      = Cpw y a * pathint (seg (P - a) (Q - a)) (seg' (P - a) (Q - a)) (Kperron y) 0 1 := by
  unfold pathint
  rw [← Cintf_const_mul _ _ Hg]
  congr 1
  funext u
  rw [KpoleC_integrand_shift, Kperron]

/-- `edge_shiftC` when the shifted segment avoids `0` (no witnesses, every real `y`). -/
theorem edge_shiftC_all (y : ℝ) (a P Q : ℂ) (H0 : ∀ u, seg (P - a) (Q - a) u ≠ 0) :
    pathint (seg P Q) (seg' P Q) (KpoleC y a) 0 1
      = Cpw y a * pathint (seg (P - a) (Q - a)) (seg' (P - a) (Q - a)) (Kperron y) 0 1 :=
  edge_shiftC_of_continuous y a P Q ((Ccont_iff _).1 (Ccont_Kperron_edge y _ _ H0))

/-- ORACLE: spectral-theory/ExplicitFormulaPoleZero.v : edge_shiftC.
`∫_{[P,Q]} y^s/(s−a) = y^a · ∫_{[P−a,Q−a]} y^w/w` (`Hf` and `0 < y` are unused). -/
theorem edge_shiftC (y : ℝ) (a P Q P' Q' : ℂ)
    (_Hf : Ccont fun u => KpoleC y a (seg P Q u) * seg' P Q u)
    (Hg : Ccont fun u => Cpw y (seg P' Q' u) * (seg P' Q' u)⁻¹ * seg' P' Q' u)
    (_Hy : 0 < y) (HP : P' = P - a) (HQ : Q' = Q - a) :
    pathint (seg P Q) (seg' P Q) (KpoleC y a) 0 1
      = Cpw y a * pathint (seg P' Q') (seg' P' Q') (fun z => Cpw y z * z⁻¹) 0 1 := by
  subst HP HQ
  exact edge_shiftC_of_continuous y a P Q ((Ccont_iff _).1 Hg)

/-- `rect_residue_poleC` for every real `y`, with no continuity witnesses. -/
theorem rect_residue_poleC_all (y : ℝ) (a : ℂ) (c Uu T : ℝ) (Hc : 0 < c) (HU : 0 < Uu)
    (HT : 0 < T) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (KpoleC y a) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (KpoleC y a) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (KpoleC y a) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (KpoleC y a) 0 1))
      = ⟨0, 2 * Real.pi⟩ * Cpw y a := by
  have hs : ∀ P Q : ℂ, (∀ u, seg P Q u ≠ 0) → ∀ u, seg (a + P - a) (a + Q - a) u ≠ 0 :=
    fun P Q h u => by simpa only [add_sub_cancel_left] using h u
  rw [edge_shiftC_all y a _ _ (hs _ _ fun u => seg_ne0_v c (-T) T u Hc.ne'),
    edge_shiftC_all y a _ _ (hs _ _ fun u => seg_ne0_h c (-Uu) T u HT.ne'),
    edge_shiftC_all y a _ _ (hs _ _ fun u => seg_ne0_v (-Uu) T (-T) u (by linarith)),
    edge_shiftC_all y a _ _ (hs _ _ fun u => seg_ne0_h (-Uu) c (-T) u (by linarith))]
  simp only [add_sub_cancel_left]
  rw [← mul_add, ← mul_add, ← mul_add, perron_rect_residue_all y c Uu T Hc HU HT, mul_comm]

/-- ORACLE: spectral-theory/ExplicitFormulaPoleZero.v : rect_residue_poleC.
**`∮ y^s/(s−a) = 2πi·y^a`** around the `a`-centred rectangle
`a + (c − iT → c + iT → −U + iT → −U − iT → c − iT)`, `c, U, T > 0`. (`0 < y` and the eight
witnesses are unused: `rect_residue_poleC_all`.) -/
theorem rect_residue_poleC (y : ℝ) (a : ℂ) (c Uu T : ℝ) (_Hy : 0 < y) (Hc : 0 < c)
    (HU : 0 < Uu) (HT : 0 < T)
    (_Hf1 : Ccont fun u => KpoleC y a (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩) u)
      * seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩) u)
    (_Hf2 : Ccont fun u => KpoleC y a (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩) u)
      * seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩) u)
    (_Hf3 : Ccont fun u => KpoleC y a (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩) u)
      * seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩) u)
    (_Hf4 : Ccont fun u => KpoleC y a (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩) u)
      * seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩) u)
    (_Hg1 : Ccont fun u => Cpw y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * (seg ⟨c, -T⟩ ⟨c, T⟩ u)⁻¹
      * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (_Hg2 : Ccont fun u => Cpw y (seg ⟨c, T⟩ ⟨-Uu, T⟩ u) * (seg ⟨c, T⟩ ⟨-Uu, T⟩ u)⁻¹
      * seg' ⟨c, T⟩ ⟨-Uu, T⟩ u)
    (_Hg3 : Ccont fun u => Cpw y (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u) * (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)⁻¹
      * seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)
    (_Hg4 : Ccont fun u => Cpw y (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u) * (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u)⁻¹
      * seg' ⟨-Uu, -T⟩ ⟨c, -T⟩ u) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (KpoleC y a) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (KpoleC y a) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (KpoleC y a) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (KpoleC y a) 0 1))
      = ⟨0, 2 * Real.pi⟩ * Cpw y a :=
  rect_residue_poleC_all y a c Uu T Hc HU HT

/-! ## Mathlib: the Cauchy integral formula -/

/-- `∮ z in C(a, R), KpoleC y a z = 2πi · y^a`, every real `y`, `R > 0` (mathlib's Cauchy
integral formula for the entire function `Cpw y`). -/
theorem circleIntegral_KpoleC (y : ℝ) (a : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(a, R), KpoleC y a z) = 2 * Real.pi * I * Cpw y a := by
  have h := (differentiable_Cpw y).differentiableOn.circleIntegral_sub_inv_smul
    (c := a) (R := R) (w := a) (Metric.mem_ball_self hR)
  simp only [smul_eq_mul] at h
  rw [← h]
  congr 1
  funext z
  rw [KpoleC, mul_comm]

/-- The rectangle integral of `rect_residue_poleC` equals `∮ z in C(a, R), KpoleC y a z`
for every `R > 0` (every real `y`). -/
theorem rect_residue_poleC_eq_circleIntegral (y : ℝ) (a : ℂ) (c Uu T R : ℝ) (Hc : 0 < c)
    (HU : 0 < Uu) (HT : 0 < T) (HR : 0 < R) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (KpoleC y a) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (KpoleC y a) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (KpoleC y a) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (KpoleC y a) 0 1))
      = ∮ z in C(a, R), KpoleC y a z := by
  rw [rect_residue_poleC_all y a c Uu T Hc HU HT, circleIntegral_KpoleC y a HR]
  congr 1
  apply Complex.ext <;> simp

/-- **mathlib form**: for `y > 0`, the rectangle integral of `(y : ℂ) ^ s / (s − a)` around the
`a`-centred rectangle is `2πi·(y : ℂ)^a`. -/
theorem rect_residue_poleC_cpow {y : ℝ} (Hy : 0 < y) (a : ℂ) (c Uu T : ℝ) (Hc : 0 < c)
    (HU : 0 < Uu) (HT : 0 < T) :
    pathint (seg (a + ⟨c, -T⟩) (a + ⟨c, T⟩)) (seg' (a + ⟨c, -T⟩) (a + ⟨c, T⟩))
        (fun z => (y : ℂ) ^ z / (z - a)) 0 1
      + (pathint (seg (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩)) (seg' (a + ⟨c, T⟩) (a + ⟨-Uu, T⟩))
          (fun z => (y : ℂ) ^ z / (z - a)) 0 1
      + (pathint (seg (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩)) (seg' (a + ⟨-Uu, T⟩) (a + ⟨-Uu, -T⟩))
          (fun z => (y : ℂ) ^ z / (z - a)) 0 1
      + pathint (seg (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩)) (seg' (a + ⟨-Uu, -T⟩) (a + ⟨c, -T⟩))
          (fun z => (y : ℂ) ^ z / (z - a)) 0 1))
      = 2 * Real.pi * I * (y : ℂ) ^ a := by
  have hK : (fun z : ℂ => (y : ℂ) ^ z / (z - a)) = KpoleC y a :=
    funext fun z => (KpoleC_eq_cpow Hy a z).symm
  rw [hK, rect_residue_poleC_all y a c Uu T Hc HU HT, Cpw_eq_cpow Hy]
  congr 1
  apply Complex.ext <;> simp

/-! ## `ExplicitFormulaMainTerm` is the case `a = 1` -/

/-- `ExplicitFormulaMainTerm.K1 = KpoleC · 1`. -/
theorem K1_eq_KpoleC (y : ℝ) : ExplicitFormulaMainTerm.K1 y = KpoleC y 1 := rfl

/-- `ExplicitFormulaMainTerm.rect_residue_pole1_all`, re-derived from `rect_residue_poleC_all`
at `a = 1` (with `c − 1`, `U + 1`). -/
theorem rect_residue_pole1_of_poleC (y c Uu T : ℝ) (Hy : 0 < y) (Hc : 1 < c) (HU : 0 < Uu)
    (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (ExplicitFormulaMainTerm.K1 y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩)
          (ExplicitFormulaMainTerm.K1 y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩)
          (ExplicitFormulaMainTerm.K1 y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩)
          (ExplicitFormulaMainTerm.K1 y) 0 1))
      = ⟨0, 2 * Real.pi * y⟩ := by
  have E : ∀ p q : ℝ, (⟨p, q⟩ : ℂ) = 1 + ⟨p - 1, q⟩ := fun p q => by
    apply Complex.ext <;> simp
  have Eo : ∀ q : ℝ, (⟨-Uu, q⟩ : ℂ) = 1 + ⟨-(Uu + 1), q⟩ := fun q => by
    apply Complex.ext <;> simp
  rw [K1_eq_KpoleC, E c (-T), E c T, Eo T, Eo (-T),
    rect_residue_poleC_all y 1 (c - 1) (Uu + 1) T (by linarith) (by linarith) HT,
    ExplicitFormulaMainTerm.Cpw_C1_val y Hy]
  apply Complex.ext <;> simp

end TDLean.Spectral.ExplicitFormulaPoleZero
