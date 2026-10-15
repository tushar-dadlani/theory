/-
  TDLean.Spectral.ExplicitFormulaPole01

  ORACLE: spectral-theory/ExplicitFormulaPole01.v

  WHAT THE ROCQ FILE PROVES. A contour computation for `K01 y s = y^s/(s(s − 1))`: integrated
  around the rectangle `c − iT → c + iT → −U + iT → −U − iT → c − iT` (`c > 1`, `U, T > 0`,
  `y > 0`, so the rectangle contains `0` and `1`) it gives `2πi(y − 1)`
  (`rect_residue_pole01`). Mechanism: the partial fraction `1/(s(s − 1)) = 1/(s − 1) − 1/s`
  (`pf01`) splits each edge integral (`edge01`; the edges avoid `0` and `1`: `seg_ne1_v`,
  `seg_ne1_h`, `seg_m1_ne0_v`, `seg_m1_ne0_h`), reducing to
  `ExplicitFormulaMainTerm.rect_residue_pole1` (`2πi·y`) minus
  `PerronKernel.perron_rect_residue` (`2πi`). Helpers: continuity `cont_pw_seg`, `cont_kernel`.
  All 9 Rocq results and the definition `K01` are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cpw` is `CexpFull.Cpw`, `Cinv` is `⁻¹`, `C1` is `1`,
  `mkC a b` is `⟨a, b⟩`; `Ccont` is `CIntegral2.Ccont` (= `Continuous`); `pathint`, `seg`,
  `seg'` are `CPathIntegral`'s (no witness argument: the Rocq witnesses become hypotheses);
  `KER0 y` is `PerronPower.Kperron y`; `K1` is `ExplicitFormulaMainTerm.K1`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `K01_eq_cpow`: for `y > 0`, `K01 y s = (y : ℂ) ^ s / (s (s − 1))` (mathlib `cpow`).
  * `rect_residue_pole01_cpow`: the rectangle integral of `(y : ℂ) ^ s / (s (s − 1))` is
    `2πi(y − 1)`, the sum of the residues `y` (at `1`) and `−1` (at `0`).

  FINDINGS. True as stated. The four continuity witnesses of `rect_residue_pole01` are
  unnecessary (`rect_residue_pole01_all`): every edge avoids `0` and `1`. The file computes
  the contour integral of the elementary kernel `y^s/(s(s − 1))` only; no `ζ`, `ζ'/ζ`, zero of
  `ζ` or explicit formula appears in any statement (the "explicit formula" reading is the
  header's). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.PerronPower
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.CTruncCauchy
import TDLean.Spectral.PiecewiseTransform
import TDLean.Spectral.ExplicitFormulaMainTerm

namespace TDLean.Spectral.ExplicitFormulaPole01

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.PerronPower TDLean.Spectral.PerronKernel
  TDLean.Spectral.ExplicitFormulaMainTerm

/-- ORACLE (definition): spectral-theory/ExplicitFormulaPole01.v : K01.
`y^s · (s (s − 1))⁻¹`. -/
noncomputable def K01 (y : ℝ) (s : ℂ) : ℂ := Cpw y s * (s * (s - 1))⁻¹

/-- For `y > 0`, `K01 y s = (y : ℂ) ^ s / (s (s − 1))`. -/
theorem K01_eq_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) : K01 y s = (y : ℂ) ^ s / (s * (s - 1)) := by
  rw [K01, Cpw_eq_cpow hy, div_eq_mul_inv]

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : cont_pw_seg. -/
theorem cont_pw_seg (y : ℝ) (P Q : ℂ) : Ccont fun u => Cpw y (seg P Q u) :=
  (Ccont_iff _).2 ((differentiable_Cpw y).continuous.comp (Ccont_seg P Q))

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : cont_kernel. -/
theorem cont_kernel (y : ℝ) (P Q : ℂ) (den : ℝ → ℂ) (Hden : Ccont den)
    (Hne : ∀ u, den u ≠ 0) :
    Ccont fun u => Cpw y (seg P Q u) * (den u)⁻¹ * seg' P Q u :=
  (Ccont_iff _).2 ((((Ccont_iff _).1 (cont_pw_seg y P Q)).mul
    ((Ccont_iff _).1 (Ccont_Cinv_comp den Hden Hne))).mul (Ccont_seg' P Q))

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : pf01.
`1/(s(s − 1)) = 1/(s − 1) − 1/s` for `s ≠ 0, 1`. -/
theorem pf01 (s : ℂ) (H0 : s ≠ 0) (H1 : s - 1 ≠ 0) :
    (s * (s - 1))⁻¹ = (s - 1)⁻¹ - s⁻¹ := by
  field_simp; ring

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : seg_ne1_v. -/
theorem seg_ne1_v (a p q u : ℝ) (Ha : a ≠ 1) : seg ⟨a, p⟩ ⟨a, q⟩ u ≠ 1 := fun h => by
  have := congrArg re h
  exact Ha (by simpa [seg] using this)

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : seg_ne1_h. -/
theorem seg_ne1_h (p q b u : ℝ) (Hb : b ≠ 0) : seg ⟨p, b⟩ ⟨q, b⟩ u ≠ 1 := fun h => by
  have := congrArg im h
  exact Hb (by simpa [seg] using this)

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : edge01.
On an edge avoiding `0` and `1` (inside), `∫ K01 = ∫ K1 − ∫ y^s/s`. -/
theorem edge01 (y : ℝ) (P Q : ℂ)
    (Hh : Ccont fun u => K01 y (seg P Q u) * seg' P Q u)
    (Hf : Ccont fun u => K1 y (seg P Q u) * seg' P Q u)
    (Hr : Ccont fun u => Cpw y (seg P Q u) * (seg P Q u)⁻¹ * seg' P Q u)
    (H0 : ∀ u, 0 < u ∧ u < 1 → seg P Q u ≠ 0) (H1 : ∀ u, 0 < u ∧ u < 1 → seg P Q u ≠ 1) :
    pathint (seg P Q) (seg' P Q) (K01 y) 0 1
      = pathint (seg P Q) (seg' P Q) (K1 y) 0 1
        - pathint (seg P Q) (seg' P Q) (fun z => Cpw y z * z⁻¹) 0 1 := by
  rw [pathint_eq Hh, pathint_eq Hf, pathint_eq (f := fun z => Cpw y z * z⁻¹) Hr,
    ← CLeibniz.Cintf_sub _ _ ((Ccont_iff _).1 Hf) ((Ccont_iff _).1 Hr)]
  refine PiecewiseTransform.Cintf_ext_ab _ _ 0 1 zero_le_one fun u hu => ?_
  have h1 : seg P Q u - 1 ≠ 0 := sub_ne_zero.2 (H1 u hu)
  simp only [K01, K1]
  rw [pf01 _ (H0 u hu) h1]
  ring

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : seg_m1_ne0_v. -/
theorem seg_m1_ne0_v (a p q u : ℝ) (Ha : a ≠ 1) : seg ⟨a, p⟩ ⟨a, q⟩ u - 1 ≠ 0 :=
  sub_ne_zero.2 (seg_ne1_v a p q u Ha)

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : seg_m1_ne0_h. -/
theorem seg_m1_ne0_h (p q b u : ℝ) (Hb : b ≠ 0) : seg ⟨p, b⟩ ⟨q, b⟩ u - 1 ≠ 0 :=
  sub_ne_zero.2 (seg_ne1_h p q b u Hb)

/-- `edge01` on an edge avoiding `0` and `1` everywhere, with no witnesses. -/
theorem edge01_all (y : ℝ) (P Q : ℂ) (H0 : ∀ u, seg P Q u ≠ 0) (H1 : ∀ u, seg P Q u - 1 ≠ 0) :
    pathint (seg P Q) (seg' P Q) (K01 y) 0 1
      = pathint (seg P Q) (seg' P Q) (K1 y) 0 1
        - pathint (seg P Q) (seg' P Q) (Kperron y) 0 1 := by
  have hs := Ccont_seg P Q
  refine edge01 y P Q ?_ ?_ (Ccont_Kperron_edge y P Q H0) (fun u _ => H0 u)
    (fun u _ => sub_ne_zero.1 (H1 u))
  · exact (Ccont_iff _).2 ((((differentiable_Cpw y).continuous.comp hs).mul
      ((hs.mul (hs.sub continuous_const)).inv₀ fun u => mul_ne_zero (H0 u) (H1 u))).mul
      (Ccont_seg' P Q))
  · exact (Ccont_iff _).2 ((((differentiable_Cpw y).continuous.comp hs).mul
      ((hs.sub continuous_const).inv₀ H1)).mul (Ccont_seg' P Q))

/-- `rect_residue_pole01` with no continuity witnesses. -/
theorem rect_residue_pole01_all (y c Uu T : ℝ) (Hy : 0 < y) (Hc : 1 < c) (HU : 0 < Uu)
    (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (K01 y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (K01 y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (K01 y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (K01 y) 0 1))
      = ⟨0, 2 * Real.pi * (y - 1)⟩ := by
  rw [edge01_all y _ _ (fun u => seg_ne0_v c (-T) T u (by linarith))
      (fun u => seg_m1_ne0_v c (-T) T u (by linarith)),
    edge01_all y _ _ (fun u => seg_ne0_h c (-Uu) T u HT.ne')
      (fun u => seg_m1_ne0_h c (-Uu) T u HT.ne'),
    edge01_all y _ _ (fun u => seg_ne0_v (-Uu) T (-T) u (by linarith))
      (fun u => seg_m1_ne0_v (-Uu) T (-T) u (by linarith)),
    edge01_all y _ _ (fun u => seg_ne0_h (-Uu) c (-T) u (by linarith))
      (fun u => seg_m1_ne0_h (-Uu) c (-T) u (by linarith))]
  have HK1 := rect_residue_pole1_all y c Uu T Hy Hc HU HT
  have HK0 := perron_rect_residue_all y c Uu T (by linarith) HU HT
  have E : (⟨0, 2 * Real.pi * (y - 1)⟩ : ℂ) = ⟨0, 2 * Real.pi * y⟩ - ⟨0, 2 * Real.pi⟩ := by
    apply Complex.ext <;> simp; ring
  rw [E, ← HK1, ← HK0]
  ring

/-- ORACLE: spectral-theory/ExplicitFormulaPole01.v : rect_residue_pole01.
`∮_rect y^s/(s(s − 1)) ds = 2πi(y − 1)` over `c − iT → c + iT → −U + iT → −U − iT → c − iT`,
`c > 1`, `U, T, y > 0`. (The four witnesses are unused: `rect_residue_pole01_all`.) -/
theorem rect_residue_pole01 (y c Uu T : ℝ) (Hy : 0 < y) (Hc : 1 < c) (HU : 0 < Uu)
    (HT : 0 < T)
    (_Hh1 : Ccont fun u => K01 y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (_Hh2 : Ccont fun u => K01 y (seg ⟨c, T⟩ ⟨-Uu, T⟩ u) * seg' ⟨c, T⟩ ⟨-Uu, T⟩ u)
    (_Hh3 : Ccont fun u => K01 y (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u) * seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)
    (_Hh4 : Ccont fun u => K01 y (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u) * seg' ⟨-Uu, -T⟩ ⟨c, -T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (K01 y) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (K01 y) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (K01 y) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (K01 y) 0 1))
      = ⟨0, 2 * Real.pi * (y - 1)⟩ :=
  rect_residue_pole01_all y c Uu T Hy Hc HU HT

/-- **mathlib form**: for `y > 0`, `c > 1`, `U, T > 0`, the rectangle integral of
`(y : ℂ) ^ s / (s (s − 1))` is `2πi(y − 1)` (residues `y` at `1`, `−1` at `0`). -/
theorem rect_residue_pole01_cpow {y : ℝ} (Hy : 0 < y) (c Uu T : ℝ) (Hc : 1 < c)
    (HU : 0 < Uu) (HT : 0 < T) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩)
        (fun z => (y : ℂ) ^ z / (z * (z - 1))) 0 1
      + (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩)
          (fun z => (y : ℂ) ^ z / (z * (z - 1))) 0 1
      + (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩)
          (fun z => (y : ℂ) ^ z / (z * (z - 1))) 0 1
      + pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩)
          (fun z => (y : ℂ) ^ z / (z * (z - 1))) 0 1))
      = 2 * Real.pi * I * (y - 1) := by
  have hK : (fun z : ℂ => (y : ℂ) ^ z / (z * (z - 1))) = K01 y :=
    funext fun z => (K01_eq_cpow Hy z).symm
  rw [hK, rect_residue_pole01_all y c Uu T Hy Hc HU HT]
  apply Complex.ext <;> simp

end TDLean.Spectral.ExplicitFormulaPole01
