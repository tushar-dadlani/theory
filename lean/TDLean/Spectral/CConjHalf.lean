/-
  TDLean.Spectral.CConjHalf

  ORACLE: spectral-theory/CConjHalf.v

  WHAT IS PROVED. All eight Rocq results. For an entire `G` (`HasDerivAt G (Gp z) z` for every
  `z`, plus Rocq's `CcontC G`) and `Rr > 0`, with the circle weight `wgt Rr t = (arc Rr t)⁻²`
  (`CArcWeight`):
  * `conj (wgt Rr t) = Rr⁻⁴ · (arc Rr t)²` (`conj_wgt`: conjugation turns the `e^{-2it}` mode
    into the `e^{2it}` mode);
  * `z ↦ G z · z` is `CcontC` and entire (`Gz_CcontC`, `Gz_holo`), the circle closes
    (`arc_closed`), so by the convex-region Cauchy theorem (`CPrimConv.pathint_loop_conv` on
    `U = ℂ`, with `Ci_ne0`, `Open_all`) `∫₀^{2π} G(arc t)·(arc t)² dt = 0`
    (`Cintf_G_arcsq_zero`);
  * hence the conjugate half vanishes: `∫₀^{2π} conj(G(arc t))·wgt t dt = 0`
    (`conj_half_zero`), by `CConjIntegral.Cintf_conj_weighted_zero`.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cconj` is `conj`, `is_Cderiv` is `HasDerivAt`,
  `Cpow` is `^`, `RtoC (/ Rr ^ 4)` is `((Rr ^ 4)⁻¹ : ℝ)`, `arc`/`arc'` are `CPathIntegral`'s
  (`= circleMap 0 Rr`, its derivative). The Rocq `Section` variables `G Gp Rr HR HGc HG` are
  explicit arguments. Rocq's `Cintf f Hc a b` carries a continuity witness `Hc`; the repository's
  `Cintf f a b` takes none, so the witnesses `Hc`, `Hcj` of `Cintf_G_arcsq_zero`,
  `conj_half_zero` are not arguments (the integrands are continuous anyway).

  MATHLIB IDENTIFICATIONS. `Cintf = ∫ t in a..b` for continuous integrands
  (`CIntegral2.Cintf_eq`). `circleIntegral_mul_id`: for every `G`,
  `∮_{C(0,Rr)} G(z)·z dz = i ∫₀^{2π} G(arc t)(arc t)² dt` (the identification the Rocq header
  describes via `arc_deriv_i`). `conj_half_zero_mathlib`: for `G` with `Differentiable ℂ G`
  only, `∫₀^{2π} conj(G(circleMap 0 Rr t))·wgt Rr t dt = 0`, with the vanishing of
  `∮ G(z)·z dz` from mathlib's Cauchy theorem `DiffContOnCl.circleIntegral_eq_zero` (an
  independent route).

  FINDINGS. All true as stated, none vacuous. The hypothesis `CcontC G` is redundant
  (differentiability gives continuity); `conj_half_zero_mathlib` drops it and `Gp`. The file is
  step 4 of a Borel–Carathéodory argument (the header's "2 Re G = G + conj G"); the
  Borel–Carathéodory inequality itself is not here. "Half" means the `conj G` half of
  `2 Re G`: nothing about the critical line `Re s = ½`, ζ, or zeros. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CArcWeight
import TDLean.Spectral.CConjIntegral
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.COrderOne
import TDLean.Spectral.CTruncCauchy
import TDLean.Spectral.CCauchyAnalytic
import TDLean.Spectral.CIntfLinear
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.CConjHalf

open Complex ComplexConjugate TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CArcWeight

/-- ORACLE: spectral-theory/CConjHalf.v : Ci_ne0. -/
theorem Ci_ne0 : I ≠ 0 := I_ne_zero

/-- ORACLE: spectral-theory/CConjHalf.v : Open_all. -/
theorem Open_all : CPrimConv.Open (fun _ : ℂ => True) := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩

section ConjHalf

variable (G Gp : ℂ → ℂ) (Rr : ℝ)

/-- ORACLE: spectral-theory/CConjHalf.v : conj_wgt.
Conjugating the weight flips the mode: `conj (arc⁻²) = arc² / Rr⁴`. -/
theorem conj_wgt (HR : 0 < Rr) (t : ℝ) :
    conj (wgt Rr t) = (((Rr ^ 4)⁻¹ : ℝ) : ℂ) * (arc Rr t) ^ 2 := by
  have hA := arc_ne0 Rr t HR
  have hn : (arc Rr t) * conj (arc Rr t) = ((Rr ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq, arc_eq_circleMap, Cmod_arc Rr t HR.le]
  have hc : conj (arc Rr t) = ((Rr ^ 2 : ℝ) : ℂ) * (arc Rr t)⁻¹ := by
    rw [← hn]; field_simp
  have hR : ((Rr : ℂ)) ≠ 0 := by exact_mod_cast HR.ne'
  rw [wgt, map_inv₀, map_pow, hc]
  push_cast
  field_simp

/-- ORACLE: spectral-theory/CConjHalf.v : Gz_CcontC. -/
theorem Gz_CcontC (HGc : CcontC G) : CcontC fun z => G z * z := by
  intro g hg
  have h1 := (Ccont_iff _).1 (HGc g hg)
  rw [Ccont_iff] at hg ⊢
  exact h1.mul hg

/-- ORACLE: spectral-theory/CConjHalf.v : Gz_holo. -/
theorem Gz_holo (HG : ∀ z, HasDerivAt G (Gp z) z) (z : ℂ) (_ : (fun _ : ℂ => True) z) :
    ∃ d, HasDerivAt (fun w => G w * w) d z :=
  ⟨_, (HG z).mul (hasDerivAt_id z)⟩

/-- ORACLE: spectral-theory/CConjHalf.v : arc_closed. -/
theorem arc_closed : arc Rr 0 = arc Rr (2 * Real.pi) := by
  apply Complex.ext <;> simp [arc]

/-- For every `G`: `∮_{C(0,Rr)} G(z)·z dz = i ∫₀^{2π} G(arc t)·(arc t)² dt`. -/
theorem circleIntegral_mul_id :
    (∮ z in C(0, Rr), G z * z)
      = I * ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * (arc Rr t) ^ 2 := by
  rw [circleIntegral, ← CIntfLinear.integral_scal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [smul_eq_mul]
  rw [← arc'_eq_deriv_circleMap, ← arc_eq_circleMap, arc_deriv_i]
  ring

/-- ORACLE: spectral-theory/CConjHalf.v : Cintf_G_arcsq_zero.
`∫₀^{2π} G(arc t)·(arc t)² dt = 0` (Cauchy for the entire `z ↦ G z · z`). -/
theorem Cintf_G_arcsq_zero (HGc : CcontC G) (HG : ∀ z, HasDerivAt G (Gp z) z) :
    Cintf (fun t => G (arc Rr t) * (arc Rr t) ^ 2) 0 (2 * Real.pi) = 0 := by
  have hGa : Continuous fun t => G (arc Rr t) :=
    (Ccont_iff _).1 (HGc (arc Rr) ((Ccont_iff _).2 (by
      rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr)))
  have harc : Continuous (arc Rr) := by rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr
  have harc' : Continuous (arc' Rr) := by
    rw [arc'_eq_deriv_circleMap]; exact Ccont_arc' Rr
  have Hc : Ccont fun t => G (arc Rr t) * (arc Rr t) ^ 2 :=
    (Ccont_iff _).2 (hGa.mul (harc.pow 2))
  have Hpath : Ccont fun u => (fun z => G z * z) (arc Rr u) * arc' Rr u :=
    (Ccont_iff _).2 ((hGa.mul harc).mul harc')
  have Hloop : pathint (arc Rr) (arc' Rr) (fun z => G z * z) 0 (2 * Real.pi) = 0 :=
    CPrimConv.pathint_loop_conv (U := fun _ => True) (z0 := 0) COrderOne.Convex_all Open_all
      (Gz_CcontC G HGc) (Gz_holo G Gp HG) trivial (arc Rr) (arc' Rr) Hpath 0 (2 * Real.pi)
      (by positivity) (arc_closed Rr) (fun _ _ => trivial)
      (fun s _ => CTruncCauchy.arc_Re_deriv Rr s) (fun s _ => CTruncCauchy.arc_Im_deriv Rr s)
  have Heq : pathint (arc Rr) (arc' Rr) (fun z => G z * z) 0 (2 * Real.pi)
      = I * Cintf (fun t => G (arc Rr t) * (arc Rr t) ^ 2) 0 (2 * Real.pi) := by
    rw [pathint_eq Hpath, Cintf_eq Hc, ← CIntfLinear.integral_scal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [arc_deriv_i]; ring
  rw [Heq] at Hloop
  exact (mul_eq_zero.1 Hloop).resolve_left Ci_ne0

/-- ORACLE: spectral-theory/CConjHalf.v : conj_half_zero.
**Step 4**: `∫₀^{2π} conj(G(arc t))·wgt t dt = 0`. -/
theorem conj_half_zero (HR : 0 < Rr) (HGc : CcontC G) (HG : ∀ z, HasDerivAt G (Gp z) z) :
    Cintf (fun t => conj (G (arc Rr t)) * wgt Rr t) 0 (2 * Real.pi) = 0 := by
  have hGa : Continuous fun t => G (arc Rr t) :=
    (Ccont_iff _).1 (HGc (arc Rr) ((Ccont_iff _).2 (by
      rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr)))
  have harc : Continuous (arc Rr) := by rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr
  have Hc : Ccont fun t => G (arc Rr t) * (arc Rr t) ^ 2 :=
    (Ccont_iff _).2 (hGa.mul (harc.pow 2))
  have Hcj : Ccont fun t => conj (G (arc Rr t)) * wgt Rr t :=
    (Ccont_iff _).2 ((CConjIntegral.Ccont_conj hGa).mul ((Ccont_iff _).1 (Ccont_wgt Rr HR)))
  -- the un-conjugated half is Cauchy's, hence zero
  have Hzero : ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * conj (wgt Rr t) = 0 := by
    have h := Cintf_G_arcsq_zero G Gp Rr HGc HG
    rw [Cintf_eq Hc] at h
    calc ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * conj (wgt Rr t)
        = ∫ t in (0 : ℝ)..2 * Real.pi,
            (((Rr ^ 4)⁻¹ : ℝ) : ℂ) * (G (arc Rr t) * (arc Rr t) ^ 2) :=
          intervalIntegral.integral_congr fun t _ => by
            simp only [conj_wgt Rr HR t]; ring
      _ = 0 := by rw [CIntfLinear.integral_scal, h, mul_zero]
  have Hconj := CConjIntegral.Cintf_conj_weighted_zero (fun t => G (arc Rr t))
    (fun t => conj (wgt Rr t)) 0 (2 * Real.pi) Hzero
  simp only [Complex.conj_conj] at Hconj
  rw [Cintf_eq Hcj]; exact Hconj

end ConjHalf

/-- `conj_half_zero` for every entire `G` (`Differentiable ℂ G`), over mathlib's `circleMap`,
with the vanishing of `∮ G(z) z dz` from mathlib's Cauchy theorem. -/
theorem conj_half_zero_mathlib (G : ℂ → ℂ) (hG : Differentiable ℂ G) (Rr : ℝ) (HR : 0 < Rr) :
    ∫ t in (0 : ℝ)..2 * Real.pi, conj (G (circleMap 0 Rr t)) * wgt Rr t = 0 := by
  have hc : (∮ z in C(0, Rr), G z * z) = 0 :=
    DiffContOnCl.circleIntegral_eq_zero HR.le (hG.mul differentiable_id).diffContOnCl
  rw [circleIntegral_mul_id, mul_eq_zero] at hc
  have h0 := hc.resolve_left Ci_ne0
  have Hzero : ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * conj (wgt Rr t) = 0 := by
    calc ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * conj (wgt Rr t)
        = ∫ t in (0 : ℝ)..2 * Real.pi,
            (((Rr ^ 4)⁻¹ : ℝ) : ℂ) * (G (arc Rr t) * (arc Rr t) ^ 2) :=
          intervalIntegral.integral_congr fun t _ => by
            simp only [conj_wgt Rr HR t]; ring
      _ = 0 := by rw [CIntfLinear.integral_scal, h0, mul_zero]
  have Hconj := CConjIntegral.Cintf_conj_weighted_zero (fun t => G (arc Rr t))
    (fun t => conj (wgt Rr t)) 0 (2 * Real.pi) Hzero
  simp only [Complex.conj_conj] at Hconj
  rw [← arc_eq_circleMap]; exact Hconj

end TDLean.Spectral.CConjHalf
