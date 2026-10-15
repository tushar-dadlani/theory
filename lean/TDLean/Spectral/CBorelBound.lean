/-
  TDLean.Spectral.CBorelBound

  ORACLE: spectral-theory/CBorelBound.v

  What the Rocq file proves. Steps 5–11 of a Borel–Carathéodory argument for an entire `G`
  (`G' = Gp` everywhere, `CcontC G`), with `wgt R t = (arc R t)⁻²` and
  `A = ∫₀^{2π} G(arc R t) · wgt R t dt` (so `G''(0) = A/π`, `CCoeffTwo`):
  * `RtoC_two_Re`: `2 Re w = w + conj w`; continuity facts `HkerB`, `HcjB`, `HconstB`, `HGpc`;
  * `A_shift` (step 5): `A = ∫₀^{2π} (2 Re G(arc R t) − 2M) · wgt R t dt` for every real `M`;
  * `mean_value_G` (step 7): `∫₀^{2π} G(arc R t) dt = 2π G(0)`;
  * `second_deriv_bound` (steps 6, 8): if `Re G(z) ≤ Mf(‖z‖)`, then
    `‖A/π‖ ≤ 8/R² · (Mf R − Re G(0))`;
  * `second_deriv_zero` (step 9): if moreover `Mf r = o(r²)`, then `G''(0) = 0`;
    `is_Cderiv_translate`, `second_deriv_zero_any` (step 10, any centre, `Mf` monotone);
  * `BorelCaratheodory_holds` (step 11): `COrderOne.BorelCaratheodory` is true;
  * `order_one_step_uncond`: an entire zero-free `H` with `log ‖H‖ = o(r²)` is `A e^{bz}`.

  Transcription. `C` is `ℂ`, `Cmod` is `‖·‖`, `Cconj` is `conj`, `RtoC r` is `(r : ℂ)`,
  `is_Cderiv` is `HasDerivAt`, `Cexpf` is `exp`; `Cintf f Hf a b` is `CIntegral2.Cintf f a b`
  (no witness; `= ∫` for continuous `f`). Section variables are explicit arguments; the
  Prop-valued `Definition`s `HkerB`, `HGpc` are theorems.

  mathlib identifications (beyond Rocq). `G''(0) = iteratedDeriv 2 G 0 = A/π`
  (`CCoeffTwo.iteratedDeriv_two_eq_A2`), so the bound reads
  `‖iteratedDeriv 2 G 0‖ ≤ 4/R² · (Mf R − Re G(0))` (`norm_iteratedDeriv_two_le`).
  `mean_value_G` is mathlib's `DiffContOnCl.circleAverage` (via
  `CMeanValueDisk.mean_value_disk_mathlib`). The vanishing of `G''` uses mathlib's
  `Complex.borelCaratheodory`, Cauchy's estimate
  (`norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) and the maximum modulus principle
  (`Complex.norm_le_of_forall_mem_frontier_norm_le`).

  Findings. All true as stated, none vacuous.
  * `second_deriv_bound`'s constant `8` is twice the sharp one: the proof gives `4/R²`
    (`second_deriv_bound_sharp`; the `2` is the `Cintf_dom` artifact). Also
    `Re G(0) ≤ Mf R` (`re_center_le`), so both sides are nonnegative.
  * The monotonicity of `Mf` in `second_deriv_zero_any` (and in `COrderOne.BorelCaratheodory`),
    which the Rocq comments call necessary, is redundant: by the maximum modulus principle
    applied to `exp ∘ G`, `Re G ≤ Mf R` on the whole disc `‖z‖ ≤ R` (`re_le_of_norm_le`). So
    `G'' ≡ 0` and `G` is affine without it (`deriv2_eq_zero`, `affine_of_re_le_subquad`).
  * `HGpptc` (continuity of `Gp`) is unused in `mean_value_G`, and `CcontC G`, `HGptc`,
    `HGpptc` are unused in `second_deriv_zero(_any)`: `G' = Gp` everywhere suffices.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CConjHalf
import TDLean.Spectral.CMeanValueDisk
import TDLean.Spectral.CCoeffTwo
import TDLean.Spectral.CDerivConst
import TDLean.Spectral.COrderOne
import Mathlib.Analysis.Complex.AbsMax

namespace TDLean.Spectral.CBorelBound

open Complex ComplexConjugate Metric Filter Topology TDLean.Spectral.CSegInt
open TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CIntegral2
open TDLean.Spectral.CArcWeight (wgt Ccont_wgt Ccont_G_wgt Cintf_wgt_zero Cmod_wgt)

/-- ORACLE: spectral-theory/CBorelBound.v : RtoC_two_Re. `2 Re w = w + conj w`. -/
theorem RtoC_two_Re (w : ℂ) : ((2 * w.re : ℝ) : ℂ) = w + conj w := by
  apply Complex.ext <;> simp; ring

section BorelBound

variable (G Gp : ℂ → ℂ) (Rr : ℝ)

theorem continuous_G_arc (HGc : CcontC G) : Continuous fun t => G (arc Rr t) :=
  (Ccont_iff _).1 (HGc (arc Rr) ((Ccont_iff _).2 (by
    rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr)))

/-- ORACLE: spectral-theory/CBorelBound.v : HkerB. -/
theorem HkerB (HR : 0 < Rr) (HGc : CcontC G) : Ccont fun t => G (arc Rr t) * wgt Rr t :=
  Ccont_G_wgt G Rr HR HGc

/-- ORACLE: spectral-theory/CBorelBound.v : HcjB. -/
theorem HcjB (HR : 0 < Rr) (HGc : CcontC G) :
    Ccont fun t => conj (G (arc Rr t)) * wgt Rr t :=
  (Ccont_iff _).2 ((CConjIntegral.Ccont_conj (continuous_G_arc G Rr HGc)).mul
    ((Ccont_iff _).1 (Ccont_wgt Rr HR)))

/-- ORACLE: spectral-theory/CBorelBound.v : HconstB. -/
theorem HconstB (HR : 0 < Rr) (c : ℂ) : Ccont fun t => c * wgt Rr t :=
  (Ccont_iff _).2 (continuous_const.mul ((Ccont_iff _).1 (Ccont_wgt Rr HR)))

/-- ORACLE: spectral-theory/CBorelBound.v : A_shift.
**Step 5**: `A = ∫₀^{2π} (2 Re G(arc R t) − 2M) · wgt R t dt` for every real `M`. -/
theorem A_shift (HR : 0 < Rr) (HGc : CcontC G) (HG : ∀ z, HasDerivAt G (Gp z) z) (M : ℝ)
    (Hsh : Ccont fun t => (((2 * (G (arc Rr t)).re - 2 * M : ℝ)) : ℂ) * wgt Rr t) :
    Cintf (fun t => (((2 * (G (arc Rr t)).re - 2 * M : ℝ)) : ℂ) * wgt Rr t) 0 (2 * Real.pi)
      = Cintf (fun t => G (arc Rr t) * wgt Rr t) 0 (2 * Real.pi) := by
  have hw : Continuous (wgt Rr) := (Ccont_iff _).1 (Ccont_wgt Rr HR)
  have hk := (Ccont_iff _).1 (HkerB G Rr HR HGc)
  have hcj := (Ccont_iff _).1 (HcjB G Rr HR HGc)
  have hconj := CConjHalf.conj_half_zero G Gp Rr HR HGc HG
  have hwz := Cintf_wgt_zero Rr HR
  rw [Cintf_eq (HcjB G Rr HR HGc)] at hconj
  rw [Cintf_eq (Ccont_wgt Rr HR)] at hwz
  rw [Cintf_eq Hsh, Cintf_eq (HkerB G Rr HR HGc)]
  have hpt : ∀ t, (((2 * (G (arc Rr t)).re - 2 * M : ℝ)) : ℂ) * wgt Rr t =
      (G (arc Rr t) * wgt Rr t + conj (G (arc Rr t)) * wgt Rr t) -
        ((2 * M : ℝ) : ℂ) * wgt Rr t := by
    intro t
    rw [show ((2 * (G (arc Rr t)).re - 2 * M : ℝ) : ℂ) =
      ((2 * (G (arc Rr t)).re : ℝ) : ℂ) - ((2 * M : ℝ) : ℂ) by push_cast; ring, RtoC_two_Re]
    ring
  simp_rw [hpt]
  have i1 : IntervalIntegrable (fun t => G (arc Rr t) * wgt Rr t +
      conj (G (arc Rr t)) * wgt Rr t) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hk.add hcj).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ((2 * M : ℝ) : ℂ) * wgt Rr t)
      MeasureTheory.volume 0 (2 * Real.pi) := (continuous_const.mul hw).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_add (hk.intervalIntegrable _ _) (hcj.intervalIntegrable _ _),
    CIntfLinear.integral_scal _ (wgt Rr), hconj, hwz]
  ring

/-- ORACLE: spectral-theory/CBorelBound.v : HGpc. Pointwise continuity of `Gp` gives
`CcontC Gp`. -/
theorem HGpc (HGpptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖Gp z' - Gp z‖ < eps) : CcontC Gp :=
  PerronRemovable.ptcont_CcontC Gp HGpptc

/-- `mean_value_G` from `G' = Gp` alone. -/
theorem mean_value_G' (HR : 0 < Rr) (HG : ∀ z, HasDerivAt G (Gp z) z) :
    Cintf (fun t => G (arc Rr t)) 0 (2 * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) * G 0 :=
  CMeanValueDisk.mean_value_disk_mathlib (R2 := Rr + 1)
    (fun z _ => (HG z).differentiableAt.differentiableWithinAt) HR.le (by linarith)

/-- ORACLE: spectral-theory/CBorelBound.v : mean_value_G.
**Step 7**: `∫₀^{2π} G(arc R t) dt = 2π G(0)`. -/
theorem mean_value_G (HR : 0 < Rr) (HG : ∀ z, HasDerivAt G (Gp z) z)
    (_HGpptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖Gp z' - Gp z‖ < eps)
    (_Hg : Ccont fun t => G (arc Rr t)) :
    Cintf (fun t => G (arc Rr t)) 0 (2 * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) * G 0 :=
  mean_value_G' G Gp Rr HR HG

/-- The real integral `∫₀^{2π} (2M − 2 Re G(arc R t)) dt = 4π (M − Re G(0))`. -/
theorem integral_shift_eq (HR : 0 < Rr) (HGc : CcontC G) (HG : ∀ z, HasDerivAt G (Gp z) z)
    (M : ℝ) : ∫ t in (0 : ℝ)..2 * Real.pi, (2 * M - 2 * (G (arc Rr t)).re) =
      4 * Real.pi * (M - (G 0).re) := by
  have hGa := continuous_G_arc G Rr HGc
  have hre : ∫ t in (0 : ℝ)..2 * Real.pi, (G (arc Rr t)).re = 2 * Real.pi * (G 0).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm
      (hGa.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    simp only [Complex.reCLM_apply] at h
    rw [h, ← Cintf_eq ((Ccont_iff _).2 hGa), mean_value_G' G Gp Rr HR HG, re_ofReal_mul]
  have i1 : IntervalIntegrable (fun _ : ℝ => 2 * M) MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have i2 : IntervalIntegrable (fun t => 2 * (G (arc Rr t)).re) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (continuous_re.comp hGa)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hre]
  simp; ring

/-- On the circle, `Re G ≤ Mf R`. -/
theorem re_arc_le (HR : 0 < Rr) (Mf : ℝ → ℝ) (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) (t : ℝ) :
    (G (arc Rr t)).re ≤ Mf Rr := by
  have := HReG (arc Rr t); rwa [CMeanValueDisk.Cmod_arc_abs, abs_of_pos HR] at this

/-- `Re G(0) ≤ Mf R` (the mean of `Re G` over the circle). -/
theorem re_center_le (HR : 0 < Rr) (HGc : CcontC G) (HG : ∀ z, HasDerivAt G (Gp z) z)
    (Mf : ℝ → ℝ) (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) : (G 0).re ≤ Mf Rr := by
  have h := integral_shift_eq G Gp Rr HR HGc HG (Mf Rr)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..2 * Real.pi, (2 * Mf Rr - 2 * (G (arc Rr t)).re) :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ => by
      linarith [re_arc_le G Rr HR Mf HReG t]
  rw [h] at hnn
  nlinarith [Real.pi_pos]

/-- **Sharp steps 6 and 8**: `‖A/π‖ ≤ 4/R² · (Mf R − Re G(0))`. -/
theorem second_deriv_bound_sharp (HR : 0 < Rr) (HGc : CcontC G)
    (HG : ∀ z, HasDerivAt G (Gp z) z) (Mf : ℝ → ℝ) (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) :
    ‖((Real.pi⁻¹ : ℝ) : ℂ) * Cintf (fun t => G (arc Rr t) * wgt Rr t) 0 (2 * Real.pi)‖
      ≤ 4 / Rr ^ 2 * (Mf Rr - (G 0).re) := by
  set M := Mf Rr
  have hpi := Real.pi_pos
  have hGa := continuous_G_arc G Rr HGc
  have hw : Continuous (wgt Rr) := (Ccont_iff _).1 (Ccont_wgt Rr HR)
  have hsc : Continuous fun t => (((2 * (G (arc Rr t)).re - 2 * M : ℝ)) : ℂ) * wgt Rr t :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul
      (Complex.continuous_re.comp hGa)).sub continuous_const)).mul hw
  rw [← A_shift G Gp Rr HR HGc HG M ((Ccont_iff _).2 hsc), Cintf_eq ((Ccont_iff _).2 hsc),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpi]
  have hle : ‖∫ t in (0 : ℝ)..2 * Real.pi,
      (((2 * (G (arc Rr t)).re - 2 * M : ℝ)) : ℂ) * wgt Rr t‖ ≤
      ∫ t in (0 : ℝ)..2 * Real.pi, (2 * M - 2 * (G (arc Rr t)).re) * (Rr ^ 2)⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans
      (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := re_arc_le G Rr HR Mf HReG t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Cmod_wgt Rr t HR,
      abs_of_nonpos (by linarith)]
    ring
  rw [intervalIntegral.integral_mul_const, integral_shift_eq G Gp Rr HR HGc HG M] at hle
  calc Real.pi⁻¹ * ‖∫ t in (0 : ℝ)..2 * Real.pi,
        (((2 * (G (arc Rr t)).re - 2 * M : ℝ)) : ℂ) * wgt Rr t‖
      ≤ Real.pi⁻¹ * (4 * Real.pi * (M - (G 0).re) * (Rr ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 4 / Rr ^ 2 * (M - (G 0).re) := by field_simp

/-- ORACLE: spectral-theory/CBorelBound.v : second_deriv_bound.
**Steps 6 and 8**: `‖A/π‖ ≤ 8/R² · (Mf R − Re G(0))` (sharp constant `4`:
`second_deriv_bound_sharp`). -/
theorem second_deriv_bound (HR : 0 < Rr) (HGc : CcontC G) (HG : ∀ z, HasDerivAt G (Gp z) z)
    (_HGpptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖Gp z' - Gp z‖ < eps)
    (Mf : ℝ → ℝ) (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) :
    ‖((Real.pi⁻¹ : ℝ) : ℂ) * Cintf (fun t => G (arc Rr t) * wgt Rr t) 0 (2 * Real.pi)‖
      ≤ 8 / Rr ^ 2 * (Mf Rr - (G 0).re) := by
  refine (second_deriv_bound_sharp G Gp Rr HR HGc HG Mf HReG).trans ?_
  have h := re_center_le G Gp Rr HR HGc HG Mf HReG
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by linarith)

/-- mathlib form: for `G` entire, `‖G''(0)‖ ≤ 4/R² · (Mf R − Re G(0))`. -/
theorem norm_iteratedDeriv_two_le (HR : 0 < Rr) (hG : Differentiable ℂ G) (Mf : ℝ → ℝ)
    (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) :
    ‖iteratedDeriv 2 G 0‖ ≤ 4 / Rr ^ 2 * (Mf Rr - (G 0).re) := by
  rw [CCoeffTwo.iteratedDeriv_two_eq_A2 HR hG]
  exact second_deriv_bound_sharp G (deriv G) Rr HR (CcontC_of_continuous hG.continuous)
    (fun z => (hG z).hasDerivAt) Mf HReG

end BorelBound

/-! ## Steps 9–11: `G''` vanishes, with no monotonicity -/

/-- Maximum modulus for `exp ∘ G`: `Re G ≤ Mf r` on the whole closed disc `‖w‖ ≤ r`. -/
theorem re_le_of_norm_le {G : ℂ → ℂ} (hG : Differentiable ℂ G) {Mf : ℝ → ℝ}
    (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) :
    (G w).re ≤ Mf r := by
  have hd : DiffContOnCl ℂ (fun z => exp (G z)) (ball 0 r) :=
    (differentiable_exp.comp hG).diffContOnCl
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (C := Real.exp (Mf r)) (fun z hz => ?_)
    (by rw [closure_ball 0 hr.ne']; exact mem_closedBall_zero_iff.2 hw)
  · rw [norm_exp] at h; exact Real.exp_le_exp.1 h
  · rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
    rw [norm_exp, ← hz]; exact Real.exp_le_exp.2 (HReG z)

/-- **`G'' ≡ 0`**: for `G' = Gp` everywhere with `Re G(z) ≤ Mf ‖z‖` and `Mf r = o(r²)`
(no monotonicity), every derivative of `Gp` vanishes. -/
theorem deriv2_eq_zero {G Gp : ℂ → ℂ} {Mf : ℝ → ℝ} (HG : ∀ z, HasDerivAt G (Gp z) z)
    (HReG : ∀ z, (G z).re ≤ Mf ‖z‖)
    (hsub : ∀ ε, 0 < ε → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ ε * r ^ 2)
    {c d : ℂ} (Hd : HasDerivAt Gp d c) : d = 0 := by
  have hG : Differentiable ℂ G := fun z => (HG z).differentiableAt
  have hdG : deriv G = Gp := funext fun z => (HG z).deriv
  have h2 : iteratedDeriv 2 G c = d := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdG]; exact Hd.deriv
  set A := ‖G 0‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hbound : ∀ ε, 0 < ε → ‖d‖ ≤ 65 * ε := by
    intro ε hε
    obtain ⟨R0, hR0, hb⟩ := hsub ε hε
    set R := max (max R0 (‖c‖ + 1)) ((4 + 6 * A) / ε + 1) with hRdef
    have hRR0 : R0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hRc : ‖c‖ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hRe' : (4 + 6 * A) / ε + 1 ≤ R := le_max_right _ _
    have hc0 := norm_nonneg c
    have hR1 : 1 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    set ρ := ‖c‖ + R with hρ
    have hρpos : 0 < ρ := by linarith
    set M := max (Mf (2 * ρ)) 1 with hMdef
    have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hreM : ∀ w : ℂ, ‖w‖ < 2 * ρ → (G w).re ≤ M := fun w hw =>
      (re_le_of_norm_le hG HReG (by linarith) hw.le).trans (le_max_left _ _)
    have hC : ∀ z ∈ sphere c R, ‖G z‖ ≤ 2 * M + 3 * A := by
      intro z hz
      refine COrderOne.bc_bound hG hMpos hρpos hreM ?_
      have : ‖z - c‖ = R := mem_sphere_iff_norm.1 hz
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = ρ := by rw [this, hρ]; ring
    have hD := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hRpos hG.diffContOnCl hC
    rw [h2] at hD
    have hD' : ‖d‖ ≤ 2 * (2 * M + 3 * A) / R ^ 2 := by simpa [Nat.factorial] using hD
    have hεR : 4 + 6 * A ≤ ε * R := by
      have := (div_le_iff₀ hε).1 (by linarith : (4 + 6 * A) / ε ≤ R); linarith
    have hRsq : R ≤ R ^ 2 := by nlinarith
    have hεR2 : ε * R ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left hRsq hε.le
    have h2ρ : R0 ≤ 2 * ρ := by linarith
    have hMf : Mf (2 * ρ) ≤ ε * (2 * ρ) ^ 2 := hb _ h2ρ
    have hρR : (2 * ρ) ^ 2 ≤ 16 * R ^ 2 := by nlinarith
    have hM : M ≤ 16 * ε * R ^ 2 + 1 := by
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    have hR2pos : 0 < R ^ 2 := by positivity
    refine hD'.trans ?_
    rw [div_le_iff₀ hR2pos]
    linarith
  by_contra hne
  have hpos : 0 < ‖d‖ := norm_pos_iff.2 hne
  have := hbound (‖d‖ / 130) (by positivity)
  linarith

/-- ORACLE: spectral-theory/CBorelBound.v : second_deriv_zero.
**Step 9**: `Re G(z) ≤ Mf ‖z‖` with `Mf r = o(r²)` forces `G''(0) = 0`. -/
theorem second_deriv_zero (G Gp : ℂ → ℂ) (Mf : ℝ → ℝ) (d : ℂ) (_HGc : CcontC G)
    (_HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (HG : ∀ z, HasDerivAt G (Gp z) z)
    (_HGpptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖Gp z' - Gp z‖ < eps)
    (HReG : ∀ z, (G z).re ≤ Mf ‖z‖)
    (Hsub : ∀ eps, 0 < eps → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ eps * r ^ 2)
    (Hd : HasDerivAt Gp d 0) : d = 0 :=
  deriv2_eq_zero HG HReG Hsub Hd

/-- ORACLE: spectral-theory/CBorelBound.v : is_Cderiv_translate. -/
theorem is_Cderiv_translate (F : ℂ → ℂ) (w z d : ℂ) (H : HasDerivAt F d (z + w)) :
    HasDerivAt (fun u => F (u + w)) d z :=
  H.comp_add_const z w

/-- ORACLE: spectral-theory/CBorelBound.v : second_deriv_zero_any.
**Step 10**: `G''(w) = 0` at every `w` (the monotonicity `Hmono` is unused). -/
theorem second_deriv_zero_any (G Gp : ℂ → ℂ) (Mf : ℝ → ℝ) (w d : ℂ) (_HGc : CcontC G)
    (_HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (HG : ∀ z, HasDerivAt G (Gp z) z)
    (_HGpptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖Gp z' - Gp z‖ < eps)
    (HReG : ∀ z, (G z).re ≤ Mf ‖z‖) (_Hmono : ∀ r1 r2, r1 ≤ r2 → Mf r1 ≤ Mf r2)
    (Hsub : ∀ eps, 0 < eps → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ eps * r ^ 2)
    (Hd : HasDerivAt Gp d w) : d = 0 :=
  deriv2_eq_zero HG HReG Hsub Hd

/-- Beyond Rocq: `COrderOne.BorelCaratheodory` without monotonicity — an entire `G` with
`Re G(z) ≤ Mf ‖z‖`, `Mf r = o(r²)`, is affine. -/
theorem affine_of_re_le_subquad {G Gp : ℂ → ℂ} {Mf : ℝ → ℝ}
    (HG : ∀ z, HasDerivAt G (Gp z) z) (HGp : ∀ z, ∃ d, HasDerivAt Gp d z)
    (HReG : ∀ z, (G z).re ≤ Mf ‖z‖)
    (hsub : ∀ ε, 0 < ε → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ ε * r ^ 2) :
    ∃ b, (∀ z, Gp z = b) ∧ ∀ z, G z = G 0 + b * z := by
  have hGp : Differentiable ℂ Gp := fun z => (HGp z).choose_spec.differentiableAt
  have key : ∀ z, deriv Gp z = 0 := fun z =>
    deriv2_eq_zero HG HReG hsub (hGp z).hasDerivAt
  have hb : ∀ z, Gp z = Gp 0 := fun z => is_const_of_deriv_eq_zero hGp key z 0
  exact ⟨Gp 0, hb, COrderOne.affine_of_deriv_const G Gp (Gp 0) HG hb⟩

/-- ORACLE: spectral-theory/CBorelBound.v : BorelCaratheodory_holds.
**Step 11**: the Rocq `BorelCaratheodory` proposition is true. -/
theorem BorelCaratheodory_holds : COrderOne.BorelCaratheodory := by
  intro G Gp Mf HG HGp HReG _ hsub
  obtain ⟨b, hb, -⟩ := affine_of_re_le_subquad HG HGp HReG hsub
  exact ⟨b, hb⟩

/-- ORACLE: spectral-theory/CBorelBound.v : order_one_step_uncond.
An entire zero-free `H` with `log ‖H‖ = o(r²)` (`SubQuadLog`) is `A e^{bz}`, `A ≠ 0`. -/
theorem order_one_step_uncond (H Hp : ℂ → ℂ) (Hhol : ∀ z, HasDerivAt H (Hp z) z)
    (Hphol : ∀ z, ∃ d, HasDerivAt Hp d z) (Hne0 : ∀ z, H z ≠ 0)
    (Hcont : CcontC fun w => Hp w * (H w)⁻¹) (Hsq : COrderOne.SubQuadLog H) :
    ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, H z = A * exp (b * z) :=
  COrderOne.order_one_step BorelCaratheodory_holds H Hp Hhol Hphol Hne0 Hcont Hsq

end TDLean.Spectral.CBorelBound
