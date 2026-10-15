/-
  TDLean.Spectral.ThetaTailEntire

  ORACLE: spectral-theory/ThetaTailEntire.v

  WHAT IS PROVED. All 39 Rocq lemmas and the definitions (`wkerC`, `Ccont`, `TC`, `dkerC`,
  `dTC_dom`, `dTC`, `wshift`, `remC`, and the `Definition`-level `cont_*`, `TC_sig`,
  `dTC_sig`). The complex θ-tail integral
      `TC z = ∫₁^∞ ψ(u) u^{z/2−1} du`,    `wkerC z u = ψ(max 1 u) (max 1 u)^{z/2−1}`,
  converges for every `z ∈ ℂ` (`‖wkerC z u‖ = wker (Re z) u`, `Cmod_wkerC`), extends the
  real tail `T` (`TC_agree`), and is entire with derivative
  `dTC z = ∫₁^∞ (log u / 2) ψ(u) u^{z/2−1} du` (`TC_entire`), by the second-order remainder
  `‖remC z h u‖ ≤ ‖h‖² (3/4) (log u)² wker (Re z + 1) u` for `‖h‖ ≤ 1` (`Cmod_remC_le`, from
  `CexpRemainder.Cexpf_remainder`) integrated (`TC_deriv_bound`).

  TRANSCRIPTION. `C` is `ℂ` (`ComplexField.toComplex`); `Cpw c w` is `(c : ℂ) ^ w` (`c > 0`
  here, `CexpFull.Cpw_eq_cpow`; bridge `wkerC_eq_coq`); `Cexpf` is `Complex.exp`; `Cmod` is
  `‖·‖`; `continuity` is `Continuous`; `ImproperCv1 f Hf I` is `ImproperCv1.ImproperCv1 f I`;
  `CImp f Hre Him I` is `CImproperIntegral.CImp f I` (`CImp_iff`). Rocq's `TC z`/`dTC z` are
  `proj1_sig` of the `CImp_abs` witness; here the Lebesgue integrals over `(1, ∞)` (the limit
  is unique, `TC_spec`, `dTC_spec`). `proj1_sig (lnk_wker_conv s k)` is `lnkI s k`.
  `is_Cderiv` is `Holomorphic.is_Cderiv` (`↔ HasDerivAt`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Ccont_iff`: `Ccont k ↔ Continuous k`.
  * `TC_eq_mellinTail`: `TC z = TDLean.FE.mellinTail (z/2 − 1)`, the tail transform of the
    repository's functional-equation proof (`TDLean.FE.Holo`, entire there by
    differentiation under the integral sign).
  * `hasDerivAt_TC`, `differentiable_TC` (`TC` is entire), `deriv_TC` (`deriv TC = dTC`).

  FINDINGS. All true as stated, none vacuous. `Cmod_remC_conv` does not need `‖h‖ ≤ 1`
  (`remC z h` is a combination of integrable kernels; `integrableOn_remC`). `lnk_wker_le`
  holds for every `u` (the clamp makes `1 ≤ u` unnecessary). The header's "part 1" lists only
  the kernel; the file goes through to `TC_entire`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.MellinElem
import TDLean.Spectral.MellinTail
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.CImproperIntegral
import TDLean.FE.Holo

namespace TDLean.Spectral.ThetaTailEntire

open Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff ImproperCv1_of_integrableOn)
open TDLean.Spectral.CImproperIntegral (CImp CImp_iff)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id cont_clamp)
open TDLean.Spectral.MellinTail (wker T T_spec wker_int wker_nonneg cont_wker integrableOn_wker)
open TDLean.Spectral.RiemannPsi (Psi Psi_nonneg)

/-! ## The complex kernel -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : wkerC. `ψ(max 1 u) · (max 1 u)^{z/2−1}`. -/
noncomputable def wkerC (z : ℂ) (u : ℝ) : ℂ :=
  (Psi (clamp u) : ℂ) * ((clamp u : ℝ) : ℂ) ^ (z / 2 - 1)

/-- Bridge: Rocq's `Cpw` form is `wkerC` (the base `max 1 u` is positive). -/
theorem wkerC_eq_coq (z : ℂ) (u : ℝ) :
    (Psi (clamp u) : ℂ) * CexpFull.Cpw (clamp u) (z * ((2⁻¹ : ℝ) : ℂ) - 1) = wkerC z u := by
  rw [CexpFull.Cpw_eq_cpow (clamp_pos u), wkerC]; push_cast; ring_nf

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Cmod_wkerC.
`‖wkerC z u‖ = wker (Re z) u`. -/
theorem Cmod_wkerC (z : ℂ) (u : ℝ) : ‖wkerC z u‖ = wker z.re u := by
  rw [wkerC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Psi_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos (clamp_pos u), wker]
  simp only [Complex.sub_re, Complex.div_re, Complex.one_re]
  norm_num
  ring_nf

/-- ORACLE: spectral-theory/ThetaTailEntire.v : continuity_ext. -/
theorem continuity_ext (f g : ℝ → ℝ) (H : ∀ x, f x = g x) (hf : Continuous f) :
    Continuous g := by
  rwa [show g = f from funext fun x => (H x).symm]

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_exp. -/
theorem cont_exp : Continuous Real.exp := Real.continuous_exp

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_lnclamp. -/
theorem cont_lnclamp : Continuous fun u => Real.log (clamp u) :=
  cont_clamp.log fun u => (clamp_pos u).ne'

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_Psi_clamp. -/
theorem cont_Psi_clamp : Continuous fun u => Psi (clamp u) :=
  (RiemannPsiCont.Psi_continuousOn_Ici 1 one_pos).comp_continuous cont_clamp
    fun u => mem_Ici.2 (clamp_ge1 u)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont. Both real components continuous. -/
def Ccont (k : ℝ → ℂ) : Prop := Continuous (fun u => (k u).re) ∧ Continuous (fun u => (k u).im)

/-- Bridge: `Ccont k ↔ Continuous k`. Exact. -/
theorem Ccont_iff (k : ℝ → ℂ) : Ccont k ↔ Continuous k := by
  refine ⟨fun ⟨hr, hi⟩ => ?_, fun h => ⟨Complex.continuous_re.comp h,
    Complex.continuous_im.comp h⟩⟩
  have := Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk hi)
  convert this using 1

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_const. -/
theorem Ccont_const (c : ℂ) : Ccont fun _ => c := (Ccont_iff _).2 continuous_const

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_RtoC. -/
theorem Ccont_RtoC (h : ℝ → ℝ) (hh : Continuous h) : Ccont fun u => (h u : ℂ) :=
  (Ccont_iff _).2 (Complex.continuous_ofReal.comp hh)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_mul. -/
theorem Ccont_mul (a b : ℝ → ℂ) (ha : Ccont a) (hb : Ccont b) : Ccont fun u => a u * b u :=
  (Ccont_iff _).2 (((Ccont_iff _).1 ha).mul ((Ccont_iff _).1 hb))

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_Cexpf. -/
theorem Ccont_Cexpf (g : ℝ → ℂ) (hg : Ccont g) : Ccont fun u => Complex.exp (g u) :=
  (Ccont_iff _).2 (Complex.continuous_exp.comp ((Ccont_iff _).1 hg))

theorem cont_wkerC (z : ℂ) : Continuous (wkerC z) :=
  (Complex.continuous_ofReal.comp cont_Psi_clamp).mul
    ((Complex.continuous_ofReal.comp cont_clamp).cpow continuous_const
      fun u => Complex.ofReal_mem_slitPlane.2 (clamp_pos u))

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_wkerC. -/
theorem Ccont_wkerC (z : ℂ) : Ccont (wkerC z) := (Ccont_iff _).2 (cont_wkerC z)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_wkerC_re. -/
theorem cont_wkerC_re (z : ℂ) : Continuous fun u => (wkerC z u).re := (Ccont_wkerC z).1

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_wkerC_im. -/
theorem cont_wkerC_im (z : ℂ) : Continuous fun u => (wkerC z u).im := (Ccont_wkerC z).2

/-! ## The complex tail integral `TC z = ∫₁^∞ wkerC z` -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : improper_unique. -/
theorem improper_unique (f g : ℝ → ℝ) (I1 I2 : ℝ) (heq : ∀ x, 1 ≤ x → f x = g x)
    (hF : ImproperCv1 f I1) (hG : ImproperCv1 g I2) : I1 = I2 :=
  tendsto_nhds_unique (ImproperCv1.improper_ext f g heq ((ImproperCv1_iff _ _).1 hF))
    ((ImproperCv1_iff _ _).1 hG)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : improper_zero. -/
theorem improper_zero : ImproperCv1 (fun _ : ℝ => (0 : ℝ)) 0 := MellinTail.improper_zero

/-- ORACLE: spectral-theory/ThetaTailEntire.v : wkerC_real. -/
theorem wkerC_real (s u : ℝ) : wkerC (s : ℂ) u = (wker s u : ℂ) := by
  rw [wkerC, wker, Complex.ofReal_mul, Complex.ofReal_cpow (clamp_pos u).le]
  push_cast; ring

theorem integrableOn_wkerC (z : ℂ) : IntegrableOn (wkerC z) (Ioi 1) :=
  (integrableOn_wker z.re).mono' (cont_wkerC z).aestronglyMeasurable.restrict
    (ae_of_all _ fun u => (Cmod_wkerC z u).le)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : TC. `∫₁^∞ wkerC z` (Lebesgue, on `(1, ∞)`). -/
noncomputable def TC (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), wkerC z x

/-- ORACLE: spectral-theory/ThetaTailEntire.v : TC_spec. -/
theorem TC_spec (z : ℂ) : CImp (wkerC z) (TC z) :=
  (CImp_iff _ (fun a b => (cont_wkerC_re z).intervalIntegrable a b)
    (fun a b => (cont_wkerC_im z).intervalIntegrable a b) _).2
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_wkerC z))

/-- ORACLE: spectral-theory/ThetaTailEntire.v : TC_sig. The improper integral exists. -/
theorem TC_sig (z : ℂ) : ∃ I, CImp (wkerC z) I := ⟨_, TC_spec z⟩

/-- ORACLE: spectral-theory/ThetaTailEntire.v : TC_agree. `TC s = T s` at real `s`. -/
theorem TC_agree (s : ℝ) : TC (s : ℂ) = (T s : ℂ) := by
  rw [TC, MellinTail.T]
  simp_rw [wkerC_real]
  exact integral_ofReal

/-! ## Group 1: the `log`-weighted tails -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : ln_clamp_nonneg. -/
theorem ln_clamp_nonneg (u : ℝ) : 0 ≤ Real.log (clamp u) := Real.log_nonneg (clamp_ge1 u)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : ln_clamp_le. -/
theorem ln_clamp_le (u : ℝ) : Real.log (clamp u) ≤ clamp u := by
  linarith [Real.log_le_sub_one_of_pos (clamp_pos u)]

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_pow. -/
theorem cont_pow (g : ℝ → ℝ) (k : ℕ) (hg : Continuous g) : Continuous fun u => g u ^ k :=
  hg.pow k

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_lnk_wker. -/
theorem cont_lnk_wker (s : ℝ) (k : ℕ) :
    Continuous fun u => Real.log (clamp u) ^ k * wker s u :=
  (cont_pow _ k cont_lnclamp).mul (cont_wker s)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : lnk_wker_le.
`(log u)^k · wker s u ≤ wker (s + 2k) u` (for every `u`; Rocq assumes `1 ≤ u`). -/
theorem lnk_wker_le (s : ℝ) (k : ℕ) (u : ℝ) (_hu : 1 ≤ u) :
    Real.log (clamp u) ^ k * wker s u ≤ wker (s + 2 * k) u := by
  have hc := clamp_pos u
  have hpow : Real.log (clamp u) ^ k ≤ clamp u ^ k :=
    pow_le_pow_left₀ (ln_clamp_nonneg u) (ln_clamp_le u) k
  calc Real.log (clamp u) ^ k * wker s u ≤ clamp u ^ k * wker s u :=
        mul_le_mul_of_nonneg_right hpow (wker_nonneg s u)
    _ = wker (s + 2 * k) u := by
        rw [wker, wker, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hc]
        congr 2; ring

theorem integrableOn_lnk_wker (s : ℝ) (k : ℕ) :
    IntegrableOn (fun u => Real.log (clamp u) ^ k * wker s u) (Ioi 1) := by
  refine (integrableOn_wker (s + 2 * k)).mono' (cont_lnk_wker s k).aestronglyMeasurable.restrict
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (ln_clamp_nonneg u) k) (wker_nonneg s u))]
  exact lnk_wker_le s k u (le_of_lt hu)

/-- The value of the `log`-weighted tail (Rocq: `proj1_sig (lnk_wker_conv s k)`). -/
noncomputable def lnkI (s : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Ioi (1 : ℝ), Real.log (clamp x) ^ k * wker s x

theorem lnk_wker_spec (s : ℝ) (k : ℕ) :
    ImproperCv1 (fun u => Real.log (clamp u) ^ k * wker s u) (lnkI s k) :=
  ImproperCv1_of_integrableOn (integrableOn_lnk_wker s k)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : lnk_wker_conv. -/
theorem lnk_wker_conv (s : ℝ) (k : ℕ) :
    ∃ I, ImproperCv1 (fun u => Real.log (clamp u) ^ k * wker s u) I :=
  ⟨_, lnk_wker_spec s k⟩

theorem lnkI_nonneg (s : ℝ) (k : ℕ) : 0 ≤ lnkI s k :=
  setIntegral_nonneg measurableSet_Ioi fun u _ =>
    mul_nonneg (pow_nonneg (ln_clamp_nonneg u) k) (wker_nonneg s u)

/-! ## Group 2: the derivative integrand `dkerC` and its integral `dTC` -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : dkerC. `(log u / 2) · wkerC z u`. -/
noncomputable def dkerC (z : ℂ) (u : ℝ) : ℂ := ((Real.log (clamp u) / 2 : ℝ) : ℂ) * wkerC z u

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Cmod_dkerC. -/
theorem Cmod_dkerC (z : ℂ) (u : ℝ) : ‖dkerC z u‖ = Real.log (clamp u) / 2 * wker z.re u := by
  rw [dkerC, norm_mul, Complex.norm_real, Cmod_wkerC,
    Real.norm_of_nonneg (div_nonneg (ln_clamp_nonneg u) zero_le_two)]

theorem cont_dkerC (z : ℂ) : Continuous (dkerC z) :=
  (Complex.continuous_ofReal.comp (cont_lnclamp.div_const 2)).mul (cont_wkerC z)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_dkerC. -/
theorem Ccont_dkerC (z : ℂ) : Ccont (dkerC z) := (Ccont_iff _).2 (cont_dkerC z)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_dkerC_re. -/
theorem cont_dkerC_re (z : ℂ) : Continuous fun u => (dkerC z u).re := (Ccont_dkerC z).1

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_dkerC_im. -/
theorem cont_dkerC_im (z : ℂ) : Continuous fun u => (dkerC z u).im := (Ccont_dkerC z).2

/-- ORACLE: spectral-theory/ThetaTailEntire.v : dTC_dom. `(log u / 2) · wker (Re z) u`. -/
noncomputable def dTC_dom (z : ℂ) (u : ℝ) : ℝ := Real.log (clamp u) / 2 * wker z.re u

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_dTC_dom. -/
theorem cont_dTC_dom (z : ℂ) : Continuous (dTC_dom z) :=
  (cont_lnclamp.div_const 2).mul (cont_wker z.re)

theorem integrableOn_dTC_dom (z : ℂ) : IntegrableOn (dTC_dom z) (Ioi 1) := by
  refine IntegrableOn.congr_fun ((integrableOn_lnk_wker z.re 1).const_mul (1 / 2))
    (fun u _ => ?_) measurableSet_Ioi
  simp only [dTC_dom, pow_one]; ring

/-- ORACLE: spectral-theory/ThetaTailEntire.v : dTC_dom_conv. -/
theorem dTC_dom_conv (z : ℂ) : ∃ I, ImproperCv1 (dTC_dom z) I :=
  ⟨_, ImproperCv1_of_integrableOn (integrableOn_dTC_dom z)⟩

theorem integrableOn_dkerC (z : ℂ) : IntegrableOn (dkerC z) (Ioi 1) :=
  (integrableOn_dTC_dom z).mono' (cont_dkerC z).aestronglyMeasurable.restrict
    (ae_of_all _ fun u => (Cmod_dkerC z u).le)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : dTC. `∫₁^∞ dkerC z` (Lebesgue). -/
noncomputable def dTC (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), dkerC z x

/-- ORACLE: spectral-theory/ThetaTailEntire.v : dTC_spec. -/
theorem dTC_spec (z : ℂ) : CImp (dkerC z) (dTC z) :=
  (CImp_iff _ (fun a b => (cont_dkerC_re z).intervalIntegrable a b)
    (fun a b => (cont_dkerC_im z).intervalIntegrable a b) _).2
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_dkerC z))

/-- ORACLE: spectral-theory/ThetaTailEntire.v : dTC_sig. -/
theorem dTC_sig (z : ℂ) : ∃ I, CImp (dkerC z) I := ⟨_, dTC_spec z⟩

/-! ## Group 3: the multiplicative-shift algebra -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : wshift. `(h/2) · log u`. -/
noncomputable def wshift (h : ℂ) (u : ℝ) : ℂ := h * ((2⁻¹ : ℝ) : ℂ) * (Real.log (clamp u) : ℂ)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : wkerC_shift. -/
theorem wkerC_shift (z h : ℂ) (u : ℝ) :
    wkerC (z + h) u = wkerC z u * Complex.exp (wshift h u) := by
  have hc : ((clamp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (clamp_pos u).ne'
  rw [wkerC, wkerC, show (z + h) / 2 - 1 = (z / 2 - 1) + h * ((2⁻¹ : ℝ) : ℂ) by
    push_cast; ring, Complex.cpow_add _ _ hc, Complex.cpow_def_of_ne_zero hc (h * _),
    ← Complex.ofReal_log (clamp_pos u).le, wshift]
  ring_nf

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Cmod_wshift. -/
theorem Cmod_wshift (h : ℂ) (u : ℝ) : ‖wshift h u‖ = ‖h‖ * (Real.log (clamp u) / 2) := by
  rw [wshift, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.norm_of_nonneg (ln_clamp_nonneg u)]
  ring

/-- ORACLE: spectral-theory/ThetaTailEntire.v : remC. The first-order remainder integrand. -/
noncomputable def remC (z h : ℂ) (u : ℝ) : ℂ := wkerC (z + h) u - wkerC z u - h * dkerC z u

/-- ORACLE: spectral-theory/ThetaTailEntire.v : remC_eq. -/
theorem remC_eq (z h : ℂ) (u : ℝ) :
    remC z h u = wkerC z u * (Complex.exp (wshift h u) - 1 - wshift h u) := by
  rw [remC, wkerC_shift, dkerC, wshift]; push_cast; ring

/-! ## Group 4: the modulus bound on the remainder integrand -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Cmod_remC_le.
`‖remC z h u‖ ≤ ‖h‖² (3/4) (log u)² wker (Re z + 1) u` for `u ≥ 1`, `‖h‖ ≤ 1`. -/
theorem Cmod_remC_le (z h : ℂ) (u : ℝ) (_hu : 1 ≤ u) (hh : ‖h‖ ≤ 1) :
    ‖remC z h u‖ ≤ ‖h‖ ^ 2 * (3 / 4) * (Real.log (clamp u) ^ 2 * wker (z.re + 1) u) := by
  have hc := clamp_pos u
  set L := Real.log (clamp u) with hL
  have hL0 : 0 ≤ L := ln_clamp_nonneg u
  have hW := wker_nonneg z.re u
  have hexp : Real.exp (‖h‖ * (L / 2)) ≤ clamp u ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hc]
    exact Real.exp_le_exp.2 (by rw [← hL]; nlinarith [norm_nonneg h])
  have hfold : wker z.re u * clamp u ^ (1 / 2 : ℝ) = wker (z.re + 1) u := by
    rw [wker, wker, mul_right_comm, ← Real.rpow_add hc]; congr 2; ring
  rw [remC_eq, norm_mul, Cmod_wkerC]
  have hrem := CexpRemainder.Cexpf_remainder (wshift h u)
  rw [Cmod_wshift] at hrem
  have hsq : 0 ≤ 3 * (‖h‖ * (L / 2)) ^ 2 := by positivity
  calc wker z.re u * ‖Complex.exp (wshift h u) - 1 - wshift h u‖
      ≤ wker z.re u * (3 * (‖h‖ * (L / 2)) ^ 2 * Real.exp (‖h‖ * (L / 2))) :=
        mul_le_mul_of_nonneg_left hrem hW
    _ ≤ wker z.re u * (3 * (‖h‖ * (L / 2)) ^ 2 * clamp u ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hsq) hW
    _ = ‖h‖ ^ 2 * (3 / 4) * (L ^ 2 * (wker z.re u * clamp u ^ (1 / 2 : ℝ))) := by ring
    _ = ‖h‖ ^ 2 * (3 / 4) * (L ^ 2 * wker (z.re + 1) u) := by rw [hfold]

/-! ## Group 5: `CImp` assembly and convergence of `∫ ‖remC‖` -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : CImp_minus. -/
theorem CImp_minus (f g : ℝ → ℂ)
    (hre_f : ∀ a b, IntervalIntegrable (fun u => (f u).re) volume a b)
    (him_f : ∀ a b, IntervalIntegrable (fun u => (f u).im) volume a b)
    (hre_g : ∀ a b, IntervalIntegrable (fun u => (g u).re) volume a b)
    (him_g : ∀ a b, IntervalIntegrable (fun u => (g u).im) volume a b) (I J : ℂ)
    (hI : CImp f I) (hJ : CImp g J) : CImp (fun u => f u - g u) (I - J) := by
  have hf := fun a b => CImproperIntegral.intervalIntegrable_of_re_im (hre_f a b) (him_f a b)
  have hg := fun a b => CImproperIntegral.intervalIntegrable_of_re_im (hre_g a b) (him_g a b)
  rw [CImp_iff f hre_f him_f] at hI
  rw [CImp_iff g hre_g him_g] at hJ
  rw [CImp_iff _ (fun a b => by simpa using (hre_f a b).sub (hre_g a b))
    (fun a b => by simpa using (him_f a b).sub (him_g a b))]
  exact (hI.sub hJ).congr fun A => (intervalIntegral.integral_sub (hf 1 A) (hg 1 A)).symm

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_minus. -/
theorem Ccont_minus (a b : ℝ → ℂ) (ha : Ccont a) (hb : Ccont b) : Ccont fun u => a u - b u :=
  (Ccont_iff _).2 (((Ccont_iff _).1 ha).sub ((Ccont_iff _).1 hb))

theorem cont_remC (z h : ℂ) : Continuous (remC z h) :=
  ((cont_wkerC (z + h)).sub (cont_wkerC z)).sub (continuous_const.mul (cont_dkerC z))

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Ccont_remC. -/
theorem Ccont_remC (z h : ℂ) : Ccont (remC z h) := (Ccont_iff _).2 (cont_remC z h)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_Cmod_remC. -/
theorem cont_Cmod_remC (z h : ℂ) : Continuous fun u => ‖remC z h u‖ := (cont_remC z h).norm

/-- ORACLE: spectral-theory/ThetaTailEntire.v : cont_remC_dom. -/
theorem cont_remC_dom (z h : ℂ) :
    Continuous fun u => ‖h‖ ^ 2 * (3 / 4) * (Real.log (clamp u) ^ 2 * wker (z.re + 1) u) :=
  continuous_const.mul (cont_lnk_wker _ 2)

/-- ORACLE: spectral-theory/ThetaTailEntire.v : remC_dom_conv. -/
theorem remC_dom_conv (z h : ℂ) :
    ImproperCv1 (fun u => ‖h‖ ^ 2 * (3 / 4) * (Real.log (clamp u) ^ 2 * wker (z.re + 1) u))
      (‖h‖ ^ 2 * (3 / 4) * lnkI (z.re + 1) 2) :=
  (ImproperCv1_iff _ _).2 (CImproperIntegral.improper_scal _ _
    ((ImproperCv1_iff _ _).1 (lnk_wker_spec (z.re + 1) 2)))

theorem integrableOn_remC (z h : ℂ) : IntegrableOn (remC z h) (Ioi 1) :=
  ((integrableOn_wkerC (z + h)).sub (integrableOn_wkerC z)).sub
    ((integrableOn_dkerC z).const_mul h)

theorem integral_remC (z h : ℂ) :
    ∫ x in Ioi (1 : ℝ), remC z h x = TC (z + h) - TC z - h * dTC z := by
  have h1 := integral_sub ((integrableOn_wkerC (z + h)).sub (integrableOn_wkerC z))
    ((integrableOn_dkerC z).const_mul h)
  have h2 := integral_sub (integrableOn_wkerC (z + h)) (integrableOn_wkerC z)
  simp only [Pi.sub_apply] at h1 h2
  have h3 : ∫ x in Ioi (1 : ℝ), h * dkerC z x = h * ∫ x in Ioi (1 : ℝ), dkerC z x :=
    integral_const_mul h _
  rw [h3] at h1
  rw [TC, TC, dTC, ← h2, ← h1]
  rfl

/-- ORACLE: spectral-theory/ThetaTailEntire.v : remC_CImp. -/
theorem remC_CImp (z h : ℂ) : CImp (remC z h) (TC (z + h) - TC z - h * dTC z) := by
  rw [← integral_remC]
  exact (CImp_iff _ (fun a b => (Ccont_remC z h).1.intervalIntegrable a b)
    (fun a b => (Ccont_remC z h).2.intervalIntegrable a b) _).2
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_remC z h))

/-- ORACLE: spectral-theory/ThetaTailEntire.v : Cmod_remC_conv.
(The hypothesis `‖h‖ ≤ 1` is not needed.) -/
theorem Cmod_remC_conv (z h : ℂ) (_hh : ‖h‖ ≤ 1) :
    ∃ J, ImproperCv1 (fun u => ‖remC z h u‖) J :=
  ⟨_, ImproperCv1_of_integrableOn (integrableOn_remC z h).norm⟩

/-! ## Group 6: `TC` is entire -/

/-- ORACLE: spectral-theory/ThetaTailEntire.v : TC_deriv_bound.
`‖TC(z+h) − TC z − dTC z · h‖ ≤ ‖h‖² (3/4) ∫₁^∞ (log u)² wker (Re z + 1)` for `‖h‖ ≤ 1`. -/
theorem TC_deriv_bound (z h : ℂ) (hh : ‖h‖ ≤ 1) :
    ‖TC (z + h) - TC z - dTC z * h‖ ≤ ‖h‖ ^ 2 * (3 / 4) * lnkI (z.re + 1) 2 := by
  rw [mul_comm (dTC z) h, ← integral_remC, lnkI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_lnk_wker _ 2).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact Cmod_remC_le z h u (le_of_lt hu) hh

/-- ORACLE: spectral-theory/ThetaTailEntire.v : TC_entire.
**`TC` is complex-differentiable at every `z`, with derivative `dTC z`.** -/
theorem TC_entire (z : ℂ) : Holomorphic.is_Cderiv TC z (dTC z) := by
  intro eps heps
  set K := 3 / 4 * lnkI (z.re + 1) 2 with hK_def
  have hK : 0 ≤ K := by have := lnkI_nonneg (z.re + 1) 2; positivity
  have hd : 0 < eps / (K + 1) := by positivity
  refine ⟨min 1 (eps / (K + 1)), lt_min one_pos hd, fun h hlt => ?_⟩
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hlt2 : ‖h‖ < eps / (K + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hcK : ‖h‖ * (K + 1) < eps := by rwa [lt_div_iff₀ (by positivity)] at hlt2
  refine (TC_deriv_bound z h hh1).trans ?_
  have hn := norm_nonneg h
  calc ‖h‖ ^ 2 * (3 / 4) * lnkI (z.re + 1) 2 = ‖h‖ * (‖h‖ * K) := by rw [hK_def]; ring
    _ ≤ ‖h‖ * eps := mul_le_mul_of_nonneg_left (by nlinarith) hn
    _ = eps * ‖h‖ := mul_comm _ _

/-! ## Beyond Rocq: `TC` in mathlib's and the repository's language -/

/-- `HasDerivAt TC (dTC z) z`. -/
theorem hasDerivAt_TC (z : ℂ) : HasDerivAt TC (dTC z) z :=
  (Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (TC_entire z)

/-- **`TC` is entire.** -/
theorem differentiable_TC : Differentiable ℂ TC := fun z => (hasDerivAt_TC z).differentiableAt

/-- `deriv TC = dTC`. -/
theorem deriv_TC : deriv TC = dTC := funext fun z => (hasDerivAt_TC z).deriv

/-- `TC z = ∫_{(1,∞)} u^{z/2−1} ψ(u) du = TDLean.FE.mellinTail (z/2 − 1)`. -/
theorem TC_eq_mellinTail (z : ℂ) : TC z = TDLean.FE.mellinTail (z / 2 - 1) := by
  rw [TC, TDLean.FE.mellinTail]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [wkerC, clamp_id u (le_of_lt hu), RiemannPsi.Psi_eq_psiNat, TDLean.FE.psiTheta_eq_psiNat,
    mul_comm]

end TDLean.Spectral.ThetaTailEntire
