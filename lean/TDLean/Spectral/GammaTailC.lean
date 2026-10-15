/-
  TDLean.Spectral.GammaTailC

  ORACLE: spectral-theory/GammaTailC.v

  WHAT IS PROVED. All 25 Rocq lemmas/theorems and the 13 definitions (`gtkC`, `cont_gtkC_re`,
  `cont_gtkC_im`, `gtailC_sig`, `gtailC`, `dgtkC`, `cont_dgtkC_re/_im`, `dgtail_dom`,
  `dgtailC_sig`, `dgtailC`, `gshift`, `remGtC`). The complex Γ-tail
      `gtailC z = ∫₁^∞ u^{z−1} e^{−u} du`,    `gtkC z u = (max 1 u)^{z−1} e^{−max 1 u}`,
  converges for every `z ∈ ℂ` (`‖gtkC z u‖ = gtk (Re z) 1 u`, `Cmod_gtkC`), extends the real
  tail `gtail s 1` (`gtailC_agree`) and is entire with derivative
  `dgtailC z = ∫₁^∞ log u · u^{z−1} e^{−u} du` (`gtailC_entire`), via the remainder bound
  `‖remGtC z h u‖ ≤ 3‖h‖² (log u)² gtk (Re z + 1) 1 u` for `‖h‖ ≤ 1` (`Cmod_remGtC_le`).
  The file is a clone of `ThetaTailEntire.v`; its `Ccont` toolkit is reused from there.

  TRANSCRIPTION. As in `ThetaTailEntire`: `C` is `ℂ`, `Cpw c w` is `(c : ℂ) ^ w` for `c > 0`
  (bridge `gtkC_eq_coq`), `Cexpf` is `Complex.exp`, `Cmod` is `‖·‖`, `CImp` is
  `CImproperIntegral.CImp`. Rocq's `gtailC`, `dgtailC` (`proj1_sig` of `CImp_abs`) are the
  Lebesgue integrals over `(1, ∞)` (the limit is unique; `gtailC_spec`, `dgtailC_spec`);
  `proj1_sig (lnk_gtk_conv s k)` is `lnkG s k`. `{I | …}` definitions become `∃ I, …`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `hasDerivAt_gtailC`, `differentiable_gtailC` (entire), `deriv_gtailC`.
  * `gtailC_eq_integral`: `gtailC z = ∫_{(1,∞)} e^{−t} t^{z−1} dt` (mathlib's integrand of
    `Complex.GammaIntegral`).
  * `gnearC_add_gtailC`: for `Re z > 0`, `∫_{(0,1]} e^{−t} t^{z−1} dt + gtailC z = Γ(z)`
    (`Complex.Gamma`). So `Γ(z) − gtailC z` is the near piece and `gtailC` is the entire
    "upper incomplete" part `Γ(z, 1)`.

  FINDINGS. All true as stated, none vacuous. `lnk_gtk_le` holds for every `u` (the clamp
  makes `1 ≤ u` unnecessary); `Cmod_remGtC_conv` does not need `‖h‖ ≤ 1`
  (`integrableOn_remGtC`). The remainder constant `3` comes from `Cexpf_remainder`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.GammaReal
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace TDLean.Spectral.GammaTailC

open Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff ImproperCv1_of_integrableOn)
open TDLean.Spectral.CImproperIntegral (CImp CImp_iff)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id cont_clamp)
open TDLean.Spectral.GammaReal (gtk gtk_nonneg cont_gtk gtk_int gtail integrableOn_gtk)
open TDLean.Spectral.ThetaTailEntire (Ccont Ccont_iff cont_lnclamp ln_clamp_nonneg ln_clamp_le)

/-! ## The kernel -/

/-- ORACLE: spectral-theory/GammaTailC.v : gtkC. `(max 1 u)^{z−1} · e^{−max 1 u}`. -/
noncomputable def gtkC (z : ℂ) (u : ℝ) : ℂ :=
  ((clamp u : ℝ) : ℂ) ^ (z - 1) * (Real.exp (-clamp u) : ℂ)

/-- Bridge: Rocq's `Cpw` form is `gtkC` (the base `max 1 u` is positive). -/
theorem gtkC_eq_coq (z : ℂ) (u : ℝ) :
    CexpFull.Cpw (clamp u) (z - 1) * (Real.exp (-clamp u) : ℂ) = gtkC z u := by
  rw [CexpFull.Cpw_eq_cpow (clamp_pos u), gtkC]

/-- ORACLE: spectral-theory/GammaTailC.v : Cmod_gtkC. `‖gtkC z u‖ = gtk (Re z) 1 u`. -/
theorem Cmod_gtkC (z : ℂ) (u : ℝ) : ‖gtkC z u‖ = gtk z.re 1 u := by
  rw [gtkC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos (clamp_pos u), gtk, one_mul]
  simp

/-- ORACLE: spectral-theory/GammaTailC.v : gtkC_real. -/
theorem gtkC_real (s u : ℝ) : gtkC (s : ℂ) u = (gtk s 1 u : ℂ) := by
  rw [gtkC, gtk, one_mul, Complex.ofReal_mul, Complex.ofReal_cpow (clamp_pos u).le]
  push_cast; ring

theorem cont_gtkC (z : ℂ) : Continuous (gtkC z) :=
  ((Complex.continuous_ofReal.comp cont_clamp).cpow continuous_const
      fun u => Complex.ofReal_mem_slitPlane.2 (clamp_pos u)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp cont_clamp.neg))

/-- ORACLE: spectral-theory/GammaTailC.v : Ccont_gtkC. -/
theorem Ccont_gtkC (z : ℂ) : Ccont (gtkC z) := (Ccont_iff _).2 (cont_gtkC z)

/-- ORACLE: spectral-theory/GammaTailC.v : cont_gtkC_re. -/
theorem cont_gtkC_re (z : ℂ) : Continuous fun u => (gtkC z u).re := (Ccont_gtkC z).1

/-- ORACLE: spectral-theory/GammaTailC.v : cont_gtkC_im. -/
theorem cont_gtkC_im (z : ℂ) : Continuous fun u => (gtkC z u).im := (Ccont_gtkC z).2

theorem integrableOn_gtkC (z : ℂ) : IntegrableOn (gtkC z) (Ioi 1) :=
  (integrableOn_gtk z.re 1 one_pos).mono' (cont_gtkC z).aestronglyMeasurable.restrict
    (ae_of_all _ fun u => (Cmod_gtkC z u).le)

/-! ## The complex tail `gtailC z = ∫₁^∞ gtkC z` -/

/-- ORACLE: spectral-theory/GammaTailC.v : gtailC. `∫₁^∞ gtkC z` (Lebesgue, on `(1, ∞)`). -/
noncomputable def gtailC (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), gtkC z x

/-- ORACLE: spectral-theory/GammaTailC.v : gtailC_spec. -/
theorem gtailC_spec (z : ℂ) : CImp (gtkC z) (gtailC z) :=
  (CImp_iff _ (fun a b => (cont_gtkC_re z).intervalIntegrable a b)
    (fun a b => (cont_gtkC_im z).intervalIntegrable a b) _).2
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_gtkC z))

/-- ORACLE: spectral-theory/GammaTailC.v : gtailC_sig. The improper integral exists. -/
theorem gtailC_sig (z : ℂ) : ∃ I, CImp (gtkC z) I := ⟨_, gtailC_spec z⟩

/-- ORACLE: spectral-theory/GammaTailC.v : gtailC_agree. `gtailC s = gtail s 1` at real `s`. -/
theorem gtailC_agree (s : ℝ) : gtailC (s : ℂ) = (gtail s 1 : ℂ) := by
  rw [gtailC, gtail]
  simp_rw [gtkC_real]
  exact integral_ofReal

/-! ## The `log`-weighted tails -/

/-- ORACLE: spectral-theory/GammaTailC.v : cont_lnk_gtk. -/
theorem cont_lnk_gtk (s : ℝ) (k : ℕ) :
    Continuous fun u => Real.log (clamp u) ^ k * gtk s 1 u :=
  (cont_lnclamp.pow k).mul (cont_gtk s 1)

/-- ORACLE: spectral-theory/GammaTailC.v : lnk_gtk_le.
`(log u)^k · gtk s 1 u ≤ gtk (s + k) 1 u` (for every `u`; Rocq assumes `1 ≤ u`). -/
theorem lnk_gtk_le (s : ℝ) (k : ℕ) (u : ℝ) (_hu : 1 ≤ u) :
    Real.log (clamp u) ^ k * gtk s 1 u ≤ gtk (s + k) 1 u := by
  have hc := clamp_pos u
  have hpow : Real.log (clamp u) ^ k ≤ clamp u ^ k :=
    pow_le_pow_left₀ (ln_clamp_nonneg u) (ln_clamp_le u) k
  calc Real.log (clamp u) ^ k * gtk s 1 u ≤ clamp u ^ k * gtk s 1 u :=
        mul_le_mul_of_nonneg_right hpow (gtk_nonneg s 1 u)
    _ = gtk (s + k) 1 u := by
        rw [gtk, gtk, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hc,
          show (k : ℝ) + (s - 1) = s + k - 1 by ring]

theorem integrableOn_lnk_gtk (s : ℝ) (k : ℕ) :
    IntegrableOn (fun u => Real.log (clamp u) ^ k * gtk s 1 u) (Ioi 1) := by
  refine (integrableOn_gtk (s + k) 1 one_pos).mono'
    (cont_lnk_gtk s k).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (ln_clamp_nonneg u) k) (gtk_nonneg s 1 u))]
  exact lnk_gtk_le s k u (le_of_lt hu)

/-- The value of the `log`-weighted tail (Rocq: `proj1_sig (lnk_gtk_conv s k)`). -/
noncomputable def lnkG (s : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Ioi (1 : ℝ), Real.log (clamp x) ^ k * gtk s 1 x

theorem lnk_gtk_spec (s : ℝ) (k : ℕ) :
    ImproperCv1 (fun u => Real.log (clamp u) ^ k * gtk s 1 u) (lnkG s k) :=
  ImproperCv1_of_integrableOn (integrableOn_lnk_gtk s k)

/-- ORACLE: spectral-theory/GammaTailC.v : lnk_gtk_conv. -/
theorem lnk_gtk_conv (s : ℝ) (k : ℕ) :
    ∃ I, ImproperCv1 (fun u => Real.log (clamp u) ^ k * gtk s 1 u) I :=
  ⟨_, lnk_gtk_spec s k⟩

theorem lnkG_nonneg (s : ℝ) (k : ℕ) : 0 ≤ lnkG s k :=
  setIntegral_nonneg measurableSet_Ioi fun u _ =>
    mul_nonneg (pow_nonneg (ln_clamp_nonneg u) k) (gtk_nonneg s 1 u)

/-! ## The derivative kernel `dgtkC = log(max 1 u) · gtkC` -/

/-- ORACLE: spectral-theory/GammaTailC.v : dgtkC. `log(max 1 u) · gtkC z u`. -/
noncomputable def dgtkC (z : ℂ) (u : ℝ) : ℂ := (Real.log (clamp u) : ℂ) * gtkC z u

/-- ORACLE: spectral-theory/GammaTailC.v : Cmod_dgtkC. -/
theorem Cmod_dgtkC (z : ℂ) (u : ℝ) : ‖dgtkC z u‖ = Real.log (clamp u) * gtk z.re 1 u := by
  rw [dgtkC, norm_mul, Complex.norm_real, Cmod_gtkC, Real.norm_of_nonneg (ln_clamp_nonneg u)]

theorem cont_dgtkC (z : ℂ) : Continuous (dgtkC z) :=
  (Complex.continuous_ofReal.comp cont_lnclamp).mul (cont_gtkC z)

/-- ORACLE: spectral-theory/GammaTailC.v : Ccont_dgtkC. -/
theorem Ccont_dgtkC (z : ℂ) : Ccont (dgtkC z) := (Ccont_iff _).2 (cont_dgtkC z)

/-- ORACLE: spectral-theory/GammaTailC.v : cont_dgtkC_re. -/
theorem cont_dgtkC_re (z : ℂ) : Continuous fun u => (dgtkC z u).re := (Ccont_dgtkC z).1

/-- ORACLE: spectral-theory/GammaTailC.v : cont_dgtkC_im. -/
theorem cont_dgtkC_im (z : ℂ) : Continuous fun u => (dgtkC z u).im := (Ccont_dgtkC z).2

/-- ORACLE: spectral-theory/GammaTailC.v : dgtail_dom. `log(max 1 u) · gtk (Re z) 1 u`. -/
noncomputable def dgtail_dom (z : ℂ) (u : ℝ) : ℝ := Real.log (clamp u) * gtk z.re 1 u

/-- ORACLE: spectral-theory/GammaTailC.v : cont_dgtail_dom. -/
theorem cont_dgtail_dom (z : ℂ) : Continuous (dgtail_dom z) :=
  cont_lnclamp.mul (cont_gtk z.re 1)

theorem integrableOn_dgtail_dom (z : ℂ) : IntegrableOn (dgtail_dom z) (Ioi 1) :=
  (integrableOn_lnk_gtk z.re 1).congr_fun (fun u _ => by simp only [dgtail_dom, pow_one])
    measurableSet_Ioi

/-- ORACLE: spectral-theory/GammaTailC.v : dgtail_dom_conv. -/
theorem dgtail_dom_conv (z : ℂ) : ∃ I, ImproperCv1 (dgtail_dom z) I :=
  ⟨_, ImproperCv1_of_integrableOn (integrableOn_dgtail_dom z)⟩

theorem integrableOn_dgtkC (z : ℂ) : IntegrableOn (dgtkC z) (Ioi 1) :=
  (integrableOn_dgtail_dom z).mono' (cont_dgtkC z).aestronglyMeasurable.restrict
    (ae_of_all _ fun u => (Cmod_dgtkC z u).le)

/-- ORACLE: spectral-theory/GammaTailC.v : dgtailC. `∫₁^∞ dgtkC z` (Lebesgue). -/
noncomputable def dgtailC (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), dgtkC z x

/-- ORACLE: spectral-theory/GammaTailC.v : dgtailC_spec. -/
theorem dgtailC_spec (z : ℂ) : CImp (dgtkC z) (dgtailC z) :=
  (CImp_iff _ (fun a b => (cont_dgtkC_re z).intervalIntegrable a b)
    (fun a b => (cont_dgtkC_im z).intervalIntegrable a b) _).2
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_dgtkC z))

/-- ORACLE: spectral-theory/GammaTailC.v : dgtailC_sig. -/
theorem dgtailC_sig (z : ℂ) : ∃ I, CImp (dgtkC z) I := ⟨_, dgtailC_spec z⟩

/-! ## The multiplicative shift and the remainder -/

/-- ORACLE: spectral-theory/GammaTailC.v : gshift. `h · log(max 1 u)`. -/
noncomputable def gshift (h : ℂ) (u : ℝ) : ℂ := h * (Real.log (clamp u) : ℂ)

/-- ORACLE: spectral-theory/GammaTailC.v : gtkC_shift. -/
theorem gtkC_shift (z h : ℂ) (u : ℝ) :
    gtkC (z + h) u = gtkC z u * Complex.exp (gshift h u) := by
  have hc : ((clamp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (clamp_pos u).ne'
  rw [gtkC, gtkC, show z + h - 1 = (z - 1) + h by ring, Complex.cpow_add _ _ hc,
    Complex.cpow_def_of_ne_zero hc h, ← Complex.ofReal_log (clamp_pos u).le, gshift]
  ring_nf

/-- ORACLE: spectral-theory/GammaTailC.v : Cmod_gshift. -/
theorem Cmod_gshift (h : ℂ) (u : ℝ) : ‖gshift h u‖ = ‖h‖ * Real.log (clamp u) := by
  rw [gshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ln_clamp_nonneg u)]

/-- ORACLE: spectral-theory/GammaTailC.v : remGtC. The first-order remainder integrand. -/
noncomputable def remGtC (z h : ℂ) (u : ℝ) : ℂ := gtkC (z + h) u - gtkC z u - h * dgtkC z u

/-- ORACLE: spectral-theory/GammaTailC.v : remGtC_eq. -/
theorem remGtC_eq (z h : ℂ) (u : ℝ) :
    remGtC z h u = gtkC z u * (Complex.exp (gshift h u) - 1 - gshift h u) := by
  rw [remGtC, gtkC_shift, dgtkC, gshift]; ring

/-- ORACLE: spectral-theory/GammaTailC.v : Cmod_remGtC_le.
`‖remGtC z h u‖ ≤ ‖h‖² · 3 · (log u)² gtk (Re z + 1) 1 u` for `u ≥ 1`, `‖h‖ ≤ 1`. -/
theorem Cmod_remGtC_le (z h : ℂ) (u : ℝ) (_hu : 1 ≤ u) (hh : ‖h‖ ≤ 1) :
    ‖remGtC z h u‖ ≤ ‖h‖ ^ 2 * 3 * (Real.log (clamp u) ^ 2 * gtk (z.re + 1) 1 u) := by
  have hc := clamp_pos u
  set L := Real.log (clamp u) with hL
  have hL0 : 0 ≤ L := ln_clamp_nonneg u
  have hG := gtk_nonneg z.re 1 u
  have hexp : Real.exp (‖h‖ * L) ≤ clamp u ^ (1 : ℝ) := by
    rw [Real.rpow_def_of_pos hc]
    exact Real.exp_le_exp.2 (by rw [← hL]; nlinarith [norm_nonneg h])
  have hfold : gtk z.re 1 u * clamp u ^ (1 : ℝ) = gtk (z.re + 1) 1 u := by
    rw [gtk, gtk, mul_right_comm, ← Real.rpow_add hc]; congr 2; ring
  rw [remGtC_eq, norm_mul, Cmod_gtkC]
  have hrem := CexpRemainder.Cexpf_remainder (gshift h u)
  rw [Cmod_gshift] at hrem
  have hsq : 0 ≤ 3 * (‖h‖ * L) ^ 2 := by positivity
  calc gtk z.re 1 u * ‖Complex.exp (gshift h u) - 1 - gshift h u‖
      ≤ gtk z.re 1 u * (3 * (‖h‖ * L) ^ 2 * Real.exp (‖h‖ * L)) :=
        mul_le_mul_of_nonneg_left hrem hG
    _ ≤ gtk z.re 1 u * (3 * (‖h‖ * L) ^ 2 * clamp u ^ (1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hsq) hG
    _ = ‖h‖ ^ 2 * 3 * (L ^ 2 * (gtk z.re 1 u * clamp u ^ (1 : ℝ))) := by ring
    _ = ‖h‖ ^ 2 * 3 * (L ^ 2 * gtk (z.re + 1) 1 u) := by rw [hfold]

/-! ## Assembly -/

theorem cont_remGtC (z h : ℂ) : Continuous (remGtC z h) :=
  ((cont_gtkC (z + h)).sub (cont_gtkC z)).sub (continuous_const.mul (cont_dgtkC z))

/-- ORACLE: spectral-theory/GammaTailC.v : Ccont_remGtC. -/
theorem Ccont_remGtC (z h : ℂ) : Ccont (remGtC z h) := (Ccont_iff _).2 (cont_remGtC z h)

/-- ORACLE: spectral-theory/GammaTailC.v : cont_Cmod_remGtC. -/
theorem cont_Cmod_remGtC (z h : ℂ) : Continuous fun u => ‖remGtC z h u‖ :=
  (cont_remGtC z h).norm

/-- ORACLE: spectral-theory/GammaTailC.v : cont_remGtC_dom. -/
theorem cont_remGtC_dom (z h : ℂ) :
    Continuous fun u => ‖h‖ ^ 2 * 3 * (Real.log (clamp u) ^ 2 * gtk (z.re + 1) 1 u) :=
  continuous_const.mul (cont_lnk_gtk _ 2)

/-- ORACLE: spectral-theory/GammaTailC.v : remGtC_dom_conv. -/
theorem remGtC_dom_conv (z h : ℂ) :
    ImproperCv1 (fun u => ‖h‖ ^ 2 * 3 * (Real.log (clamp u) ^ 2 * gtk (z.re + 1) 1 u))
      (‖h‖ ^ 2 * 3 * lnkG (z.re + 1) 2) :=
  (ImproperCv1_iff _ _).2 (CImproperIntegral.improper_scal _ _
    ((ImproperCv1_iff _ _).1 (lnk_gtk_spec (z.re + 1) 2)))

theorem integrableOn_remGtC (z h : ℂ) : IntegrableOn (remGtC z h) (Ioi 1) :=
  ((integrableOn_gtkC (z + h)).sub (integrableOn_gtkC z)).sub
    ((integrableOn_dgtkC z).const_mul h)

theorem integral_remGtC (z h : ℂ) :
    ∫ x in Ioi (1 : ℝ), remGtC z h x = gtailC (z + h) - gtailC z - h * dgtailC z := by
  have h1 := integral_sub ((integrableOn_gtkC (z + h)).sub (integrableOn_gtkC z))
    ((integrableOn_dgtkC z).const_mul h)
  have h2 := integral_sub (integrableOn_gtkC (z + h)) (integrableOn_gtkC z)
  simp only [Pi.sub_apply] at h1 h2
  have h3 : ∫ x in Ioi (1 : ℝ), h * dgtkC z x = h * ∫ x in Ioi (1 : ℝ), dgtkC z x :=
    integral_const_mul h _
  rw [h3] at h1
  rw [gtailC, gtailC, dgtailC, ← h2, ← h1]
  rfl

/-- ORACLE: spectral-theory/GammaTailC.v : remGtC_CImp. -/
theorem remGtC_CImp (z h : ℂ) :
    CImp (remGtC z h) (gtailC (z + h) - gtailC z - h * dgtailC z) := by
  rw [← integral_remGtC]
  exact (CImp_iff _ (fun a b => (Ccont_remGtC z h).1.intervalIntegrable a b)
    (fun a b => (Ccont_remGtC z h).2.intervalIntegrable a b) _).2
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_remGtC z h))

/-- ORACLE: spectral-theory/GammaTailC.v : Cmod_remGtC_conv.
(The hypothesis `‖h‖ ≤ 1` is not needed.) -/
theorem Cmod_remGtC_conv (z h : ℂ) (_hh : ‖h‖ ≤ 1) :
    ∃ J, ImproperCv1 (fun u => ‖remGtC z h u‖) J :=
  ⟨_, ImproperCv1_of_integrableOn (integrableOn_remGtC z h).norm⟩

/-- ORACLE: spectral-theory/GammaTailC.v : gtailC_deriv_bound.
`‖gtailC(z+h) − gtailC z − dgtailC z · h‖ ≤ 3‖h‖² ∫₁^∞ (log u)² gtk (Re z + 1) 1`. -/
theorem gtailC_deriv_bound (z h : ℂ) (hh : ‖h‖ ≤ 1) :
    ‖gtailC (z + h) - gtailC z - dgtailC z * h‖ ≤ ‖h‖ ^ 2 * 3 * lnkG (z.re + 1) 2 := by
  rw [mul_comm (dgtailC z) h, ← integral_remGtC, lnkG, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_lnk_gtk _ 2).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact Cmod_remGtC_le z h u (le_of_lt hu) hh

/-- ORACLE: spectral-theory/GammaTailC.v : gtailC_entire.
**`gtailC` is complex-differentiable at every `z`, with derivative `dgtailC z`.** -/
theorem gtailC_entire (z : ℂ) : Holomorphic.is_Cderiv gtailC z (dgtailC z) := by
  intro eps heps
  set K := 3 * lnkG (z.re + 1) 2 with hK_def
  have hK : 0 ≤ K := by have := lnkG_nonneg (z.re + 1) 2; positivity
  have hd : 0 < eps / (K + 1) := by positivity
  refine ⟨min 1 (eps / (K + 1)), lt_min one_pos hd, fun h hlt => ?_⟩
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hlt2 : ‖h‖ < eps / (K + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hcK : ‖h‖ * (K + 1) < eps := by rwa [lt_div_iff₀ (by positivity)] at hlt2
  refine (gtailC_deriv_bound z h hh1).trans ?_
  have hn := norm_nonneg h
  calc ‖h‖ ^ 2 * 3 * lnkG (z.re + 1) 2 = ‖h‖ * (‖h‖ * K) := by rw [hK_def]; ring
    _ ≤ ‖h‖ * eps := mul_le_mul_of_nonneg_left (by nlinarith) hn
    _ = eps * ‖h‖ := mul_comm _ _

/-! ## Beyond Rocq: `gtailC` in mathlib's language -/

/-- `HasDerivAt gtailC (dgtailC z) z`. -/
theorem hasDerivAt_gtailC (z : ℂ) : HasDerivAt gtailC (dgtailC z) z :=
  (Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (gtailC_entire z)

/-- **`gtailC` is entire.** -/
theorem differentiable_gtailC : Differentiable ℂ gtailC := fun z =>
  (hasDerivAt_gtailC z).differentiableAt

/-- `deriv gtailC = dgtailC`. -/
theorem deriv_gtailC : deriv gtailC = dgtailC := funext fun z => (hasDerivAt_gtailC z).deriv

/-- `gtailC z = ∫_{(1,∞)} e^{−t} t^{z−1} dt` (the integrand of `Complex.GammaIntegral`). -/
theorem gtailC_eq_integral (z : ℂ) :
    gtailC z = ∫ t in Ioi (1 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1) := by
  rw [gtailC]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [gtkC, clamp_id u (le_of_lt hu)]
  ring

/-- **`∫_{(0,1]} e^{−t} t^{z−1} dt + gtailC z = Γ(z)`** for `Re z > 0` (mathlib's
`Complex.Gamma`). -/
theorem gnearC_add_gtailC (z : ℂ) (hz : 0 < z.re) :
    (∫ t in Ioc (0 : ℝ) 1, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)) + gtailC z =
      Complex.Gamma z := by
  have hI := Complex.GammaIntegral_convergent hz
  rw [gtailC_eq_integral, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi zero_le_one)),
    Ioc_union_Ioi_eq_Ioi zero_le_one, Complex.Gamma_eq_integral hz, Complex.GammaIntegral]

end TDLean.Spectral.GammaTailC
