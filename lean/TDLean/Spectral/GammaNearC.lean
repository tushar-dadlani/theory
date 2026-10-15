/-
  TDLean.Spectral.GammaNearC

  ORACLE: spectral-theory/GammaNearC.v

  WHAT IS PROVED. All 10 Rocq lemmas and the 5 definitions (`gnkC`, `Hre_gnkC`, `Him_gnkC`,
  `gnearC_sig`, `gnearC`). The complex Γ near-0 piece
      `gnearC z = ∫_{(0,1]} u^{z−1} e^{−u} du`,     `gnkC z u = Cpw u (z−1) · e^{−u}`,
  converges for `Re z > 0` (`gnearC_spec`, since `‖gnkC z u‖ = gnk (Re z) 1 u`, `Cmod_gnkC`)
  and extends the real near piece `gnear s 1` (`gnearC_agree`). `improper_zero0` is the
  zero integral over `(0,1]`; `cont_Re_gnkC`, `cont_Im_gnkC` give continuity on `(0, ∞)`.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `continuity_pt` is `ContinuousAt`; `Cpw` is
  `CexpFull.Cpw` (Rocq's raw base, no clamp; `Cpw u w = (u : ℂ) ^ w` for `u > 0`,
  `gnkC_eq_cpow`). Rocq's `gnk` uses `Rpower`, so `Cmod_gnkC`, `gnkC_real` are stated for
  every `u` with the literal `GammaReal.gnk_coq` and for `u > 0` with `gnk` (`Cmod_gnkC'`).
  `CImp0` is `CImpZero.CImp0`; the Riemann witnesses `Hre_gnkC`, `Him_gnkC` become gated
  interval integrability. Rocq's `gnearC z Hz` (`proj1_sig` of `CImp0_abs`) is here the
  Lebesgue integral over `(0,1]` without the witness (the limit is unique; `gnearC_spec`
  is the Rocq property); `{I | …}` becomes `∃ I, …`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `gnearC_eq_integral`: `gnearC z = ∫_{(0,1]} e^{−t} t^{z−1} dt` (the integrand of
    `Complex.GammaIntegral`).
  * `gnearC_add_gtailC`: `gnearC z + GammaTailC.gtailC z = Complex.Gamma z` for `Re z > 0`.
  * `gnearC_eq_Gamma_sub`: `gnearC z = Γ(z) − Γ(z, 1)` (lower incomplete `γ(z, 1)`).

  FINDINGS. All true as stated, none vacuous. `gnearC_agree` needs no hypothesis in Lean
  (both sides are Lebesgue integrals and `∫ (f : ℂ) = (∫ f : ℂ)` always); the Rocq witnesses
  are kept unused. `Cmod_gnkC`, `gnkC_real` hold for every real `u` only through Rocq's
  conventions `ln u = 0`, `Rpower u a = 1` for `u ≤ 0`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CImpZero
import TDLean.Spectral.CPowBase
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GammaTailC

namespace TDLean.Spectral.GammaNearC

open Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff)
open TDLean.Spectral.CImpZero (CImp0 CImp0_iff cont_pos_RI improper_unique0)
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow Cpw_mod Cpw_RtoC)
open TDLean.Spectral.GammaReal (gnk gnk_coq gnk_coq_eq gnear integrableOn_gnk_Ioc
  continuousOn_gnk)

/-- ORACLE: spectral-theory/GammaNearC.v : improper_zero0. `∫_{(0,1]} 0 = 0`. -/
theorem improper_zero0 : ImproperCv0 (fun _ => 0) 0 := by
  rw [ImproperCv0_iff]; simp

/-- ORACLE: spectral-theory/GammaNearC.v : gnkC. `Cpw u (z − 1) · e^{−u}` (raw `u`). -/
noncomputable def gnkC (z : ℂ) (u : ℝ) : ℂ := Cpw u (z - 1) * (Real.exp (-u) : ℂ)

/-- Bridge: for `u > 0`, `gnkC z u = u^{z−1} e^{−u}` with mathlib's `cpow`. -/
theorem gnkC_eq_cpow (z : ℂ) {u : ℝ} (hu : 0 < u) :
    gnkC z u = (u : ℂ) ^ (z - 1) * (Real.exp (-u) : ℂ) := by
  rw [gnkC, Cpw_eq_cpow hu]

/-- ORACLE: spectral-theory/GammaNearC.v : Re_gnkC_eq. -/
theorem Re_gnkC_eq (z : ℂ) (u : ℝ) : (gnkC z u).re = (Cpw u (z - 1)).re * Real.exp (-u) := by
  simp [gnkC, Complex.mul_re, -Complex.ofReal_exp]

/-- ORACLE: spectral-theory/GammaNearC.v : Im_gnkC_eq. -/
theorem Im_gnkC_eq (z : ℂ) (u : ℝ) : (gnkC z u).im = (Cpw u (z - 1)).im * Real.exp (-u) := by
  simp [gnkC, Complex.mul_im, -Complex.ofReal_exp]

/-- ORACLE: spectral-theory/GammaNearC.v : cont_exp_neg. -/
theorem cont_exp_neg (t : ℝ) : ContinuousAt (fun u => Real.exp (-u)) t :=
  (Real.continuous_exp.comp continuous_neg).continuousAt

/-- ORACLE: spectral-theory/GammaNearC.v : cont_Re_gnkC. -/
theorem cont_Re_gnkC (z : ℂ) (t : ℝ) (ht : 0 < t) : ContinuousAt (fun u => (gnkC z u).re) t := by
  simp_rw [Re_gnkC_eq]
  exact (CPowBase.Re_Cpw_deriv t (z - 1) ht).continuousAt.mul (cont_exp_neg t)

/-- ORACLE: spectral-theory/GammaNearC.v : cont_Im_gnkC. -/
theorem cont_Im_gnkC (z : ℂ) (t : ℝ) (ht : 0 < t) : ContinuousAt (fun u => (gnkC z u).im) t := by
  simp_rw [Im_gnkC_eq]
  exact (CPowBase.Im_Cpw_deriv t (z - 1) ht).continuousAt.mul (cont_exp_neg t)

/-- ORACLE: spectral-theory/GammaNearC.v : Hre_gnkC. Gated integrability of `Re ∘ gnkC z`. -/
theorem Hre_gnkC (z : ℂ) :
    ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (gnkC z u).re) volume x y :=
  cont_pos_RI _ (cont_Re_gnkC z)

/-- ORACLE: spectral-theory/GammaNearC.v : Him_gnkC. Gated integrability of `Im ∘ gnkC z`. -/
theorem Him_gnkC (z : ℂ) :
    ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (gnkC z u).im) volume x y :=
  cont_pos_RI _ (cont_Im_gnkC z)

/-- ORACLE: spectral-theory/GammaNearC.v : Cmod_gnkC. `‖gnkC z u‖ = gnk (Re z) 1 u` (every
`u`, Rocq's `Rpower`-based `gnk`, i.e. `gnk_coq`). -/
theorem Cmod_gnkC (z : ℂ) (u : ℝ) : ‖gnkC z u‖ = gnk_coq z.re 1 u := by
  rw [gnkC, norm_mul, Cpw_mod, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    gnk_coq, one_mul, Complex.sub_re, Complex.one_re]

/-- `Cmod_gnkC` with mathlib's `rpow` (`u > 0`). -/
theorem Cmod_gnkC' (z : ℂ) {u : ℝ} (hu : 0 < u) : ‖gnkC z u‖ = gnk z.re 1 u := by
  rw [Cmod_gnkC, gnk_coq_eq _ _ hu]

/-- ORACLE: spectral-theory/GammaNearC.v : gnkC_real. `gnkC s u = gnk s 1 u` (every `u`,
Rocq's `gnk`, i.e. `gnk_coq`). -/
theorem gnkC_real (s u : ℝ) : gnkC (s : ℂ) u = (gnk_coq s 1 u : ℂ) := by
  rw [gnkC, show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Cpw_RtoC, gnk_coq,
    one_mul, Complex.ofReal_mul]

theorem continuousOn_gnkC (z : ℂ) : ContinuousOn (gnkC z) (Ioi 0) := by
  intro t ht
  have h : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (z - 1) * (Real.exp (-u) : ℂ)) t :=
    ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 ht)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt
  refine (h.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < t from ht)] with u hu
  exact gnkC_eq_cpow z hu

theorem integrableOn_gnkC (z : ℂ) (hz : 0 < z.re) : IntegrableOn (gnkC z) (Ioc 0 1) :=
  (integrableOn_gnk_Ioc z.re 1 hz zero_le_one).mono'
    (((continuousOn_gnkC z).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => (Cmod_gnkC' z hu.1).le)

/-- ORACLE: spectral-theory/GammaNearC.v : gnearC. `∫_{(0,1]} gnkC z` (Lebesgue; the Rocq
witness `0 < Re z` is moved to `gnearC_spec`). -/
noncomputable def gnearC (z : ℂ) : ℂ := ∫ u in Ioc (0 : ℝ) 1, gnkC z u

/-- ORACLE: spectral-theory/GammaNearC.v : gnearC_spec. -/
theorem gnearC_spec (z : ℂ) (Hz : 0 < z.re) : CImp0 (gnkC z) (gnearC z) :=
  (CImp0_iff _ (Hre_gnkC z) (Him_gnkC z) _).2
    (CImpZero.CImp0_of_integrableOn (integrableOn_gnkC z Hz))

/-- ORACLE: spectral-theory/GammaNearC.v : gnearC_sig. The improper integral exists. -/
theorem gnearC_sig (z : ℂ) (Hz : 0 < z.re) : ∃ I, CImp0 (gnkC z) I := ⟨_, gnearC_spec z Hz⟩

/-- ORACLE: spectral-theory/GammaNearC.v : gnearC_agree. `gnearC s = gnear s 1` at real `s`
(the Rocq hypotheses are not needed). -/
theorem gnearC_agree (s : ℝ) (_Hs : 0 < s) (_Hz : 0 < (s : ℂ).re) :
    gnearC (s : ℂ) = (gnear s 1 : ℂ) := by
  rw [gnearC, gnear]
  rw [setIntegral_congr_fun measurableSet_Ioc fun u (hu : u ∈ Ioc (0 : ℝ) 1) => by
    rw [gnkC_real, gnk_coq_eq _ _ hu.1]]
  exact integral_ofReal

/-! ## Beyond Rocq: `gnearC` in mathlib's language -/

/-- `gnearC z = ∫_{(0,1]} e^{−t} t^{z−1} dt` (the integrand of `Complex.GammaIntegral`). -/
theorem gnearC_eq_integral (z : ℂ) :
    gnearC z = ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1) := by
  rw [gnearC]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [gnkC_eq_cpow z hu.1, mul_comm]

/-- **`gnearC z + gtailC z = Γ(z)`** for `Re z > 0` (mathlib's `Complex.Gamma`). -/
theorem gnearC_add_gtailC (z : ℂ) (hz : 0 < z.re) :
    gnearC z + GammaTailC.gtailC z = Complex.Gamma z := by
  rw [gnearC_eq_integral]; exact GammaTailC.gnearC_add_gtailC z hz

/-- `gnearC z = Γ(z) − gtailC z` (lower incomplete `γ(z, 1)`), `Re z > 0`. -/
theorem gnearC_eq_Gamma_sub (z : ℂ) (hz : 0 < z.re) :
    gnearC z = Complex.Gamma z - GammaTailC.gtailC z := by
  rw [← gnearC_add_gtailC z hz]; ring

end TDLean.Spectral.GammaNearC
