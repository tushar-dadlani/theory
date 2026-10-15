/-
  TDLean.Spectral.GammaNearCHolo

  ORACLE: spectral-theory/GammaNearCHolo.v

  WHAT IS PROVED. All 33 Rocq lemmas/theorems and the 9 definitions (`dgnkC`, `Hre_dgnkC`,
  `Him_dgnkC`, `dgnearC_sig`, `dgnearC`, `gnshift`, `remGnC`, `gnearCt`, `Ccont0`). The
  near-0 Γ piece `gnearC z = ∫_{(0,1]} u^{z−1} e^{−u} du` (`GammaNearC`) is holomorphic on
  `Re z > 0` with derivative `dgnearC z = ∫_{(0,1]} log u · u^{z−1} e^{−u} du`
  (`gnearC_entire`, stated for the total wrapper `gnearCt`, `0` off the half-plane). Steps:
  * `(log u)² ≤ (4/d²) u^{−d}` on `(0,1]` (`ln2_Rpower_bound`), hence
    `(log u)² gnk s 1 u ≤ (16/s²) gnk (s/2) 1 u` (`ln2_gnk_le`), so `∫_{(0,1]} (log u)² gnk` and
    `∫_{(0,1]} |log u| gnk` converge (`ln2_gnk_conv`, `abs_ln_gnk_conv`);
  * the shift `gnkC (z+h) u = gnkC z u · e^{h log u}` (`gnkC_shift`) and the remainder bound
    `‖remGnC z h u‖ ≤ 3‖h‖² (log u)² gnk (Re z/2) 1 u` for `0 < u ≤ 1`, `‖h‖ ≤ Re z/2`
    (`Cmod_remGnC_le`, from `CexpRemainder.Cexpf_remainder` and `u^{−‖h‖} ≤ u^{−Re z/2}`);
  * integrated: `‖gnearC(z+h) − gnearC z − dgnearC z · h‖ ≤ 3‖h‖² L` (`gnearC_deriv_bound`).

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` is `‖·‖`, `Cexpf` is `Complex.exp`,
  `continuity_pt` is `ContinuousAt`, `is_Cderiv` is `Holomorphic.is_Cderiv` (`↔ HasDerivAt`).
  In the kernels `dgnkC`, `gnshift` Rocq's `ln` is kept (`CoqReals.ln`, `0` on `(−∞, 0]`), so
  `gnkC_shift`, `remGnC_eq` hold for every real `u` as in Rocq; the real integrands on
  `(0,1]` use `Real.log` and mathlib's `gnk` (equal to Rocq's there). `CImp0`, `ImproperCv0`
  are `CImpZero`/`ImproperCv0`'s; Riemann witnesses become gated interval integrability.
  Rocq's `dgnearC z Hz` (`proj1_sig` of `CImp0_abs`) is the Lebesgue integral over `(0,1]`
  without the witness (`dgnearC_spec` is the Rocq property); `proj1_sig (ln2_gnk_conv s Hs)`
  is `lnI s`; `{I | …}` becomes `∃ I, …`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Ccont0_iff`: `Ccont0 k ↔ ∀ t > 0, ContinuousAt k t`.
  * `hasDerivAt_gnearC`, `differentiableOn_gnearC` (on `{Re z > 0}`), `deriv_gnearC`.
  * **`hasDerivAt_Gamma`**: `Γ'(z) = dgnearC z + GammaTailC.dgtailC z` for `Re z > 0`
    (mathlib's `Complex.Gamma`), i.e. `Γ'(z) = ∫₀^∞ log u · u^{z−1} e^{−u} du` split at `1`.

  FINDINGS. All true as stated, none vacuous. `gnearC_pirr` is proof irrelevance of the Rocq
  witness; the Lean `gnearC` carries none, so it is `rfl` (its content, uniqueness of the
  improper value, is `CImp0_gnkC_unique`). `gnearCt` is `gnearC` on the open half-plane, so
  `gnearC_entire` is holomorphy on `Re z > 0` (not entire: the name is inherited). The gate
  `‖h‖ ≤ Re z/2` is only used for the pointwise remainder bound; `Cmod_remGnC_conv` needs only
  `Re(z+h) > 0`. `ln2_Rpower_bound` uses only `0 < u ≤ 1` and `d > 0`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaNearC
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.Holomorphic

namespace TDLean.Spectral.GammaNearCHolo

open Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff ImproperCv0_of_integrableOn)
open TDLean.Spectral.CImpZero (CImp0 CImp0_iff cont_pos_RI improper_unique0)
open TDLean.Spectral.GammaReal (gnk gnk_coq gnk_coq_eq gnk_nonneg' integrableOn_gnk_Ioc
  continuousOn_gnk cont_gnk)
open TDLean.Spectral.GammaNearC (gnkC gnearC gnearC_spec Cmod_gnkC Cmod_gnkC' cont_Re_gnkC
  cont_Im_gnkC Hre_gnkC Him_gnkC continuousOn_gnkC integrableOn_gnkC)

/-! ## The crux calculus -/

/-- ORACLE: spectral-theory/GammaNearCHolo.v : ln2_Rpower_bound.
`(log u)² ≤ (4/d²) u^{−d}` for `d > 0`, `0 < u ≤ 1`. -/
theorem ln2_Rpower_bound (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.log u ^ 2 ≤ 4 / d ^ 2 * u ^ (-d) := by
  have hln : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  set x := d * -Real.log u with hx_def
  have hx : 0 ≤ x := mul_nonneg hd.le (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hexp : u ^ (-d) = Real.exp x := by rw [Real.rpow_def_of_pos hu, hx_def]; ring_nf
  have hx2 : x ^ 2 = d ^ 2 * Real.log u ^ 2 := by rw [hx_def]; ring
  rw [hexp, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.exp_pos x]

/-- ORACLE: spectral-theory/GammaNearCHolo.v : ln2_gnk_le.
`(log u)² gnk s 1 u ≤ (16/s²) gnk (s/2) 1 u` on `(0,1]`. -/
theorem ln2_gnk_le (s u : ℝ) (hs : 0 < s) (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.log u ^ 2 * gnk s 1 u ≤ 16 / s ^ 2 * gnk (s / 2) 1 u := by
  have hb := ln2_Rpower_bound (s / 2) u (by linarith) hu hu1
  have hg := gnk_nonneg' s 1 hu.le
  calc Real.log u ^ 2 * gnk s 1 u ≤ 4 / (s / 2) ^ 2 * u ^ (-(s / 2)) * gnk s 1 u :=
        mul_le_mul_of_nonneg_right hb hg
    _ = 16 / s ^ 2 * gnk (s / 2) 1 u := by
        have hpow : u ^ (-(s / 2)) * u ^ (s - 1) = u ^ (s / 2 - 1) := by
          rw [← Real.rpow_add hu]; ring_nf
        rw [gnk, gnk, ← hpow]
        field_simp
        ring

/-- ORACLE: spectral-theory/GammaNearCHolo.v : ln2_nonneg. -/
theorem ln2_nonneg (u : ℝ) : 0 ≤ Real.log u ^ 2 := sq_nonneg _

/-- ORACLE: spectral-theory/GammaNearCHolo.v : abs_le_sq1. `|y| ≤ y² + 1`. -/
theorem abs_le_sq1 (y : ℝ) : |y| ≤ y ^ 2 + 1 := by
  nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]

/-! ## Continuity on `(0, ∞)` -/

/-- ORACLE: spectral-theory/GammaNearCHolo.v : cont_ln. (Rocq's `ln`.) -/
theorem cont_ln (t : ℝ) (ht : 0 < t) : ContinuousAt CoqReals.ln t :=
  (Real.continuousAt_log ht.ne').congr (by
    filter_upwards [lt_mem_nhds ht] with u hu using (CoqReals.ln_of_pos hu).symm)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : continuity_pt_ext. -/
theorem continuity_pt_ext (f g : ℝ → ℝ) (t : ℝ) (H : ∀ x, f x = g x) (hf : ContinuousAt f t) :
    ContinuousAt g t := by
  rwa [show g = f from funext fun x => (H x).symm]

/-- ORACLE: spectral-theory/GammaNearCHolo.v : cont_ln2_gnk. -/
theorem cont_ln2_gnk (s t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => Real.log u ^ 2 * gnk s 1 u) t :=
  ((Real.continuousAt_log ht.ne').pow 2).mul (cont_gnk s 1 t ht)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : cont_absln_gnk. -/
theorem cont_absln_gnk (s t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => |Real.log u| * gnk s 1 u) t :=
  (Real.continuousAt_log ht.ne').abs.mul (cont_gnk s 1 t ht)

/-! ## The two near-0 dominators -/

theorem aesm_of_contAt {f : ℝ → ℝ} (hf : ∀ t, 0 < t → ContinuousAt f t) :
    AEStronglyMeasurable f (volume.restrict (Ioc 0 1)) :=
  (ContinuousOn.mono (fun t (ht : t ∈ Ioi (0 : ℝ)) => (hf t ht).continuousWithinAt)
    Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc

theorem integrableOn_ln2_gnk (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun u => Real.log u ^ 2 * gnk s 1 u) (Ioc 0 1) := by
  refine ((integrableOn_gnk_Ioc (s / 2) 1 (by linarith) zero_le_one).const_mul (16 / s ^ 2)).mono'
    (aesm_of_contAt (cont_ln2_gnk s)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (ln2_nonneg u) (gnk_nonneg' s 1 hu.1.le))]
  exact ln2_gnk_le s u hs hu.1 hu.2

theorem integrableOn_absln_gnk (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun u => |Real.log u| * gnk s 1 u) (Ioc 0 1) := by
  refine ((integrableOn_ln2_gnk s hs).add (integrableOn_gnk_Ioc s 1 hs zero_le_one)).mono'
    (aesm_of_contAt (cont_absln_gnk s)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hg := gnk_nonneg' s 1 hu.1.le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hg), Pi.add_apply]
  nlinarith [abs_le_sq1 (Real.log u)]

/-- The value `∫_{(0,1]} (log u)² gnk s 1 u` (Rocq: `proj1_sig (ln2_gnk_conv s Hs)`). -/
noncomputable def lnI (s : ℝ) : ℝ := ∫ u in Ioc (0 : ℝ) 1, Real.log u ^ 2 * gnk s 1 u

theorem lnI_nonneg (s : ℝ) : 0 ≤ lnI s :=
  setIntegral_nonneg measurableSet_Ioc fun u hu =>
    mul_nonneg (ln2_nonneg u) (gnk_nonneg' s 1 hu.1.le)

theorem ln2_gnk_spec (s : ℝ) (hs : 0 < s) :
    ImproperCv0 (fun u => Real.log u ^ 2 * gnk s 1 u) (lnI s) :=
  (ImproperCv0_iff _ _).2 (ImproperCv0_of_integrableOn (integrableOn_ln2_gnk s hs))

/-- ORACLE: spectral-theory/GammaNearCHolo.v : ln2_gnk_conv.
`∫_{(0,1]} (log u)² u^{s−1} e^{−u} du` converges for `s > 0`. -/
theorem ln2_gnk_conv (s : ℝ) (hs : 0 < s) :
    ∃ I, ImproperCv0 (fun u => Real.log u ^ 2 * gnk s 1 u) I := ⟨_, ln2_gnk_spec s hs⟩

/-- ORACLE: spectral-theory/GammaNearCHolo.v : abs_ln_gnk_conv.
`∫_{(0,1]} |log u| u^{s−1} e^{−u} du` converges for `s > 0`. -/
theorem abs_ln_gnk_conv (s : ℝ) (hs : 0 < s) :
    ∃ I, ImproperCv0 (fun u => |Real.log u| * gnk s 1 u) I :=
  ⟨_, (ImproperCv0_iff _ _).2 (ImproperCv0_of_integrableOn (integrableOn_absln_gnk s hs))⟩

/-! ## The derivative kernel `dgnkC = ln u · gnkC` -/

/-- ORACLE: spectral-theory/GammaNearCHolo.v : dgnkC. `ln u · gnkC z u` (Rocq's `ln`). -/
noncomputable def dgnkC (z : ℂ) (u : ℝ) : ℂ := (CoqReals.ln u : ℂ) * gnkC z u

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Cmod_dgnkC. (Every `u`, Rocq's `ln`, `gnk`.) -/
theorem Cmod_dgnkC (z : ℂ) (u : ℝ) : ‖dgnkC z u‖ = |CoqReals.ln u| * gnk_coq z.re 1 u := by
  rw [dgnkC, norm_mul, Complex.norm_real, Real.norm_eq_abs, Cmod_gnkC]

theorem Cmod_dgnkC' (z : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖dgnkC z u‖ = |Real.log u| * gnk z.re 1 u := by
  rw [Cmod_dgnkC, CoqReals.ln_of_pos hu, gnk_coq_eq _ _ hu]

theorem continuousAt_gnkC (z : ℂ) (t : ℝ) (ht : 0 < t) : ContinuousAt (gnkC z) t :=
  (continuousOn_gnkC z).continuousAt (Ioi_mem_nhds ht)

theorem continuousAt_dgnkC (z : ℂ) (t : ℝ) (ht : 0 < t) : ContinuousAt (dgnkC z) t :=
  (Complex.continuous_ofReal.continuousAt.comp (cont_ln t ht)).mul (continuousAt_gnkC z t ht)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : cont_Re_dgnkC. -/
theorem cont_Re_dgnkC (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => (dgnkC z u).re) t :=
  Complex.continuous_re.continuousAt.comp (continuousAt_dgnkC z t ht)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : cont_Im_dgnkC. -/
theorem cont_Im_dgnkC (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => (dgnkC z u).im) t :=
  Complex.continuous_im.continuousAt.comp (continuousAt_dgnkC z t ht)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Hre_dgnkC. Gated integrability of `Re ∘ dgnkC`. -/
theorem Hre_dgnkC (z : ℂ) :
    ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (dgnkC z u).re) volume x y :=
  cont_pos_RI _ (cont_Re_dgnkC z)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Him_dgnkC. Gated integrability of `Im ∘ dgnkC`. -/
theorem Him_dgnkC (z : ℂ) :
    ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (dgnkC z u).im) volume x y :=
  cont_pos_RI _ (cont_Im_dgnkC z)

theorem integrableOn_dgnkC (z : ℂ) (hz : 0 < z.re) : IntegrableOn (dgnkC z) (Ioc 0 1) :=
  (integrableOn_absln_gnk z.re hz).mono'
    ((ContinuousOn.mono (fun t (ht : t ∈ Ioi (0 : ℝ)) =>
      (continuousAt_dgnkC z t ht).continuousWithinAt) Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => (Cmod_dgnkC' z hu.1).le)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : dgnearC. `∫_{(0,1]} dgnkC z` (Lebesgue). -/
noncomputable def dgnearC (z : ℂ) : ℂ := ∫ u in Ioc (0 : ℝ) 1, dgnkC z u

/-- ORACLE: spectral-theory/GammaNearCHolo.v : dgnearC_spec. -/
theorem dgnearC_spec (z : ℂ) (Hz : 0 < z.re) : CImp0 (dgnkC z) (dgnearC z) :=
  (CImp0_iff _ (Hre_dgnkC z) (Him_dgnkC z) _).2
    (CImpZero.CImp0_of_integrableOn (integrableOn_dgnkC z Hz))

/-- ORACLE: spectral-theory/GammaNearCHolo.v : dgnearC_sig. The improper integral exists. -/
theorem dgnearC_sig (z : ℂ) (Hz : 0 < z.re) : ∃ I, CImp0 (dgnkC z) I := ⟨_, dgnearC_spec z Hz⟩

/-! ## Shift, remainder and the crux modulus bound -/

/-- ORACLE: spectral-theory/GammaNearCHolo.v : exp_le'. -/
theorem exp_le' (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Rpower_antitone.
`a ↦ u^a` is antitone for `0 < u ≤ 1`. -/
theorem Rpower_antitone (u a b : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (hab : a ≤ b) :
    u ^ b ≤ u ^ a :=
  Real.rpow_le_rpow_of_exponent_ge hu hu1 hab

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnshift. `h · ln u` (Rocq's `ln`). -/
noncomputable def gnshift (h : ℂ) (u : ℝ) : ℂ := h * (CoqReals.ln u : ℂ)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Cmod_gnshift. -/
theorem Cmod_gnshift (h : ℂ) (u : ℝ) : ‖gnshift h u‖ = ‖h‖ * |CoqReals.ln u| := by
  rw [gnshift, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnkC_shift. (Every real `u`.) -/
theorem gnkC_shift (z h : ℂ) (u : ℝ) :
    gnkC (z + h) u = gnkC z u * Complex.exp (gnshift h u) := by
  rw [gnkC, gnkC, show z + h - 1 = (z - 1) + h by ring, CexpFull.Cpw_split,
    show CexpFull.Cpw u h = Complex.exp (gnshift h u) by
      rw [CexpFull.Cpw, CexpFull.Cexpf_eq, gnshift]]
  ring

/-- ORACLE: spectral-theory/GammaNearCHolo.v : remGnC. The first-order remainder integrand. -/
noncomputable def remGnC (z h : ℂ) (u : ℝ) : ℂ := gnkC (z + h) u - gnkC z u - h * dgnkC z u

/-- ORACLE: spectral-theory/GammaNearCHolo.v : remGnC_eq. -/
theorem remGnC_eq (z h : ℂ) (u : ℝ) :
    remGnC z h u = gnkC z u * (Complex.exp (gnshift h u) - 1 - gnshift h u) := by
  rw [remGnC, gnkC_shift, dgnkC, gnshift]; ring

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Cmod_remGnC_le.
`‖remGnC z h u‖ ≤ 3‖h‖² (log u)² gnk (Re z/2) 1 u` for `0 < u ≤ 1`, `‖h‖ ≤ Re z/2`. -/
theorem Cmod_remGnC_le (z h : ℂ) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (hh : ‖h‖ ≤ z.re / 2) :
    ‖remGnC z h u‖ ≤ ‖h‖ ^ 2 * 3 * (Real.log u ^ 2 * gnk (z.re / 2) 1 u) := by
  set L := Real.log u with hL
  have hln : L ≤ 0 := Real.log_nonpos hu.le hu1
  have hG := gnk_nonneg' z.re 1 hu.le
  have habs : |L| = -L := abs_of_nonpos hln
  have hexp : Real.exp (‖h‖ * |L|) ≤ u ^ (-(z.re / 2)) := by
    rw [Real.rpow_def_of_pos hu, habs]
    exact Real.exp_le_exp.2 (by rw [← hL]; nlinarith [norm_nonneg h])
  have hfold : gnk z.re 1 u * u ^ (-(z.re / 2)) = gnk (z.re / 2) 1 u := by
    rw [gnk, gnk, mul_right_comm, ← Real.rpow_add hu]; congr 2; ring
  rw [remGnC_eq, norm_mul, Cmod_gnkC' z hu]
  have hrem := CexpRemainder.Cexpf_remainder (gnshift h u)
  rw [Cmod_gnshift, CoqReals.ln_of_pos hu, ← hL] at hrem
  have hsq : 0 ≤ 3 * (‖h‖ * |L|) ^ 2 := by positivity
  calc gnk z.re 1 u * ‖Complex.exp (gnshift h u) - 1 - gnshift h u‖
      ≤ gnk z.re 1 u * (3 * (‖h‖ * |L|) ^ 2 * Real.exp (‖h‖ * |L|)) :=
        mul_le_mul_of_nonneg_left hrem hG
    _ ≤ gnk z.re 1 u * (3 * (‖h‖ * |L|) ^ 2 * u ^ (-(z.re / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hsq) hG
    _ = ‖h‖ ^ 2 * 3 * (|L| ^ 2 * (gnk z.re 1 u * u ^ (-(z.re / 2)))) := by ring
    _ = ‖h‖ ^ 2 * 3 * (L ^ 2 * gnk (z.re / 2) 1 u) := by rw [hfold, sq_abs]

/-! ## The total wrapper, `Ccont0`, `CImp0` assembly -/

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnearC_pirr.
Proof irrelevance of the Rocq witness; the Lean `gnearC` takes none, so this is `rfl`. The
content is `CImp0_gnkC_unique`. -/
theorem gnearC_pirr (z : ℂ) (_H1 _H2 : 0 < z.re) : gnearC z = gnearC z := rfl

/-- The honest content of `gnearC_pirr`: the improper value of `gnkC z` on `(0,1]` is unique,
and it is `gnearC z`. -/
theorem CImp0_gnkC_unique (z : ℂ) (Hz : 0 < z.re) (I : ℂ) (hI : CImp0 (gnkC z) I) :
    I = gnearC z := by
  rw [CImp0_iff _ (Hre_gnkC z) (Him_gnkC z)] at hI
  exact tendsto_nhds_unique hI ((CImp0_iff _ (Hre_gnkC z) (Him_gnkC z) _).1 (gnearC_spec z Hz))

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnearCt. `gnearC` on `Re z > 0`, else `0`. -/
noncomputable def gnearCt (z : ℂ) : ℂ := if 0 < z.re then gnearC z else 0

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnearCt_val. -/
theorem gnearCt_val (z : ℂ) (Hz : 0 < z.re) : gnearCt z = gnearC z := if_pos Hz

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0. Both components continuous on `(0,∞)`. -/
def Ccont0 (k : ℝ → ℂ) : Prop :=
  (∀ t, 0 < t → ContinuousAt (fun u => (k u).re) t) ∧
    (∀ t, 0 < t → ContinuousAt (fun u => (k u).im) t)

/-- Bridge: `Ccont0 k ↔ k` continuous at every `t > 0`. Exact. -/
theorem Ccont0_iff (k : ℝ → ℂ) : Ccont0 k ↔ ∀ t, 0 < t → ContinuousAt k t := by
  refine ⟨fun ⟨hr, hi⟩ t ht => ?_, fun h => ⟨fun t ht =>
    Complex.continuous_re.continuousAt.comp (h t ht), fun t ht =>
    Complex.continuous_im.continuousAt.comp (h t ht)⟩⟩
  have := Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    ((hr t ht).prodMk (hi t ht))
  convert this using 1

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0_const. -/
theorem Ccont0_const (c : ℂ) : Ccont0 fun _ => c :=
  (Ccont0_iff _).2 fun _ _ => continuousAt_const

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0_minus. -/
theorem Ccont0_minus (a b : ℝ → ℂ) (ha : Ccont0 a) (hb : Ccont0 b) :
    Ccont0 fun u => a u - b u :=
  (Ccont0_iff _).2 fun t ht => ((Ccont0_iff _).1 ha t ht).sub ((Ccont0_iff _).1 hb t ht)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0_mul. -/
theorem Ccont0_mul (a b : ℝ → ℂ) (ha : Ccont0 a) (hb : Ccont0 b) :
    Ccont0 fun u => a u * b u :=
  (Ccont0_iff _).2 fun t ht => ((Ccont0_iff _).1 ha t ht).mul ((Ccont0_iff _).1 hb t ht)

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0_gnkC. -/
theorem Ccont0_gnkC (z : ℂ) : Ccont0 (gnkC z) := ⟨cont_Re_gnkC z, cont_Im_gnkC z⟩

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0_dgnkC. -/
theorem Ccont0_dgnkC (z : ℂ) : Ccont0 (dgnkC z) := ⟨cont_Re_dgnkC z, cont_Im_dgnkC z⟩

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Ccont0_remGnC. -/
theorem Ccont0_remGnC (z h : ℂ) : Ccont0 (remGnC z h) :=
  Ccont0_minus _ _ (Ccont0_minus _ _ (Ccont0_gnkC _) (Ccont0_gnkC z))
    (Ccont0_mul _ _ (Ccont0_const h) (Ccont0_dgnkC z))

/-- ORACLE: spectral-theory/GammaNearCHolo.v : cont_Cmod_remGnC. -/
theorem cont_Cmod_remGnC (z h : ℂ) (t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => ‖remGnC z h u‖) t :=
  ((Ccont0_iff _).1 (Ccont0_remGnC z h) t ht).norm

theorem integrableOn_remGnC (z h : ℂ) (Hz : 0 < z.re) (Hzh : 0 < (z + h).re) :
    IntegrableOn (remGnC z h) (Ioc 0 1) :=
  ((integrableOn_gnkC (z + h) Hzh).sub (integrableOn_gnkC z Hz)).sub
    ((integrableOn_dgnkC z Hz).const_mul h)

theorem integral_remGnC (z h : ℂ) (Hz : 0 < z.re) (Hzh : 0 < (z + h).re) :
    ∫ u in Ioc (0 : ℝ) 1, remGnC z h u = gnearC (z + h) - gnearC z - h * dgnearC z := by
  have h1 := integral_sub ((integrableOn_gnkC (z + h) Hzh).sub (integrableOn_gnkC z Hz))
    ((integrableOn_dgnkC z Hz).const_mul h)
  have h2 := integral_sub (integrableOn_gnkC (z + h) Hzh) (integrableOn_gnkC z Hz)
  simp only [Pi.sub_apply] at h1 h2
  have h3 : ∫ u in Ioc (0 : ℝ) 1, h * dgnkC z u = h * ∫ u in Ioc (0 : ℝ) 1, dgnkC z u :=
    integral_const_mul h _
  rw [h3] at h1
  rw [gnearC, gnearC, dgnearC, ← h2, ← h1]
  rfl

/-- ORACLE: spectral-theory/GammaNearCHolo.v : remGnC_CImp0.
The improper integral of `remGnC z h` is the increment `gnearC(z+h) − gnearC z − h dgnearC z`. -/
theorem remGnC_CImp0 (z h : ℂ) (Hz : 0 < z.re) (Hzh : 0 < (z + h).re) :
    CImp0 (remGnC z h) (gnearC (z + h) - gnearC z - h * dgnearC z) := by
  rw [← integral_remGnC z h Hz Hzh]
  exact (CImp0_iff _ (cont_pos_RI _ (Ccont0_remGnC z h).1)
    (cont_pos_RI _ (Ccont0_remGnC z h).2) _).2
    (CImpZero.CImp0_of_integrableOn (integrableOn_remGnC z h Hz Hzh))

theorem re_add_pos (z h : ℂ) (Hz : 0 < z.re) (Hh : ‖h‖ ≤ z.re / 2) : 0 < (z + h).re := by
  have := neg_abs_le h.re
  have := Complex.abs_re_le_norm h
  rw [Complex.add_re]; linarith

/-- ORACLE: spectral-theory/GammaNearCHolo.v : Cmod_remGnC_conv.
`∫_{(0,1]} ‖remGnC z h‖` converges (`Re z > 0`, `‖h‖ ≤ Re z/2`). -/
theorem Cmod_remGnC_conv (z h : ℂ) (Hz : 0 < z.re) (Hh : ‖h‖ ≤ z.re / 2) :
    ∃ J, ImproperCv0 (fun u => ‖remGnC z h u‖) J :=
  ⟨_, (ImproperCv0_iff _ _).2 (ImproperCv0_of_integrableOn
    (integrableOn_remGnC z h Hz (re_add_pos z h Hz Hh)).norm)⟩

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnearC_deriv_bound.
`‖gnearC(z+h) − gnearC z − dgnearC z · h‖ ≤ 3‖h‖² ∫_{(0,1]} (log u)² gnk (Re z/2) 1 u`. -/
theorem gnearC_deriv_bound (z h : ℂ) (Hz : 0 < z.re) (Hzh : 0 < (z + h).re)
    (Hh : ‖h‖ ≤ z.re / 2) :
    ‖gnearC (z + h) - gnearC z - dgnearC z * h‖ ≤ ‖h‖ ^ 2 * 3 * lnI (z.re / 2) := by
  rw [mul_comm (dgnearC z) h, ← integral_remGnC z h Hz Hzh, lnI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_ln2_gnk _ (by linarith)).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact Cmod_remGnC_le z h u hu.1 hu.2 Hh

/-- ORACLE: spectral-theory/GammaNearCHolo.v : gnearC_entire.
**`gnearCt` is complex-differentiable at every `z` with `Re z > 0`, derivative `dgnearC z`.**
(Holomorphy on the right half-plane; the name "entire" is inherited.) -/
theorem gnearC_entire (z : ℂ) (Hz : 0 < z.re) : Holomorphic.is_Cderiv gnearCt z (dgnearC z) := by
  intro eps heps
  set K := 3 * lnI (z.re / 2) with hK_def
  have hK : 0 ≤ K := by have := lnI_nonneg (z.re / 2); positivity
  have hd : 0 < eps / (K + 1) := by positivity
  refine ⟨min (z.re / 2) (min 1 (eps / (K + 1))),
    lt_min (by linarith) (lt_min one_pos hd), fun h hlt => ?_⟩
  have hgate : ‖h‖ ≤ z.re / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hlt2 : ‖h‖ < eps / (K + 1) :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  have hcK : ‖h‖ * (K + 1) < eps := by rwa [lt_div_iff₀ (by positivity)] at hlt2
  have Hzh := re_add_pos z h Hz hgate
  rw [gnearCt_val _ Hzh, gnearCt_val _ Hz]
  refine (gnearC_deriv_bound z h Hz Hzh hgate).trans ?_
  have hn := norm_nonneg h
  calc ‖h‖ ^ 2 * 3 * lnI (z.re / 2) = ‖h‖ * (‖h‖ * K) := by rw [hK_def]; ring
    _ ≤ ‖h‖ * eps := mul_le_mul_of_nonneg_left (by nlinarith) hn
    _ = eps * ‖h‖ := mul_comm _ _

/-! ## Beyond Rocq: mathlib's language -/

theorem gnearCt_eventuallyEq (z : ℂ) (Hz : 0 < z.re) : gnearCt =ᶠ[𝓝 z] gnearC := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds Hz] with w hw
  exact gnearCt_val w hw

/-- `HasDerivAt gnearC (dgnearC z) z` for `Re z > 0`. -/
theorem hasDerivAt_gnearC (z : ℂ) (Hz : 0 < z.re) : HasDerivAt gnearC (dgnearC z) z :=
  ((Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (gnearC_entire z Hz)).congr_of_eventuallyEq
    (gnearCt_eventuallyEq z Hz).symm

/-- `gnearC` is holomorphic on the right half-plane. -/
theorem differentiableOn_gnearC : DifferentiableOn ℂ gnearC {z : ℂ | 0 < z.re} := fun z hz =>
  (hasDerivAt_gnearC z hz).differentiableAt.differentiableWithinAt

/-- `deriv gnearC z = dgnearC z` for `Re z > 0`. -/
theorem deriv_gnearC (z : ℂ) (Hz : 0 < z.re) : deriv gnearC z = dgnearC z :=
  (hasDerivAt_gnearC z Hz).deriv

/-- **`Γ'(z) = dgnearC z + dgtailC z`** for `Re z > 0` (mathlib's `Complex.Gamma`):
`Γ'(z) = ∫_{(0,1]} log u · u^{z−1} e^{−u} du + ∫_{(1,∞)} log u · u^{z−1} e^{−u} du`. -/
theorem hasDerivAt_Gamma (z : ℂ) (Hz : 0 < z.re) :
    HasDerivAt Complex.Gamma (dgnearC z + GammaTailC.dgtailC z) z := by
  refine ((hasDerivAt_gnearC z Hz).add (GammaTailC.hasDerivAt_gtailC z)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds Hz] with w hw
  exact (GammaNearC.gnearC_add_gtailC w hw).symm

/-- `deriv Γ z = dgnearC z + dgtailC z` for `Re z > 0`. -/
theorem deriv_Gamma_eq (z : ℂ) (Hz : 0 < z.re) :
    deriv Complex.Gamma z = dgnearC z + GammaTailC.dgtailC z :=
  (hasDerivAt_Gamma z Hz).deriv

end TDLean.Spectral.GammaNearCHolo
