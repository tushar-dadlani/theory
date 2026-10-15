/-
  TDLean.Spectral.GammaCLogSum

  ORACLE: spectral-theory/GammaCLogSum.v

  WHAT THE ROCQ FILE PROVES. With `k = n + 1`, `gterm n z = 1/(k+z) − 1/k` and its primitive
  `tterm n` (`GammaCLogTerm`):
  * `|gterm n z| ≤ |z|/k²`, `|tterm n z| ≤ 2|z|²/k²` for `Re z ≥ 0` (`Cmod_gterm_le`,
    `Cmod_tterm_le`, with `gterm_closed`, `kk_le_Cmod`, `prod_ne0`, `kk_ne0`, `kk_pos`);
  * `Σ 1/k²` converges (`invsq_cv`, `invsq_zero0`, `sum_invsq_shift`), so on `Re z > 0` the
    series `Σ gterm k z`, `Σ tterm k z` converge (`gterm_cv`, `tterm_cv`); `Lf z`, `Sderiv z`
    are their sums (`0` off the half-plane; `Lf_series`, `Sderiv_series`);
  * a second-order remainder along segments (`line_t'_Re` … `rem_Im`, `Rn_bound`:
    `|tterm n (z+h) − tterm n z − gterm n z · h| ≤ 2|h|²/k²` for `|h| < Re z/2`), giving the
    termwise-differentiated series (`sum_deriv`) and `Lf' = Sderiv` on `Re z > 0` (`L_holo`,
    `Lf_holo`);
  * real-axis agreement `Lf s = Winf s` (`GammaWeierstrass`' `lim Σ_{k ≤ N} (log(1+s/k) −
    s/k)`) for `s > 0` (`Lf_agree`), via ODE uniqueness (`linmul_deriv`, `xK_deriv`,
    `f1_deriv`, `A_deriv`, `zero_deriv_eq`, `seg_RtoC`, `gterm_RtoC`, `tterm_line_Re/Im`,
    `tterm_RtoC_val`) and telescoping (`RtoC_Cpsum_loc`, `LW_sum`).

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` is `‖·‖`, `RtoC (INR (S n))` is
  `(n : ℂ) + 1` and `INR (S n)` is `(n : ℝ) + 1` (as in `GammaCLogTerm`), `sum_f_R0 f N` is
  `∑ k ∈ range (N+1), f k`, `Un_cv` is `Tendsto … atTop`, `Cseries_cv` is `CSeries.Cseries_cv`,
  `is_Cderiv F z d` and `derivable_pt_lim f t l` are `HasDerivAt`, `ln` is `Real.log` (only
  used at arguments `≥ 1`). Rocq's `{T | …}`-valued lemmas are subtypes `{T // …}` whose
  value is the mathlib `tsum`. The Section `Rem` variables `z h n` and hypothesis `Hseg` are
  explicit arguments. The remainder is proved once in norm (`rem_core`, two real mean value
  inequalities) and `rem_Re`/`rem_Im` follow; `Cmod_tterm_le` is `rem_core` at base point `0`.

  BEYOND ROCQ (mathlib identifications).
  * `hasSum_Lf`: `HasSum (tterm · z) (Lf z)` (unconditional) and `Lf_eq_tsum_log`:
    `Lf z = Σ' (log(1 + z/k) − z/k)` (principal `Complex.log`) on `Re z > 0`.
  * **`Wc_eq_exp_Lf`: `Wc z = exp (Lf z)`** (the infinite Weierstrass product of
    `GammaCWeierstrass`) and **`inv_Gamma_eq_exp_Lf`: `1/Γ(z) = z e^{γz + Lf z}`** (mathlib's
    `Complex.Gamma`) on `Re z > 0` — the interface the Rocq header announces for
    `GammaCNe0.v`; in particular `Gamma_ne_zero_of_re_pos'` and `GammaC_ne_zero`.

  FINDINGS. All statements true as stated; none vacuous. Rocq's constant `2` in
  `Cmod_tterm_le` and `Rn_bound` is a Re/Im-splitting artefact: the norm bound holds with `1`
  (`rem_core`). `rem_Re`/`rem_Im` do not use `0 ≤ Bn`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CSeries
import TDLean.Spectral.CSeriesLin
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CDerivLine
import TDLean.Spectral.CGoursatML
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CZetaHolo
import TDLean.Spectral.GammaCLogTerm
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.GammaWeierstrass
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CIntegral2

namespace TDLean.Spectral.GammaCLogSum

open Complex Filter Topology Finset Set
open TDLean.Spectral.GammaCLogTerm (RG gterm dgterm tterm gterm_deriv tterm_deriv tterm_0
  Cmod_dgterm_le kz_ne0 k_ne0 Snpos gterm_eq tterm_eq_log logTerm one_add_div_mem_slitPlane)
open TDLean.Spectral.CSeries (Cseries_cv Cseries_cv_iff Cseries_cv_of_hasSum
  Cseries_cv_iff_hasSum Cpsum Cpsum_eq)
open TDLean.Spectral.CDerivLine (hasDerivAt_line is_Cderiv_line_Re is_Cderiv_line_Im)
open TDLean.Spectral.GammaWeierstrass (Lg LW Winf Winf_spec)
open TDLean.Spectral.GammaCWeierstrass (wcf Wc Pc Wc_tendsto Pc_eq_inv_Gamma)
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.EulerMascheroni (gamma)

/-- ORACLE: spectral-theory/GammaCLogSum.v : kk_ne0. -/
theorem kk_ne0 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := k_ne0 n

/-- ORACLE: spectral-theory/GammaCLogSum.v : kk_pos. -/
theorem kk_pos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity

/-! ## Group A: closed form and modulus bounds -/

/-- ORACLE: spectral-theory/GammaCLogSum.v : gterm_closed. `gterm n z = −z/(k(k+z))`. -/
theorem gterm_closed (n : ℕ) (z : ℂ) (hz : RG z) :
    gterm n z = -z * (((n : ℂ) + 1) * ((n : ℂ) + 1 + z))⁻¹ := by
  rw [gterm_eq n z hz, div_eq_mul_inv]

/-- ORACLE: spectral-theory/GammaCLogSum.v : kk_le_Cmod. -/
theorem kk_le_Cmod (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + z‖ := by
  refine le_trans ?_ (re_le_norm _)
  simp; linarith

/-- ORACLE: spectral-theory/GammaCLogSum.v : prod_ne0. -/
theorem prod_ne0 (n : ℕ) (z : ℂ) (hz : RG z) : ((n : ℂ) + 1) * ((n : ℂ) + 1 + z) ≠ 0 :=
  mul_ne_zero (k_ne0 n) (kz_ne0 n z hz)

/-- ORACLE: spectral-theory/GammaCLogSum.v : Cmod_gterm_le. `|gterm n z| ≤ |z|/k²`. -/
theorem Cmod_gterm_le (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖gterm n z‖ ≤ ‖z‖ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hRG : RG z := by unfold RG; linarith
  rw [gterm_closed n z hRG, norm_mul, norm_neg, norm_inv, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hk, pow_two]
  exact inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left (kk_le_Cmod n z hz) (kk_pos n).le)

/-! ## Group C (moved up): the segment remainder -/

section Rem

variable (z h : ℂ) (n : ℕ)

/-- ORACLE: spectral-theory/GammaCLogSum.v : line_t'_Re. -/
theorem line_t'_Re (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (t : ℝ)
    (Ht : 0 ≤ t ∧ t ≤ 1) :
    HasDerivAt (fun u : ℝ => (tterm n (z + u * h)).re) ((gterm n (z + t * h) * h).re) t :=
  is_Cderiv_line_Re (tterm_deriv n _ (Hseg t Ht))

/-- ORACLE: spectral-theory/GammaCLogSum.v : line_t''_Re. -/
theorem line_t''_Re (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (t : ℝ)
    (Ht : 0 ≤ t ∧ t ≤ 1) :
    HasDerivAt (fun u : ℝ => (gterm n (z + u * h) * h).re)
      ((dgterm n (z + t * h) * h * h).re) t :=
  is_Cderiv_line_Re (F := fun w => gterm n w * h) ((gterm_deriv n _ (Hseg t Ht)).mul_const h)

/-- ORACLE: spectral-theory/GammaCLogSum.v : line_t'_Im. -/
theorem line_t'_Im (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (t : ℝ)
    (Ht : 0 ≤ t ∧ t ≤ 1) :
    HasDerivAt (fun u : ℝ => (tterm n (z + u * h)).im) ((gterm n (z + t * h) * h).im) t :=
  is_Cderiv_line_Im (tterm_deriv n _ (Hseg t Ht))

/-- ORACLE: spectral-theory/GammaCLogSum.v : line_t''_Im. -/
theorem line_t''_Im (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (t : ℝ)
    (Ht : 0 ≤ t ∧ t ≤ 1) :
    HasDerivAt (fun u : ℝ => (gterm n (z + u * h) * h).im)
      ((dgterm n (z + t * h) * h * h).im) t :=
  is_Cderiv_line_Im (F := fun w => gterm n w * h) ((gterm_deriv n _ (Hseg t Ht)).mul_const h)

/-- The second-order remainder in norm: `|tterm(z+h) − tterm z − gterm z · h| ≤ Bn |h|²` when
`|dgterm| ≤ Bn` on the segment (sharper than Rocq's `rem_Re`/`rem_Im` pair). -/
theorem rem_core (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (Bn : ℝ)
    (Hb : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → ‖dgterm n (z + t * h)‖ ≤ Bn) :
    ‖tterm n (z + h) - tterm n z - gterm n z * h‖ ≤ Bn * (‖h‖ * ‖h‖) := by
  -- first derivative bound
  have hψ : ∀ x ∈ Icc (0 : ℝ) 1, ‖gterm n (z + x * h) - gterm n (z + (0 : ℝ) * h)‖ ≤
      Bn * ‖h‖ * (x - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u : ℝ => gterm n (z + u * h))
      (f' := fun u => dgterm n (z + u * h) * h) (fun x hx => ?_) (fun x hx => ?_)
    · exact (hasDerivAt_line (gterm_deriv n _ (Hseg x hx))).hasDerivWithinAt
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (Hb x ⟨hx.1, hx.2.le⟩) (norm_nonneg _)
  have hBn : 0 ≤ Bn := (norm_nonneg _).trans (Hb 0 ⟨le_rfl, zero_le_one⟩)
  have hφ := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => tterm n (z + u * h) - (z + u * h) * gterm n z)
    (f' := fun u => (gterm n (z + u * h) - 1 * gterm n z) * h) (C := Bn * (‖h‖ * ‖h‖))
    (a := 0) (b := 1) (fun x hx => ?_) (fun x hx => ?_) 1 ⟨zero_le_one, le_rfl⟩
  · simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
      sub_zero, mul_one] at hφ
    have e : tterm n (z + h) - (z + h) * gterm n z - (tterm n z - z * gterm n z) =
        tterm n (z + h) - tterm n z - gterm n z * h := by ring
    rwa [e] at hφ
  · exact (hasDerivAt_line (F := fun w => tterm n w - w * gterm n z)
      ((tterm_deriv n _ (Hseg x hx)).sub ((hasDerivAt_id _).mul_const _))).hasDerivWithinAt
  · have := hψ x ⟨hx.1, hx.2.le⟩
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at this
    rw [one_mul, norm_mul]
    calc ‖gterm n (z + x * h) - gterm n z‖ * ‖h‖ ≤ Bn * ‖h‖ * x * ‖h‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ Bn * ‖h‖ * 1 * ‖h‖ := by gcongr; exact hx.2.le
      _ = Bn * (‖h‖ * ‖h‖) := by ring

/-- ORACLE: spectral-theory/GammaCLogSum.v : rem_Re. -/
theorem rem_Re (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (Bn : ℝ) (_hB : 0 ≤ Bn)
    (Hb : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → ‖dgterm n (z + t * h)‖ ≤ Bn) :
    |(tterm n (z + ((1 : ℝ) : ℂ) * h)).re - (tterm n (z + ((0 : ℝ) : ℂ) * h)).re -
        (gterm n (z + ((0 : ℝ) : ℂ) * h) * h).re| ≤ Bn * (‖h‖ * ‖h‖) := by
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
  rw [← sub_re, ← sub_re]
  exact (abs_re_le_norm _).trans (rem_core z h n Hseg Bn Hb)

/-- ORACLE: spectral-theory/GammaCLogSum.v : rem_Im. -/
theorem rem_Im (Hseg : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → RG (z + t * h)) (Bn : ℝ) (_hB : 0 ≤ Bn)
    (Hb : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → ‖dgterm n (z + t * h)‖ ≤ Bn) :
    |(tterm n (z + ((1 : ℝ) : ℂ) * h)).im - (tterm n (z + ((0 : ℝ) : ℂ) * h)).im -
        (gterm n (z + ((0 : ℝ) : ℂ) * h) * h).im| ≤ Bn * (‖h‖ * ‖h‖) := by
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
  rw [← sub_im, ← sub_im]
  exact (abs_im_le_norm _).trans (rem_core z h n Hseg Bn Hb)

end Rem

/-- ORACLE: spectral-theory/GammaCLogSum.v : Cmod_tterm_le. `|tterm n z| ≤ 2|z|²/k²`
(in fact `≤ |z|²/k²`). -/
theorem Cmod_tterm_le (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖tterm n z‖ ≤ 2 * (‖z‖ * ‖z‖) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hre : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → 0 ≤ (0 + (t : ℂ) * z).re := fun t ht => by
    simp only [zero_add, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg ht.1 hz
  have h := rem_core 0 z n (fun t ht => by unfold RG; linarith [hre t ht])
    ((((n : ℝ) + 1) ^ 2)⁻¹) (fun t ht => Cmod_dgterm_le n _ (hre t ht))
  have hg0 : gterm n 0 = 0 := by simp [gterm]
  rw [zero_add, tterm_0, hg0, zero_mul, sub_zero, sub_zero] at h
  have : 0 ≤ (‖z‖ * ‖z‖) * (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
  linarith

/-! ## Majorant convergence -/

/-- ORACLE: spectral-theory/GammaCLogSum.v : invsq_zero0. `1/0² = 0`. -/
theorem invsq_zero0 : (((0 : ℕ) : ℝ) ^ 2)⁻¹ = 0 := by simp

/-- ORACLE: spectral-theory/GammaCLogSum.v : sum_invsq_shift. -/
theorem sum_invsq_shift (N : ℕ) :
    ∑ k ∈ range (N + 1), (((k : ℝ) + 1) ^ 2)⁻¹ = ∑ k ∈ range (N + 1 + 1), ((k : ℝ) ^ 2)⁻¹ := by
  rw [sum_range_succ' (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹)]
  simp

theorem summable_invsq : Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  exact this.congr fun k => by push_cast; ring

/-- ORACLE: spectral-theory/GammaCLogSum.v : invsq_cv. `Σ_{k ≥ 1} 1/k²` converges. -/
noncomputable def invsq_cv :
    {T : ℝ // Tendsto (fun N => ∑ k ∈ range (N + 1), (((k : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 T)} :=
  ⟨_, summable_invsq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

/-! ## Group B: the two series converge -/

theorem summable_gterm (z : ℂ) (hz : 0 ≤ z.re) : Summable fun k => gterm k z :=
  Summable.of_norm_bounded (summable_invsq.mul_left ‖z‖) fun k => Cmod_gterm_le k z hz

theorem summable_tterm (z : ℂ) (hz : 0 ≤ z.re) : Summable fun k => tterm k z :=
  Summable.of_norm_bounded (summable_invsq.mul_left (2 * (‖z‖ * ‖z‖)))
    fun k => Cmod_tterm_le k z hz

/-- ORACLE: spectral-theory/GammaCLogSum.v : gterm_cv. -/
noncomputable def gterm_cv (z : ℂ) (H : 0 < z.re) : {S : ℂ // Cseries_cv (fun k => gterm k z) S} :=
  ⟨_, Cseries_cv_of_hasSum (summable_gterm z H.le).hasSum⟩

/-- ORACLE: spectral-theory/GammaCLogSum.v : tterm_cv. -/
noncomputable def tterm_cv (z : ℂ) (H : 0 < z.re) : {V : ℂ // Cseries_cv (fun k => tterm k z) V} :=
  ⟨_, Cseries_cv_of_hasSum (summable_tterm z H.le).hasSum⟩

/-- ORACLE (definition): spectral-theory/GammaCLogSum.v : Lf.
`Σ_k tterm k z` on `Re z > 0`, `0` elsewhere. -/
noncomputable def Lf (z : ℂ) : ℂ := if H : 0 < z.re then (tterm_cv z H).1 else 0

/-- ORACLE (definition): spectral-theory/GammaCLogSum.v : Sderiv.
`Σ_k gterm k z` on `Re z > 0`, `0` elsewhere. -/
noncomputable def Sderiv (z : ℂ) : ℂ := if H : 0 < z.re then (gterm_cv z H).1 else 0

theorem Lf_eq_tsum (z : ℂ) (H : 0 < z.re) : Lf z = ∑' k, tterm k z := by
  rw [Lf, dif_pos H]; rfl

theorem Sderiv_eq_tsum (z : ℂ) (H : 0 < z.re) : Sderiv z = ∑' k, gterm k z := by
  rw [Sderiv, dif_pos H]; rfl

/-- `HasSum (tterm · z) (Lf z)` (unconditional convergence) on `Re z > 0`. -/
theorem hasSum_Lf (z : ℂ) (H : 0 < z.re) : HasSum (fun k => tterm k z) (Lf z) := by
  rw [Lf_eq_tsum z H]; exact (summable_tterm z H.le).hasSum

theorem hasSum_Sderiv (z : ℂ) (H : 0 < z.re) : HasSum (fun k => gterm k z) (Sderiv z) := by
  rw [Sderiv_eq_tsum z H]; exact (summable_gterm z H.le).hasSum

/-- ORACLE: spectral-theory/GammaCLogSum.v : Lf_series. -/
theorem Lf_series (z : ℂ) (H : 0 < z.re) : Cseries_cv (fun k => tterm k z) (Lf z) :=
  Cseries_cv_of_hasSum (hasSum_Lf z H)

/-- ORACLE: spectral-theory/GammaCLogSum.v : Sderiv_series. -/
theorem Sderiv_series (z : ℂ) (H : 0 < z.re) : Cseries_cv (fun k => gterm k z) (Sderiv z) :=
  Cseries_cv_of_hasSum (hasSum_Sderiv z H)

private theorem re_shift_pos {z h : ℂ} (Hh : ‖h‖ < z.re / 2) (t : ℝ)
    (ht : 0 ≤ t ∧ t ≤ 1) : z.re / 2 < (z + t * h).re := by
  have h1 : (z + t * h).re = z.re + t * h.re := by simp
  have h2 := abs_re_le_norm h
  have h3 : -‖h‖ ≤ t * h.re := by
    have := neg_abs_le h.re
    nlinarith [ht.1, ht.2, abs_nonneg h.re]
  rw [h1]; linarith

/-- ORACLE: spectral-theory/GammaCLogSum.v : Rn_bound.
`|tterm n (z+h) − tterm n z − gterm n z · h| ≤ 2|h|²/k²` for `|h| < Re z/2`. -/
theorem Rn_bound (z h : ℂ) (n : ℕ) (H0 : 0 < z.re) (Hh : ‖h‖ < z.re / 2) :
    ‖tterm n (z + h) - tterm n z - gterm n z * h‖ ≤
      2 * (((n : ℝ) + 1) ^ 2)⁻¹ * (‖h‖ * ‖h‖) := by
  have hpos := re_shift_pos Hh
  have hr := rem_core z h n (fun t ht => by unfold RG; linarith [hpos t ht])
    ((((n : ℝ) + 1) ^ 2)⁻¹) (fun t ht => Cmod_dgterm_le n _ (by linarith [hpos t ht]))
  have : 0 ≤ (((n : ℝ) + 1) ^ 2)⁻¹ * (‖h‖ * ‖h‖) := by positivity
  linarith

/-! ## Group D: termwise differentiation -/

/-- ORACLE: spectral-theory/GammaCLogSum.v : sum_deriv. -/
theorem sum_deriv (z : ℂ) (H0 : 0 < z.re) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ h Vzh Vz, ‖h‖ < del →
      Cseries_cv (fun k => tterm k (z + h)) Vzh → Cseries_cv (fun k => tterm k z) Vz →
      ‖Vzh - Vz - Sderiv z * h‖ ≤ eps * ‖h‖ := by
  set T := ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹
  have hT0 : 0 ≤ T := tsum_nonneg fun k => by positivity
  refine ⟨min (z.re / 2) (eps / (2 * T + 1)), lt_min (by linarith) (by positivity), ?_⟩
  intro h Vzh Vz Hh Hzh Hz
  have Hh1 : ‖h‖ < z.re / 2 := Hh.trans_le (min_le_left _ _)
  have Hh2 : ‖h‖ < eps / (2 * T + 1) := Hh.trans_le (min_le_right _ _)
  have hzh : 0 < (z + h).re := by
    have := re_shift_pos Hh1 1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul] at this; linarith
  have Szh := (Cseries_cv_iff_hasSum (summable_tterm _ hzh.le) _).1 Hzh
  have Sz := (Cseries_cv_iff_hasSum (summable_tterm _ H0.le) _).1 Hz
  have hD := (Szh.sub Sz).sub ((hasSum_Sderiv z H0).mul_right h)
  have hB : HasSum (fun k : ℕ => 2 * (((k : ℝ) + 1) ^ 2)⁻¹ * (‖h‖ * ‖h‖))
      (2 * T * (‖h‖ * ‖h‖)) := by
    have := (summable_invsq.hasSum.mul_left 2).mul_right (‖h‖ * ‖h‖)
    simpa [mul_assoc] using this
  have hle := hD.norm_le_of_bounded hB fun k => Rn_bound z h k H0 Hh1
  refine hle.trans ?_
  have hn := norm_nonneg h
  have : 2 * T * ‖h‖ ≤ eps := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T + 1)).1 Hh2
    nlinarith
  nlinarith

/-- ORACLE: spectral-theory/GammaCLogSum.v : L_holo. `Lf' = Sderiv` on `Re z > 0`. -/
theorem L_holo (z : ℂ) (H0 : 0 < z.re) : HasDerivAt Lf (Sderiv z) z := by
  rw [← Holomorphic.is_Cderiv_iff_hasDerivAt]
  intro eps heps
  obtain ⟨del', hdel', hd⟩ := sum_deriv z H0 eps heps
  refine ⟨min del' z.re, lt_min hdel' H0, fun h Hh => ?_⟩
  have Hh1 : ‖h‖ < del' := Hh.trans_le (min_le_left _ _)
  have Hh2 : ‖h‖ < z.re := Hh.trans_le (min_le_right _ _)
  have hzh : 0 < (z + h).re := by
    have := abs_re_le_norm h
    simp only [add_re]; linarith [neg_abs_le h.re]
  exact hd h _ _ Hh1 (Lf_series (z + h) hzh) (Lf_series z H0)

/-- ORACLE: spectral-theory/GammaCLogSum.v : Lf_holo. -/
theorem Lf_holo (z : ℂ) (H0 : 0 < z.re) : ∃ d, HasDerivAt Lf d z := ⟨_, L_holo z H0⟩

/-- `Lf` is holomorphic on the right half-plane. -/
theorem differentiableOn_Lf : DifferentiableOn ℂ Lf {z : ℂ | 0 < z.re} := fun z hz =>
  (L_holo z hz).differentiableAt.differentiableWithinAt

/-! ## Real-axis agreement -/

/-- ORACLE: spectral-theory/GammaCLogSum.v : linmul_deriv. -/
theorem linmul_deriv (c t : ℝ) : HasDerivAt (fun x => x * c) c t := by
  simpa using (hasDerivAt_id t).mul_const c

/-- ORACLE: spectral-theory/GammaCLogSum.v : xK_deriv. -/
theorem xK_deriv (K t : ℝ) : HasDerivAt (fun x => x / K) K⁻¹ t := by
  simpa [div_eq_mul_inv] using linmul_deriv K⁻¹ t

/-- ORACLE: spectral-theory/GammaCLogSum.v : f1_deriv. -/
theorem f1_deriv (K t : ℝ) : HasDerivAt (fun x => 1 + x / K) K⁻¹ t :=
  (xK_deriv K t).const_add 1

/-- ORACLE: spectral-theory/GammaCLogSum.v : A_deriv.
`(log(1 + x/K) − x/K)' = 1/(K+t) − 1/K` at `t ≥ 0`. -/
theorem A_deriv (K t : ℝ) (hK : 0 < K) (ht : 0 ≤ t) :
    HasDerivAt (fun x => Real.log (1 + x / K) - x / K) ((K + t)⁻¹ - K⁻¹) t := by
  have hg : 0 < 1 + t / K := by positivity
  convert ((f1_deriv K t).log hg.ne').sub (xK_deriv K t) using 1
  field_simp

/-- ORACLE: spectral-theory/GammaCLogSum.v : zero_deriv_eq. -/
theorem zero_deriv_eq (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ t, a ≤ t ∧ t ≤ b → HasDerivAt f 0 t) : f b = f a := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := fun _ => 0) (C := 0)
    (fun x hx => (hd x hx).hasDerivWithinAt) (fun x _ => by simp) b ⟨hab, le_rfl⟩
  simp at this; linarith

/-- ORACLE: spectral-theory/GammaCLogSum.v : seg_RtoC. -/
theorem seg_RtoC (u : ℝ) : 0 + (u : ℂ) * 1 = (u : ℂ) := by ring

/-- ORACLE: spectral-theory/GammaCLogSum.v : gterm_RtoC. -/
theorem gterm_RtoC (k : ℕ) (t : ℝ) (_ht : 0 ≤ t) :
    gterm k (t : ℂ) = (((((k : ℝ) + 1 + t)⁻¹ - ((k : ℝ) + 1)⁻¹ : ℝ)) : ℂ) := by
  simp [gterm]

private theorem RG_ofReal (t : ℝ) (ht : 0 ≤ t) : RG (0 + (t : ℂ) * 1) := by
  unfold RG; simp; linarith

/-- ORACLE: spectral-theory/GammaCLogSum.v : tterm_line_Re. -/
theorem tterm_line_Re (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => (tterm k (x : ℂ)).re) (((k : ℝ) + 1 + t)⁻¹ - ((k : ℝ) + 1)⁻¹) t := by
  have := is_Cderiv_line_Re (z := 0) (h := 1) (tterm_deriv k _ (RG_ofReal t ht))
  simp only [zero_add, mul_one] at this
  rwa [gterm_RtoC k t ht, Complex.ofReal_re] at this

/-- ORACLE: spectral-theory/GammaCLogSum.v : tterm_line_Im. -/
theorem tterm_line_Im (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => (tterm k (x : ℂ)).im) 0 t := by
  have := is_Cderiv_line_Im (z := 0) (h := 1) (tterm_deriv k _ (RG_ofReal t ht))
  simp only [zero_add, mul_one] at this
  rwa [gterm_RtoC k t ht, Complex.ofReal_im] at this

/-- ORACLE: spectral-theory/GammaCLogSum.v : tterm_RtoC_val.
`tterm k s = log(1 + s/(k+1)) − s/(k+1)` for real `s > 0` (Rocq's ODE-uniqueness route). -/
theorem tterm_RtoC_val (k : ℕ) (s : ℝ) (hs : 0 < s) :
    tterm k (s : ℂ) =
      ((Real.log (1 + s / ((k : ℝ) + 1)) - s / ((k : ℝ) + 1) : ℝ) : ℂ) := by
  have hK := kk_pos k
  set A : ℝ → ℝ := fun x => Real.log (1 + x / ((k : ℝ) + 1)) - x / ((k : ℝ) + 1)
  have hRe : (tterm k (s : ℂ)).re - A s = (tterm k ((0 : ℝ) : ℂ)).re - A 0 :=
    zero_deriv_eq (fun x => (tterm k (x : ℂ)).re - A x) 0 s hs.le fun t ht => by
      simpa using (tterm_line_Re k t ht.1).sub (A_deriv _ t hK ht.1)
  have hIm : (tterm k (s : ℂ)).im = (tterm k ((0 : ℝ) : ℂ)).im :=
    zero_deriv_eq (fun x => (tterm k (x : ℂ)).im) 0 s hs.le fun t ht => tterm_line_Im k t ht.1
  simp only [Complex.ofReal_zero, tterm_0, zero_re, zero_im] at hRe hIm
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0] at hRe
  apply Complex.ext
  · rw [Complex.ofReal_re]; linarith
  · rw [Complex.ofReal_im]; exact hIm

/-- ORACLE: spectral-theory/GammaCLogSum.v : RtoC_Cpsum_loc. -/
theorem RtoC_Cpsum_loc (f : ℕ → ℝ) (N : ℕ) :
    Cpsum (fun k => (f k : ℂ)) N = ((∑ k ∈ range (N + 1), f k : ℝ) : ℂ) := by
  rw [Cpsum_eq]; push_cast; rfl

/-- ORACLE: spectral-theory/GammaCLogSum.v : LW_sum. -/
theorem LW_sum (s : ℝ) (N : ℕ) : LW s (N + 1) = ∑ k ∈ range (N + 1), Lg s (k + 1) := by
  induction N with
  | zero => simp [LW]
  | succ N ih => rw [LW, ih, sum_range_succ _ (N + 1)]

theorem LW_eq_sum (s : ℝ) (N : ℕ) : LW s N = ∑ k ∈ range N, Lg s (k + 1) := by
  rcases N with _ | N
  · simp [LW]
  · exact LW_sum s N

/-- ORACLE: spectral-theory/GammaCLogSum.v : Lf_agree.
`Lf s = Winf s = lim_N Σ_{k ≤ N} (log(1 + s/k) − s/k)` for real `s > 0`. -/
theorem Lf_agree (s : ℝ) (Hs : 0 < s) : Lf (s : ℂ) = (Winf s : ℂ) := by
  have hpos : 0 < (s : ℂ).re := by simpa using Hs
  have hterm : ∀ k : ℕ, tterm k (s : ℂ) = (Lg s (k + 1) : ℂ) := fun k => by
    rw [tterm_RtoC_val k s Hs, Lg]; push_cast; ring_nf
  have h1 := (hasSum_Lf _ hpos).tendsto_sum_nat
  have h2 : Tendsto (fun N => ∑ k ∈ range N, tterm k (s : ℂ)) atTop (𝓝 (Winf s : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (Winf_spec Hs)
    refine this.congr fun N => ?_
    simp only [Function.comp_apply, LW_eq_sum, hterm]; push_cast; rfl
  exact tendsto_nhds_unique h1 h2

/-! ## Beyond Rocq: `Lf` is the log of the Weierstrass product -/

/-- `Lf z = Σ' (log(1 + z/k) − z/k)` (principal `Complex.log`) on `Re z > 0`. -/
theorem Lf_eq_tsum_log (z : ℂ) (H : 0 < z.re) : Lf z = ∑' k, logTerm k z := by
  have hRG : RG z := by unfold RG; linarith
  rw [Lf_eq_tsum z H]; exact tsum_congr fun k => tterm_eq_log k z hRG

theorem exp_logTerm (k : ℕ) (z : ℂ) (hz : RG z) : Complex.exp (logTerm k z) = wcf z (k + 1) := by
  rw [logTerm, Complex.exp_sub, Complex.exp_log
    (slitPlane_ne_zero (one_add_div_mem_slitPlane k z hz)), wcf, div_eq_mul_inv,
    ← Complex.exp_neg]
  push_cast; ring_nf

/-- **`Wc z = exp (Lf z)`** on `Re z > 0`: the infinite Weierstrass product is `e^{Lf}`. -/
theorem Wc_eq_exp_Lf (z : ℂ) (H : 0 < z.re) : Wc z = Complex.exp (Lf z) := by
  have hRG : RG z := by unfold RG; linarith
  have hL : HasSum (fun k => logTerm k z) (Lf z) := by
    have := hasSum_Lf z H
    exact this.congr_fun fun k => (tterm_eq_log k z hRG).symm
  have h1 : Tendsto (fun N => Pprod (wcf z) N) atTop (𝓝 (Complex.exp (Lf z))) := by
    have := (Complex.continuous_exp.tendsto _).comp hL.tendsto_sum_nat
    refine this.congr fun N => ?_
    simp only [Function.comp_apply, Pprod, Complex.exp_sum, prod_range_succ' (wcf z),
      exp_logTerm _ z hRG]
    simp [wcf]
  exact tendsto_nhds_unique (Wc_tendsto z) h1

/-- **`1/Γ(z) = z e^{γz + Lf z}`** on `Re z > 0` (mathlib's `Complex.Gamma`). -/
theorem inv_Gamma_eq_exp_Lf (z : ℂ) (H : 0 < z.re) :
    (Complex.Gamma z)⁻¹ = z * Complex.exp ((gamma : ℂ) * z + Lf z) := by
  rw [← Pc_eq_inv_Gamma, Pc, Wc_eq_exp_Lf z H, Complex.exp_add, mul_assoc]

/-- `Γ(z) ≠ 0` on `Re z > 0`, from `inv_Gamma_eq_exp_Lf`. -/
theorem Gamma_ne_zero_of_re_pos' (z : ℂ) (H : 0 < z.re) : Complex.Gamma z ≠ 0 := by
  intro h0
  have h := inv_Gamma_eq_exp_Lf z H
  rw [h0, inv_zero] at h
  have hz : z ≠ 0 := by rintro rfl; simp at H
  exact mul_ne_zero hz (Complex.exp_ne_zero _) h.symm

/-- The repository's `GammaC` does not vanish on `Re z > 0` (the goal of `GammaCNe0.v`). -/
theorem GammaC_ne_zero (z : ℂ) (H : 0 < z.re) : GammaC.GammaC z ≠ 0 := by
  rw [GammaC.GammaC_eq_Gamma z H]; exact Gamma_ne_zero_of_re_pos' z H

end TDLean.Spectral.GammaCLogSum
