/-
  TDLean.Spectral.CTaylorRemDom

  ORACLE: spectral-theory/CTaylorRemDom.v

  WHAT THE ROCQ FILE PROVES. The domain-restricted B4 of the identity-theorem plan:
  `CTaylorRem.taylor_center_zero` for `f` holomorphic only on the disc `|z| < R + 1` and
  ε–δ continuous everywhere (`Fptc`), with `|w| < R` and `|f| ≤ M` on the circle `|z| = R`.
  The four integrand families `pki_D`, `cci_D`, `rri_D`, `kki_D` are those of `CTaylorRem`
  (`pki_D_eq` … `kki_D_eq`: equal by `rfl`); the only change is that the Cauchy step
  `kki_cauchy_D` uses `CRemovableExtDom.cauchy_interior_dom`. Results: `arc_ne0_D`,
  `arcw_ne_D`, `arcpow_ne0_D`, `Cpow_arc_cont_D`, `Hpki_D`, `Hcci_D`, `Hrri_D`, `Hkki_D`
  (continuity), `cci_pki_D`, `kki_split_D`, `kki_cauchy_D` (`∫ kki_D = 2πi f(w)`),
  `taylor_remainder_D`, `rem_ML_D`, `taylor_center_zero_D` (all `a_k = 0` ⇒ `f(w) = 0`), and
  the definition `Hfcc` (`CcontC f`). All 14 Rocq results and the 5 definitions are ported.

  TRANSCRIPTION (`DICTIONARY.md`). As in `CTaylorRem`: `Cintf h Hh 0 (2π)` is
  `∫ u in 0..2π, h u` (exact for the continuous integrands here), `is_Cderiv` is
  `HasDerivAt`, `Cmod` is `‖·‖`, `mkC 0 (2π)` is `⟨0, 2π⟩`, `Csum` is a `Finset.range` sum.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `pki_D_integral_eq_iteratedDeriv`: for `f` with `DiffContOnCl ℂ f (ball 0 R)`, the
    coefficient `a_k = ∫ pki_D k = 2πi/k! · f^{(k)}(0)`
    (`DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul`).
  * `taylor_center_zero_diffContOnCl`: the honest B4 — only `DiffContOnCl ℂ f (ball 0 R)`
    and `|w| < R`; `eqOn_zero_of_taylor_coeffs_zero`: then `f = 0` on the whole open disc.

  FINDINGS. All true as stated, nothing vacuous. The hypotheses are stronger than needed:
  the global continuity `Fptc`, the larger disc `R + 1` and the bound `Hfbd` (implied by
  continuity on the compact circle) are all unnecessary; `DiffContOnCl ℂ f (ball 0 R)`
  suffices. `HR : 0 < R` follows from `|w| < R`. The factor `2` of `rem_ML_D` is the
  `Cintf_ML` artifact (`rem_ML_D_sharp` has `1`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTaylorRem
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.CCauchyInterior

namespace TDLean.Spectral.CTaylorRemDom

open Complex Finset Metric MeasureTheory TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
open TDLean.Spectral.CTaylor (tterm trem kernel_geom)

section TaylorRemDom

variable (Rr : ℝ) (f : ℂ → ℂ) (w : ℂ)

/-- ORACLE: spectral-theory/CTaylorRemDom.v : Hfcc.
Pointwise ε–δ continuity everywhere gives `CcontC f`. -/
theorem Hfcc (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) : CcontC f :=
  PerronRemovable.ptcont_CcontC f Fptc

variable {Rr f w}

/-- ORACLE: spectral-theory/CTaylorRemDom.v : arc_ne0_D. -/
theorem arc_ne0_D (HR : 0 < Rr) (u : ℝ) : arc Rr u ≠ 0 := CTaylorRem.arc_ne0 HR u

/-- ORACLE: spectral-theory/CTaylorRemDom.v : arcw_ne_D. -/
theorem arcw_ne_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (u : ℝ) : arc Rr u - w ≠ 0 :=
  CTaylorRem.arcw_ne HR Hw u

/-- ORACLE: spectral-theory/CTaylorRemDom.v : arcpow_ne0_D. -/
theorem arcpow_ne0_D (HR : 0 < Rr) (k : ℕ) (u : ℝ) : arc Rr u ^ k ≠ 0 :=
  CTaylorRem.arcpow_ne0 HR k u

variable (Rr f w)

/-- ORACLE: spectral-theory/CTaylorRemDom.v : pki_D. The `a_k` integrand `f/z^{k+1} · z'`. -/
noncomputable def pki_D (k : ℕ) (u : ℝ) : ℂ :=
  f (arc Rr u) * (arc Rr u ^ (k + 1))⁻¹ * arc' Rr u
/-- ORACLE: spectral-theory/CTaylorRemDom.v : cci_D. `w^k f/z^{k+1} · z'`. -/
noncomputable def cci_D (k : ℕ) (u : ℝ) : ℂ := f (arc Rr u) * tterm w (arc Rr u) k * arc' Rr u
/-- ORACLE: spectral-theory/CTaylorRemDom.v : rri_D. The remainder integrand. -/
noncomputable def rri_D (n : ℕ) (u : ℝ) : ℂ := f (arc Rr u) * trem w (arc Rr u) n * arc' Rr u
/-- ORACLE: spectral-theory/CTaylorRemDom.v : kki_D. The full Cauchy-kernel integrand. -/
noncomputable def kki_D (u : ℝ) : ℂ := f (arc Rr u) * (arc Rr u - w)⁻¹ * arc' Rr u

theorem pki_D_eq : pki_D Rr f = CTaylorRem.pki Rr f := rfl
theorem cci_D_eq : cci_D Rr f w = CTaylorRem.cci Rr f w := rfl
theorem rri_D_eq : rri_D Rr f w = CTaylorRem.rri Rr f w := rfl
theorem kki_D_eq : kki_D Rr f w = CTaylorRem.kki Rr f w := rfl

/-- ORACLE: spectral-theory/CTaylorRemDom.v : Cpow_arc_cont_D. -/
theorem Cpow_arc_cont_D (k : ℕ) : Continuous fun u => arc Rr u ^ k :=
  CTaylorRem.Cpow_arc_cont Rr k

variable {Rr f w}

/-! ### Continuity, from continuity of `f` along the circle only -/

theorem Hpki_of (HR : 0 < Rr) (hc : Continuous fun u => f (arc Rr u)) (k : ℕ) :
    Continuous (pki_D Rr f k) :=
  (hc.mul ((Cpow_arc_cont_D Rr (k + 1)).inv₀ fun u => arcpow_ne0_D HR _ u)).mul
    (CTaylorRem.continuous_arc' Rr)

theorem Hcci_of (HR : 0 < Rr) (hc : Continuous fun u => f (arc Rr u)) (k : ℕ) :
    Continuous (cci_D Rr f w k) := by
  unfold cci_D tterm
  exact (hc.mul (continuous_const.mul
    ((Cpow_arc_cont_D Rr (k + 1)).inv₀ fun u => arcpow_ne0_D HR _ u))).mul
    (CTaylorRem.continuous_arc' Rr)

theorem Hrri_of (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (hc : Continuous fun u => f (arc Rr u))
    (n : ℕ) : Continuous (rri_D Rr f w n) := by
  unfold rri_D trem
  exact (hc.mul (continuous_const.mul
    (((Cpow_arc_cont_D Rr n).mul ((CTaylorRem.continuous_arc Rr).sub continuous_const)).inv₀
      fun u => mul_ne_zero (arcpow_ne0_D HR _ u) (arcw_ne_D HR Hw u)))).mul
    (CTaylorRem.continuous_arc' Rr)

theorem Hkki_of (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (hc : Continuous fun u => f (arc Rr u)) :
    Continuous (kki_D Rr f w) :=
  (hc.mul (((CTaylorRem.continuous_arc Rr).sub continuous_const).inv₀
    fun u => arcw_ne_D HR Hw u)).mul (CTaylorRem.continuous_arc' Rr)

/-- ORACLE: spectral-theory/CTaylorRemDom.v : Hpki_D. -/
theorem Hpki_D (HR : 0 < Rr) (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) (k : ℕ) : Continuous (pki_D Rr f k) :=
  CTaylorRem.Hpki HR (Hfcc f Fptc) k

/-- ORACLE: spectral-theory/CTaylorRemDom.v : Hcci_D. -/
theorem Hcci_D (HR : 0 < Rr) (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) (k : ℕ) : Continuous (cci_D Rr f w k) :=
  CTaylorRem.Hcci HR (Hfcc f Fptc) k

/-- ORACLE: spectral-theory/CTaylorRemDom.v : Hrri_D. -/
theorem Hrri_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) (n : ℕ) : Continuous (rri_D Rr f w n) :=
  CTaylorRem.Hrri HR Hw (Hfcc f Fptc) n

/-- ORACLE: spectral-theory/CTaylorRemDom.v : Hkki_D. -/
theorem Hkki_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) : Continuous (kki_D Rr f w) :=
  CTaylorRem.Hkki HR Hw (Hfcc f Fptc)

/-- ORACLE: spectral-theory/CTaylorRemDom.v : cci_pki_D. -/
theorem cci_pki_D (k : ℕ) (u : ℝ) : cci_D Rr f w k u = w ^ k * pki_D Rr f k u :=
  CTaylorRem.cci_pki k u

/-- ORACLE: spectral-theory/CTaylorRemDom.v : kki_split_D. -/
theorem kki_split_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (u : ℝ) :
    kki_D Rr f w u = ∑ k ∈ range n, cci_D Rr f w k u + rri_D Rr f w n u :=
  CTaylorRem.kki_split HR Hw n u

/-- ORACLE: spectral-theory/CTaylorRemDom.v : kki_cauchy_D.
`∫₀^{2π} kki_D = 2πi f(w)`, for `f` holomorphic on `|z| < R + 1` and continuous. -/
theorem kki_cauchy_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr)
    (Hfhol_disk : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt f d z)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) :
    ∫ u in (0 : ℝ)..2 * Real.pi, kki_D Rr f w u = ⟨0, 2 * Real.pi⟩ * f w := by
  obtain ⟨dw, Hdw⟩ := Hfhol_disk w (by linarith)
  rw [← CRemovableExtDom.cauchy_interior_dom f Rr w dw HR Hw Hdw Fptc
    (fun z hz _ => Hfhol_disk z hz), pathint_eq ((Ccont_iff _).2 (Hkki_D HR Hw Fptc))]
  rfl

/-- The split, integrated, from the Cauchy step `hK` and continuity of `f` on the circle. -/
theorem taylor_remainder_of (HR : 0 < Rr) (Hw : ‖w‖ < Rr)
    (hc : Continuous fun u => f (arc Rr u))
    (hK : ∫ u in (0 : ℝ)..2 * Real.pi, kki_D Rr f w u = ⟨0, 2 * Real.pi⟩ * f w) (n : ℕ) :
    (⟨0, 2 * Real.pi⟩ : ℂ) * f w =
      ∑ k ∈ range n, (∫ u in (0 : ℝ)..2 * Real.pi, cci_D Rr f w k u)
        + ∫ u in (0 : ℝ)..2 * Real.pi, rri_D Rr f w n u := by
  rw [← hK, ← CTaylor.Cintf_Csum _ n (Hcci_of HR hc),
    ← intervalIntegral.integral_add
      ((CTaylor.Ccont_Csum _ (Hcci_of HR hc) n).intervalIntegrable _ _)
      ((Hrri_of HR Hw hc n).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => kki_split_D HR Hw n u

/-- ORACLE: spectral-theory/CTaylorRemDom.v : taylor_remainder_D.
`2πi f(w) = Σ_{k<n} ∫ cci_D k + ∫ rri_D n`. -/
theorem taylor_remainder_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr)
    (Hfhol_disk : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt f d z)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) (n : ℕ) :
    (⟨0, 2 * Real.pi⟩ : ℂ) * f w =
      ∑ k ∈ range n, (∫ u in (0 : ℝ)..2 * Real.pi, cci_D Rr f w k u)
        + ∫ u in (0 : ℝ)..2 * Real.pi, rri_D Rr f w n u :=
  taylor_remainder_of HR Hw (CTaylorRem.continuous_f_arc (Hfcc f Fptc))
    (kki_cauchy_D HR Hw Hfhol_disk Fptc) n

/-- ORACLE: spectral-theory/CTaylorRemDom.v : rem_ML_D.
`|∫ rri_D n| ≤ 2 (M R/(R − |w|) (|w|/R)ⁿ)(2π − 0)`. -/
theorem rem_ML_D (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (Mf : ℝ) (HMf : 0 ≤ Mf)
    (Hbd : ∀ u, ‖f (arc Rr u)‖ ≤ Mf) :
    ‖∫ u in (0 : ℝ)..2 * Real.pi, rri_D Rr f w n u‖
      ≤ 2 * (Mf * Rr / (Rr - ‖w‖) * (‖w‖ / Rr) ^ n) * (2 * Real.pi - 0) :=
  CTaylorRem.rem_ML HR Hw n Mf HMf Hbd

/-- `rem_ML_D` without the factor `2`. -/
theorem rem_ML_D_sharp (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (Mf : ℝ)
    (Hbd : ∀ u, ‖f (arc Rr u)‖ ≤ Mf) :
    ‖∫ u in (0 : ℝ)..2 * Real.pi, rri_D Rr f w n u‖
      ≤ (Mf * Rr / (Rr - ‖w‖) * (‖w‖ / Rr) ^ n) * (2 * Real.pi - 0) :=
  CTaylorRem.rem_ML_sharp HR Hw n Mf Hbd

/-- The B4 argument from its three inputs: continuity of `f` on the circle, a bound there,
and the Cauchy step `hK`. -/
theorem taylor_center_zero_of (HR : 0 < Rr) (Hw : ‖w‖ < Rr)
    (hc : Continuous fun u => f (arc Rr u))
    (hK : ∫ u in (0 : ℝ)..2 * Real.pi, kki_D Rr f w u = ⟨0, 2 * Real.pi⟩ * f w)
    (Hfbd : ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖f (arc Rr u)‖ ≤ Mf)
    (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki_D Rr f k u = 0) : f w = 0 := by
  obtain ⟨Mf, HMf, Hbd⟩ := Hfbd
  have Hcci0 : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, cci_D Rr f w k u = 0 := by
    intro k
    simp only [cci_pki_D]
    exact (intervalIntegral.integral_const_mul (w ^ k) (pki_D Rr f k)).trans
      (by erw [Hak k, mul_zero])
  have Hfw : ∀ n, (⟨0, 2 * Real.pi⟩ : ℂ) * f w
      = ∫ u in (0 : ℝ)..2 * Real.pi, rri_D Rr f w n u := by
    intro n; rw [taylor_remainder_of HR Hw hc hK n]; simp [Hcci0]
  have hpi := Real.pi_pos
  have hd : 0 < Rr - ‖w‖ := by linarith
  have Hbound : ∀ n : ℕ, 2 * Real.pi * ‖f w‖
      ≤ (2 * (Mf * Rr / (Rr - ‖w‖)) * (2 * Real.pi)) * (‖w‖ / Rr) ^ n := by
    intro n
    have h := rem_ML_D HR Hw n Mf HMf Hbd
    rw [← Hfw n, norm_mul, CTaylorRem.norm_two_pi_I] at h
    linarith
  have Hzero := CTaylorRem.le_all_pow_zero _ _ _ (by positivity) (by positivity)
    ((div_lt_one HR).2 Hw) (by positivity) Hbound
  have : ‖f w‖ = 0 := by
    rcases mul_eq_zero.1 Hzero with h | h
    · linarith
    · exact h
  exact norm_eq_zero.1 this

/-- ORACLE: spectral-theory/CTaylorRemDom.v : taylor_center_zero_D.
(B4, centre form, domain-restricted) `f` holomorphic on `|z| < R + 1`, ε–δ continuous,
bounded on `|z| = R`, `|w| < R`: if every `a_k = ∫₀^{2π} pki_D k` vanishes, `f(w) = 0`. -/
theorem taylor_center_zero_D (HR : 0 < Rr)
    (Hfhol_disk : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt f d z)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps)
    (Hw : ‖w‖ < Rr) (Hfbd : ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖f (arc Rr u)‖ ≤ Mf)
    (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki_D Rr f k u = 0) : f w = 0 :=
  taylor_center_zero_of HR Hw (CTaylorRem.continuous_f_arc (Hfcc f Fptc))
    (kki_cauchy_D HR Hw Hfhol_disk Fptc) Hfbd Hak

end TaylorRemDom

/-! ## Beyond Rocq: `DiffContOnCl` is enough -/

section Honest

variable {Rr : ℝ} {f : ℂ → ℂ}

theorem continuous_f_arc_of_diffContOnCl (HR : 0 < Rr) (hf : DiffContOnCl ℂ f (ball 0 Rr)) :
    Continuous fun u => f (arc Rr u) := by
  refine hf.continuousOn_ball.comp_continuous (CTaylorRem.continuous_arc Rr) fun u => ?_
  rw [mem_closedBall, dist_zero_right, CTaylorRem.norm_arc HR.le]

/-- **`a_k = 2πi/k! · f^{(k)}(0)`** for `f` holomorphic on `|z| < R`, continuous on `|z| ≤ R`. -/
theorem pki_D_integral_eq_iteratedDeriv (HR : 0 < Rr) (hf : DiffContOnCl ℂ f (ball 0 Rr))
    (k : ℕ) : ∫ u in (0 : ℝ)..2 * Real.pi, pki_D Rr f k u
      = 2 * Real.pi * I / k.factorial * iteratedDeriv k f 0 := by
  have hp := Hpki_of HR (continuous_f_arc_of_diffContOnCl HR hf) k
  have hg : Continuous fun u => (fun z => (1 / (z - 0) ^ (k + 1)) • f z) (arc Rr u)
      * arc' Rr u := hp.congr fun u => by simp only [pki_D, sub_zero, smul_eq_mul]; ring
  have h := pathint_arc_eq_circleIntegral Rr (fun z => (1 / (z - 0) ^ (k + 1)) • f z) hg
  rw [pathint_eq ((Ccont_iff _).2 hg),
    hf.circleIntegral_one_div_sub_center_pow_smul HR k, smul_eq_mul] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [pki_D, sub_zero, smul_eq_mul]; ring

/-- **Honest domain-restricted B4**: `f` holomorphic on `|z| < R` and continuous on
`|z| ≤ R`, `|w| < R`; if every `a_k` vanishes, `f(w) = 0`. -/
theorem taylor_center_zero_diffContOnCl {w : ℂ} (hf : DiffContOnCl ℂ f (ball 0 Rr))
    (Hw : ‖w‖ < Rr) (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki_D Rr f k u = 0) :
    f w = 0 := by
  have HR : 0 < Rr := (norm_nonneg w).trans_lt Hw
  have hc := continuous_f_arc_of_diffContOnCl HR hf
  have hK : ∫ u in (0 : ℝ)..2 * Real.pi, kki_D Rr f w u = ⟨0, 2 * Real.pi⟩ * f w := by
    rw [← CCauchyInterior.cauchy_interior_pathint hf Hw,
      pathint_eq ((Ccont_iff _).2 (Hkki_of HR Hw hc))]
    rfl
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) Rr).exists_bound_of_continuousOn
    (hf.continuousOn_ball.mono sphere_subset_closedBall)
  refine taylor_center_zero_of HR Hw hc hK ⟨max M 0, le_max_right _ _, fun u => ?_⟩ Hak
  refine (hM _ ?_).trans (le_max_left _ _)
  rw [mem_sphere, dist_zero_right, CTaylorRem.norm_arc HR.le]

/-- If every Taylor coefficient on `|z| = R` vanishes, `f = 0` on the whole open disc. -/
theorem eqOn_zero_of_taylor_coeffs_zero (hf : DiffContOnCl ℂ f (ball 0 Rr))
    (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki_D Rr f k u = 0) :
    Set.EqOn f 0 (ball 0 Rr) := fun z hz =>
  taylor_center_zero_diffContOnCl hf (by simpa using hz) Hak

/-- The Rocq hypotheses imply `DiffContOnCl ℂ f (ball 0 R)`. -/
theorem diffContOnCl_of_D_hyps (Hfhol_disk : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt f d z)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖f z' - f z‖ < eps) : DiffContOnCl ℂ f (ball 0 Rr) := by
  have hc : Continuous f := Metric.continuous_iff.2 fun z eps heps => by
    obtain ⟨del, hdel, h⟩ := Fptc z eps heps
    exact ⟨del, hdel, fun z' hz' => by rw [dist_eq_norm] at hz' ⊢; exact h z' hz'⟩
  refine ⟨fun z hz => ?_, hc.continuousOn⟩
  have : ‖z‖ < Rr + 1 := by rw [mem_ball, dist_zero_right] at hz; linarith
  obtain ⟨d, hd⟩ := Hfhol_disk z this
  exact hd.differentiableAt.differentiableWithinAt

end Honest

end TDLean.Spectral.CTaylorRemDom
