/-
  TDLean.Spectral.CBaseDeriv2

  ORACLE: spectral-theory/CBaseDeriv2.v

  WHAT IS PROVED. All thirteen Rocq results. With `A = t^{1-s}`, `B = (1-s)⁻¹`, `L = ln t`,
  the function
    `d2sGC s t = L² A B − 2 L A B² + 2 A B³`
  (Rocq's explicit "second `s`-derivative of `GC s t = t^{1-s}/(1-s)`") has base derivative
    `d/dt d2sGC s t = (ln t)² t^{-s} = d2k (-s) t`   for `t > 0`, `s ≠ 1`
  (componentwise: `base_deriv_d2sGC_Re`, `base_deriv_d2sGC_Im`). Ingredients: the product
  rule for one term `φ(t) · t^{1-s} K` (`base_deriv_term_Re/_Im`), the raw derivative
  `dd2sGC` and its collapse `dd_eq : dd2sGC s t = d2k (-s) t` through the field identity
  `d2sGC_cancel`, `t^{1-s} = t · t^{-s}` (`Cpw_onems`), `combine_real`, and four trivial
  `Re`/`Im` linearity lemmas.

  MATHLIB IDENTIFICATIONS. `Cpw t w = (t : ℂ)^w` for `t > 0`, Rocq `ln = Real.log` on
  `t > 0`, `derivable_pt_lim ↔ HasDerivAt`, `RtoC = ofReal`. The two componentwise results
  are the parts of one complex derivative `d2sGC_hasDerivAt`; over `cpow` it reads
  `HasDerivAt (fun u ↦ d2sGC s u) ((log t)² · t^{-s}) t` (`d2sGC_hasDerivAt_cpow`).

  The header's description of `d2sGC` as "the second `s`-derivative of `GC`" is a name in
  Rocq, not a proved fact; it is proved here: `GC_hasDerivAt_s` (`∂/∂s GC = d1sGC`) and
  `d1sGC_hasDerivAt_s` (`∂/∂s d1sGC = d2sGC`), for `s ≠ 1`, with `GC` from `CZetaTerm`.

  FINDINGS. All true as stated. `d2sGC_cancel` is a field identity needing only
  `1 - s ≠ 0`; `Cpw_onems` needs `t > 0` (for `t ≤ 0`, `Cpw t _ = 1`). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CBaseDeriv
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CPower

namespace TDLean.Spectral.CBaseDeriv2

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CPowBase TDLean.Spectral.CBaseDeriv

/-- One term `φ(u) · u^{1-s} K` as a complex function of the real base. -/
theorem base_deriv_term (phi : ℝ → ℝ) (phi' : ℝ) (K s : ℂ) (t : ℝ) (ht : 0 < t)
    (hphi : HasDerivAt phi phi' t) :
    HasDerivAt (fun u => (phi u : ℂ) * (Cpw u (1 - s) * K))
      ((phi' : ℂ) * (Cpw t (1 - s) * K) + (phi t : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * K)) t :=
  hphi.ofReal_comp.mul ((Cpw_hasDerivAt t (1 - s) ht).mul_const K)

/-- ORACLE: spectral-theory/CBaseDeriv2.v : base_deriv_term_Re. -/
theorem base_deriv_term_Re (phi : ℝ → ℝ) (phi' : ℝ) (K s : ℂ) (t : ℝ) (ht : 0 < t)
    (hphi : HasDerivAt phi phi' t) :
    HasDerivAt (fun u => ((phi u : ℂ) * (Cpw u (1 - s) * K)).re)
      (phi' * (Cpw t (1 - s) * K).re + phi t * ((1 - s) * Cpw t (1 - s - 1) * K).re) t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (base_deriv_term phi phi' K s t ht hphi)
  simpa [Function.comp_def, re_ofReal_mul] using this

/-- ORACLE: spectral-theory/CBaseDeriv2.v : base_deriv_term_Im. -/
theorem base_deriv_term_Im (phi : ℝ → ℝ) (phi' : ℝ) (K s : ℂ) (t : ℝ) (ht : 0 < t)
    (hphi : HasDerivAt phi phi' t) :
    HasDerivAt (fun u => ((phi u : ℂ) * (Cpw u (1 - s) * K)).im)
      (phi' * (Cpw t (1 - s) * K).im + phi t * ((1 - s) * Cpw t (1 - s - 1) * K).im) t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (base_deriv_term phi phi' K s t ht hphi)
  simpa [Function.comp_def, im_ofReal_mul] using this

/-- ORACLE: spectral-theory/CBaseDeriv2.v : d2sGC_cancel. -/
theorem d2sGC_cancel (Q onems : ℂ) (a : ℝ) (h : onems ≠ 0) :
    ((((2 * a : ℝ) : ℂ) * (Q * onems⁻¹) + ((a * a : ℝ) : ℂ) * (onems * Q * onems⁻¹))
      + (((-2 : ℝ) : ℂ) * (Q * (onems⁻¹ * onems⁻¹))
        + ((-2 * a : ℝ) : ℂ) * (onems * Q * (onems⁻¹ * onems⁻¹))))
      + (((0 : ℝ) : ℂ) * (Q * (onems⁻¹ * (onems⁻¹ * onems⁻¹)))
        + ((2 : ℝ) : ℂ) * (onems * Q * (onems⁻¹ * (onems⁻¹ * onems⁻¹))))
      = ((a * a : ℝ) : ℂ) * Q := by
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/CBaseDeriv2.v : Cpw_onems. `t^{1-s} = t · t^{-s}`. -/
theorem Cpw_onems (s : ℂ) (t : ℝ) (ht : 0 < t) : Cpw t (1 - s) = (t : ℂ) * Cpw t (-s) := by
  rw [sub_eq_add_neg, Cpw_split]
  congr 1
  have := Cpw_RtoC t 1
  push_cast at this
  rw [this, Rpower_eq_rpow ht, Real.rpow_one]

/-- ORACLE: spectral-theory/CBaseDeriv2.v : combine_real. -/
theorem combine_real (r t : ℝ) (Q K : ℂ) (ht : t ≠ 0) :
    ((r * t⁻¹ : ℝ) : ℂ) * ((t : ℂ) * Q * K) = (r : ℂ) * (Q * K) := by
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp

/-- ORACLE: spectral-theory/CBaseDeriv2.v : RtoC0_mul. -/
theorem RtoC0_mul (x : ℂ) : ((0 : ℝ) : ℂ) * x = 0 := by simp

/-- Transcription of `dd2sGC`, the raw base derivative of `d2sGC`. -/
noncomputable def dd2sGC (s : ℂ) (t : ℝ) : ℂ :=
  ((((2 * ln t * t⁻¹ : ℝ) : ℂ) * (Cpw t (1 - s) * (1 - s)⁻¹)
      + ((ln t * ln t : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * (1 - s)⁻¹))
    + (((-2 * t⁻¹ : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹))
      + ((-2 * ln t : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * ((1 - s)⁻¹ * (1 - s)⁻¹))))
  + (((0 : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)))
    + ((2 : ℝ) : ℂ) * ((1 - s) * Cpw t (1 - s - 1) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹))))

/-- ORACLE: spectral-theory/CBaseDeriv2.v : dd_eq. -/
theorem dd_eq (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) : dd2sGC s t = d2k (-s) t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hP1 : Cpw t (1 - s - 1) = Cpw t (-s) := by congr 1; ring
  rw [dd2sGC, d2k, hP1, Cpw_onems s t ht]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/CBaseDeriv2.v : Re_Cadd. -/
theorem Re_Cadd (a b : ℂ) : (a + b).re = a.re + b.re := add_re a b
/-- ORACLE: spectral-theory/CBaseDeriv2.v : Im_Cadd. -/
theorem Im_Cadd (a b : ℂ) : (a + b).im = a.im + b.im := add_im a b
/-- ORACLE: spectral-theory/CBaseDeriv2.v : Re_RtoC_mul. -/
theorem Re_RtoC_mul (r : ℝ) (c : ℂ) : ((r : ℂ) * c).re = r * c.re := re_ofReal_mul r c
/-- ORACLE: spectral-theory/CBaseDeriv2.v : Im_RtoC_mul. -/
theorem Im_RtoC_mul (r : ℝ) (c : ℂ) : ((r : ℂ) * c).im = r * c.im := im_ofReal_mul r c

/-- Transcription of `d2sGC`: `L² A B − 2 L A B² + 2 A B³`. -/
noncomputable def d2sGC (s : ℂ) (t : ℝ) : ℂ :=
  (((ln t * ln t : ℝ) : ℂ) * (Cpw t (1 - s) * (1 - s)⁻¹)
    + ((-2 * ln t : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹)))
  + ((2 : ℝ) : ℂ) * (Cpw t (1 - s) * ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)))

/-- The complex derivative behind the two Rocq knot lemmas, before collapsing. -/
theorem d2sGC_hasDerivAt_raw (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (d2sGC s) (dd2sGC s t) t := by
  have hl : HasDerivAt (fun u => ln u) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (ln_eventually ht)
  have h1 := base_deriv_term (fun u => ln u * ln u) (2 * ln t * t⁻¹) ((1 - s)⁻¹) s t ht
    (dln_sq t ht)
  have h2 := base_deriv_term (fun u => -2 * ln u) (-2 * t⁻¹) ((1 - s)⁻¹ * (1 - s)⁻¹) s t ht
    (by simpa using hl.const_mul (-2))
  have h3 := base_deriv_term (fun _ => 2) 0 ((1 - s)⁻¹ * ((1 - s)⁻¹ * (1 - s)⁻¹)) s t ht
    (hasDerivAt_const t 2)
  have := (h1.add h2).add h3
  exact this

/-- The knot as one complex derivative: `d/dt d2sGC s t = d2k (-s) t`. -/
theorem d2sGC_hasDerivAt (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (d2sGC s) (d2k (-s) t) t := by
  rw [← dd_eq s t ht hs]; exact d2sGC_hasDerivAt_raw s t ht

/-- ORACLE: spectral-theory/CBaseDeriv2.v : base_deriv_d2sGC_Re. -/
theorem base_deriv_d2sGC_Re (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun u => (d2sGC s u).re) (d2k (-s) t).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (d2sGC_hasDerivAt s t ht hs)
  simpa using this

/-- ORACLE: spectral-theory/CBaseDeriv2.v : base_deriv_d2sGC_Im. -/
theorem base_deriv_d2sGC_Im (s : ℂ) (t : ℝ) (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun u => (d2sGC s u).im) (d2k (-s) t).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (d2sGC_hasDerivAt s t ht hs)
  simpa using this

/-! ## mathlib form, and the `s`-derivatives the Rocq names assert -/

/-- For `t > 0`, `d2sGC` over mathlib's `log`, `cpow`. -/
theorem d2sGC_eq_cpow (s : ℂ) {t : ℝ} (ht : 0 < t) :
    d2sGC s t = (Real.log t : ℂ) ^ 2 * (t : ℂ) ^ (1 - s) / (1 - s)
      - 2 * (Real.log t : ℂ) * (t : ℂ) ^ (1 - s) / (1 - s) ^ 2
      + 2 * (t : ℂ) ^ (1 - s) / (1 - s) ^ 3 := by
  rw [d2sGC, Cpw_eq_cpow ht, ln_of_pos ht]; push_cast
  simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- The knot over `cpow`: `d/dt d2sGC s t = (log t)² t^{-s}` (`t > 0`, `s ≠ 1`). -/
theorem d2sGC_hasDerivAt_cpow (s : ℂ) {t : ℝ} (ht : 0 < t) (hs : 1 - s ≠ 0) :
    HasDerivAt (d2sGC s) ((Real.log t : ℂ) ^ 2 * (t : ℂ) ^ (-s)) t := by
  rw [← d2k_eq_cpow (-s) ht]; exact d2sGC_hasDerivAt s t ht hs

/-- The first `s`-derivative of `GC s t = t^{1-s}/(1-s)`: `-L A B + A B²`. -/
noncomputable def d1sGC (s : ℂ) (t : ℝ) : ℂ :=
  -(ln t : ℂ) * Cpw t (1 - s) * (1 - s)⁻¹ + Cpw t (1 - s) * ((1 - s)⁻¹ * (1 - s)⁻¹)

theorem Cpw_one_sub_hasDerivAt_s (s : ℂ) (t : ℝ) :
    HasDerivAt (fun s => Cpw t (1 - s)) (-((ln t : ℂ) * Cpw t (1 - s))) s := by
  have h := (TDLean.Spectral.CPower.Cpw_deriv_all t (1 - s)).comp s
    ((hasDerivAt_id s).const_sub 1)
  simpa using h

theorem inv_one_sub_hasDerivAt_s (s : ℂ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun s => (1 - s)⁻¹) ((1 - s)⁻¹ * (1 - s)⁻¹) s := by
  have h := (hasDerivAt_inv hs).comp s ((hasDerivAt_id s).const_sub 1)
  convert h using 1
  field_simp

/-- `∂/∂s GC s t = d1sGC s t` (`s ≠ 1`), with `GC` from `CZetaTerm`. -/
theorem GC_hasDerivAt_s (s : ℂ) (t : ℝ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun s => TDLean.Spectral.CZetaTerm.GC s t) (d1sGC s t) s := by
  have := (Cpw_one_sub_hasDerivAt_s s t).mul (inv_one_sub_hasDerivAt_s s hs)
  convert this using 1
  simp only [d1sGC]; ring

/-- `∂/∂s d1sGC s t = d2sGC s t` (`s ≠ 1`): `d2sGC` is the second `s`-derivative of `GC`. -/
theorem d1sGC_hasDerivAt_s (s : ℂ) (t : ℝ) (hs : 1 - s ≠ 0) :
    HasDerivAt (fun s => d1sGC s t) (d2sGC s t) s := by
  have hA := Cpw_one_sub_hasDerivAt_s s t
  have hB := inv_one_sub_hasDerivAt_s s hs
  have := ((hA.const_mul (-(ln t : ℂ))).mul hB).add (hA.mul (hB.mul hB))
  convert this using 1
  simp only [d2sGC, Pi.mul_apply]; push_cast; ring

end TDLean.Spectral.CBaseDeriv2
