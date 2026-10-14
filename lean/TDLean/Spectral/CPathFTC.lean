/-
  TDLean.Spectral.CPathFTC

  ORACLE: spectral-theory/CPathFTC.v

  What the Rocq file proves. Six results:
  * `Re_Cadd`, `Im_Cadd`: `Re (a + b) = Re a + Re b`, `Im (a + b) = Im a + Im b`;
  * `Cderiv_path_Re`, `Cderiv_path_Im` (path chain rule): if `F` is complex-differentiable
    at `γ u` with derivative `d`, and `Re γ`, `Im γ` have real derivatives `Re γ'(u)`,
    `Im γ'(u)` at `u`, then `s ↦ Re F(γ s)` (resp. `Im`) has derivative `Re (d γ'(u))`
    (resp. `Im`) at `u`;
  * `pathint_FTC`: for `a ≤ b`, a continuous integrand `u ↦ f(γ u) γ'(u)`, `H' = f` at every
    `γ s` and `γ' = γ̇` componentwise on `[a, b]`:
    `∫ₐᵇ f(γ u) γ'(u) du = H(γ b) - H(γ a)`;
  * `pathint_primitive_loop`: if moreover `γ a = γ b`, the integral is `0`.

  mathlib identification. `is_Cderiv F z d ↔ HasDerivAt F d z`
  (`Holomorphic.is_Cderiv_iff_hasDerivAt`), `derivable_pt_lim f x l ↔ HasDerivAt f l x`
  (`CoqReals.derivable_pt_lim_iff`), `pathint ... = ∫ u in a..b, f (γ u) * γ' u`
  (`CPathIntegral.pathint_eq`). Componentwise real derivatives of `γ : ℝ → ℂ` are exactly
  `HasDerivAt γ (γ' u) u` (`hasDerivAt_iff_re_im`), so the chain rule is mathlib's
  `HasDerivAt.comp` (ℝ → ℂ → ℂ) followed by `HasDerivAt` of `re`/`im`; the path FTC is
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`. The Coq statements are transcribed
  literally as `Cderiv_path_Re_coq` / `Cderiv_path_Im_coq`.

  Existing brick. `TDLean.Newman.truncContour_eq_zero_of_primitive` (Newman/Contour.lean) is
  `pathint_primitive_loop` specialised to Zagier's truncated contour (arc + chord).

  Findings. All statements are correct as stated. The hand-made ε-δ proofs of the chain
  rule (≈200 lines of Coq) are one line of mathlib. `pathint_FTC` only needs the integrand
  to be interval-integrable on `[a, b]` (`pathint_FTC_of_intervalIntegrable`); global
  continuity (Coq `Ccont`) is more than is used. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.Holomorphic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace TDLean.Spectral.CPathFTC

open Complex Set TDLean.Spectral.CoqReals TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CPathFTC.v : Re_Cadd. -/
theorem Re_Cadd (a b : ℂ) : (a + b).re = a.re + b.re := Complex.add_re a b

/-- ORACLE: spectral-theory/CPathFTC.v : Im_Cadd. -/
theorem Im_Cadd (a b : ℂ) : (a + b).im = a.im + b.im := Complex.add_im a b

/-- A path `ℝ → ℂ` is differentiable iff its real and imaginary parts are, componentwise. -/
theorem hasDerivAt_iff_re_im (gam : ℝ → ℂ) (g' : ℂ) (u : ℝ) :
    HasDerivAt gam g' u ↔
      HasDerivAt (fun s => (gam s).re) g'.re u ∧ HasDerivAt (fun s => (gam s).im) g'.im u := by
  constructor
  · intro h
    exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h,
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h⟩
  · rintro ⟨hr, hi⟩
    have h := (hr.ofReal_comp).add ((hi.ofReal_comp).mul_const I)
    have e1 : ((fun s => ((gam s).re : ℂ)) + fun s => ((gam s).im : ℂ) * I) = gam :=
      funext fun s => Complex.re_add_im (gam s)
    have e2 : (g'.re : ℂ) + (g'.im : ℂ) * I = g' := Complex.re_add_im g'
    rw [e1, e2] at h
    exact h

/-- The path chain rule over mathlib: `(F ∘ γ)'(u) = F'(γ u) · γ'(u)`. -/
theorem hasDerivAt_comp_path {F : ℂ → ℂ} {gam : ℝ → ℂ} {d g' : ℂ} {u : ℝ}
    (hF : HasDerivAt F d (gam u)) (hg : HasDerivAt gam g' u) :
    HasDerivAt (fun s => F (gam s)) (d * g') u := by
  simpa [mul_comm] using hF.comp u hg

/-- ORACLE: spectral-theory/CPathFTC.v : Cderiv_path_Re. Over mathlib (`HasDerivAt`). -/
theorem Cderiv_path_Re (F : ℂ → ℂ) (gam gam' : ℝ → ℂ) (u : ℝ) (d : ℂ)
    (hF : HasDerivAt F d (gam u))
    (hR : HasDerivAt (fun s => (gam s).re) (gam' u).re u)
    (hI : HasDerivAt (fun s => (gam s).im) (gam' u).im u) :
    HasDerivAt (fun s => (F (gam s)).re) (d * gam' u).re u :=
  ((hasDerivAt_iff_re_im _ _ u).1
    (hasDerivAt_comp_path hF ((hasDerivAt_iff_re_im gam (gam' u) u).2 ⟨hR, hI⟩))).1

/-- ORACLE: spectral-theory/CPathFTC.v : Cderiv_path_Im. Over mathlib (`HasDerivAt`). -/
theorem Cderiv_path_Im (F : ℂ → ℂ) (gam gam' : ℝ → ℂ) (u : ℝ) (d : ℂ)
    (hF : HasDerivAt F d (gam u))
    (hR : HasDerivAt (fun s => (gam s).re) (gam' u).re u)
    (hI : HasDerivAt (fun s => (gam s).im) (gam' u).im u) :
    HasDerivAt (fun s => (F (gam s)).im) (d * gam' u).im u :=
  ((hasDerivAt_iff_re_im _ _ u).1
    (hasDerivAt_comp_path hF ((hasDerivAt_iff_re_im gam (gam' u) u).2 ⟨hR, hI⟩))).2

/-- `Cderiv_path_Re` in the literal Coq vocabulary (`is_Cderiv`, `derivable_pt_lim`). -/
theorem Cderiv_path_Re_coq (F : ℂ → ℂ) (gam gam' : ℝ → ℂ) (u : ℝ) (d : ℂ)
    (hF : Holomorphic.is_Cderiv F (gam u) d)
    (hR : derivable_pt_lim (fun s => (gam s).re) u (gam' u).re)
    (hI : derivable_pt_lim (fun s => (gam s).im) u (gam' u).im) :
    derivable_pt_lim (fun s => (F (gam s)).re) u (d * gam' u).re :=
  (derivable_pt_lim_iff _ _ _).2 (Cderiv_path_Re F gam gam' u d
    ((Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 hF)
    ((derivable_pt_lim_iff _ _ _).1 hR) ((derivable_pt_lim_iff _ _ _).1 hI))

/-- `Cderiv_path_Im` in the literal Coq vocabulary (`is_Cderiv`, `derivable_pt_lim`). -/
theorem Cderiv_path_Im_coq (F : ℂ → ℂ) (gam gam' : ℝ → ℂ) (u : ℝ) (d : ℂ)
    (hF : Holomorphic.is_Cderiv F (gam u) d)
    (hR : derivable_pt_lim (fun s => (gam s).re) u (gam' u).re)
    (hI : derivable_pt_lim (fun s => (gam s).im) u (gam' u).im) :
    derivable_pt_lim (fun s => (F (gam s)).im) u (d * gam' u).im :=
  (derivable_pt_lim_iff _ _ _).2 (Cderiv_path_Im F gam gam' u d
    ((Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 hF)
    ((derivable_pt_lim_iff _ _ _).1 hR) ((derivable_pt_lim_iff _ _ _).1 hI))

/-- The path FTC with only interval integrability of the integrand. -/
theorem pathint_FTC_of_intervalIntegrable (H f : ℂ → ℂ) (gam gam' : ℝ → ℂ) (a b : ℝ)
    (hf : IntervalIntegrable (fun u => f (gam u) * gam' u) MeasureTheory.volume a b)
    (hab : a ≤ b)
    (hH : ∀ s, a ≤ s → s ≤ b → HasDerivAt H (f (gam s)) (gam s))
    (hg : ∀ s, a ≤ s → s ≤ b → HasDerivAt gam (gam' s) s) :
    ∫ u in a..b, f (gam u) * gam' u = H (gam b) - H (gam a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => H (gam s))
    (fun s hs => ?_) hf
  rw [uIcc_of_le hab] at hs
  exact hasDerivAt_comp_path (hH s hs.1 hs.2) (hg s hs.1 hs.2)

/-- ORACLE: spectral-theory/CPathFTC.v : pathint_FTC.
    For `a ≤ b`, continuous `u ↦ f(γ u) γ'(u)`, `H' = f` along `γ([a,b])` and `γ' = γ̇`
    componentwise on `[a, b]`: `∫ₐᵇ f(γ u) γ'(u) du = H(γ b) - H(γ a)`. -/
theorem pathint_FTC (H f : ℂ → ℂ) (gam gam' : ℝ → ℂ)
    (hf : Continuous fun u => f (gam u) * gam' u) (a b : ℝ) (hab : a ≤ b)
    (hH : ∀ s, a ≤ s → s ≤ b → HasDerivAt H (f (gam s)) (gam s))
    (hR : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun r => (gam r).re) (gam' s).re s)
    (hI : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun r => (gam r).im) (gam' s).im s) :
    ∫ u in a..b, f (gam u) * gam' u = H (gam b) - H (gam a) :=
  pathint_FTC_of_intervalIntegrable H f gam gam' a b (hf.intervalIntegrable a b) hab hH
    fun s h1 h2 => (hasDerivAt_iff_re_im gam (gam' s) s).2 ⟨hR s h1 h2, hI s h1 h2⟩

/-- `pathint_FTC` with the Coq `pathint` (componentwise `Cintf`) on the left. -/
theorem pathint_FTC_pathint (H f : ℂ → ℂ) (gam gam' : ℝ → ℂ)
    (hf : Continuous fun u => f (gam u) * gam' u) (a b : ℝ) (hab : a ≤ b)
    (hH : ∀ s, a ≤ s → s ≤ b → HasDerivAt H (f (gam s)) (gam s))
    (hR : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun r => (gam r).re) (gam' s).re s)
    (hI : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun r => (gam r).im) (gam' s).im s) :
    pathint gam gam' f a b = H (gam b) - H (gam a) := by
  rw [pathint_eq ((Ccont_iff _).2 hf)]
  exact pathint_FTC H f gam gam' hf a b hab hH hR hI

/-- ORACLE: spectral-theory/CPathFTC.v : pathint_primitive_loop.
    A closed path (`γ a = γ b`) whose integrand has a primitive integrates to `0`. -/
theorem pathint_primitive_loop (H f : ℂ → ℂ) (gam gam' : ℝ → ℂ)
    (hf : Continuous fun u => f (gam u) * gam' u) (a b : ℝ) (hab : a ≤ b)
    (hloop : gam a = gam b)
    (hH : ∀ s, a ≤ s → s ≤ b → HasDerivAt H (f (gam s)) (gam s))
    (hR : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun r => (gam r).re) (gam' s).re s)
    (hI : ∀ s, a ≤ s → s ≤ b → HasDerivAt (fun r => (gam r).im) (gam' s).im s) :
    ∫ u in a..b, f (gam u) * gam' u = 0 := by
  rw [pathint_FTC H f gam gam' hf a b hab hH hR hI, hloop, sub_self]

/-- Non-vacuity: on the unit circle, `f = 1` has primitive `H = id`, and the loop integral
    `∫₀^{2π} arc' 1 u du` vanishes. -/
theorem pathint_primitive_loop_nonvacuous :
    ∫ u in (0 : ℝ)..2 * Real.pi, (fun _ : ℂ => (1 : ℂ)) (arc 1 u) * arc' 1 u = 0 := by
  refine pathint_primitive_loop id (fun _ => 1) (arc 1) (arc' 1) ?_ 0 (2 * Real.pi)
    (by positivity) ?_ (fun s _ _ => hasDerivAt_id _) (fun s _ _ => ?_) (fun s _ _ => ?_)
  · have := Ccont_arc' 1
    rw [← arc'_eq_deriv_circleMap] at this
    simpa using this
  · rw [arc_eq_circleMap]; exact (periodic_circleMap 0 1 0).symm.trans (by simp)
  · exact ((hasDerivAt_iff_re_im _ _ s).1 (hasDerivAt_arc 1 s)).1
  · exact ((hasDerivAt_iff_re_im _ _ s).1 (hasDerivAt_arc 1 s)).2

end TDLean.Spectral.CPathFTC
