/-
  TDLean.Spectral.CPathLift

  ORACLE: spectral-theory/CPathLift.v

  WHAT IS PROVED. All seventeen Rocq results. Along a path `γ` on `[a, b]` with `F' = Fd`
  and `F(γ u) ≠ 0`, write `Q(u) = Fd(γ u)/F(γ u) · γ'(u) = q1 + i q2` for the
  log-derivative. If real `Lg`, `ph` satisfy `Lg' = q1`, `ph' = q2` on `[a, b]` and match
  `F(γ a) = e^{Lg a}(cos ph a, sin ph a)` at the start, then
  `F(γ u) = e^{Lg u}(cos ph u, sin ph u)` for every `u ∈ [a, b]` (`path_polar_lift`): a
  continuous argument is forced by one choice at `u = a`. The proof is the Rocq one: the
  error functions `Br = (P cos ph + Qi sin ph) e^{-Lg} - 1`, `Bi = (Qi cos ph - P sin ph)
  e^{-Lg}` (with `P + i Qi = F ∘ γ`) have zero derivative on `[a, b]` (`HBr`, `HBi`), hence
  are constant (`Br_const`, `Bi_const`), and vanish at `a` (`Br_a`, `Bi_a`).

  MATHLIB IDENTIFICATIONS. `derivable_pt_lim ↔ HasDerivAt`, `is_Cderiv ↔ HasDerivAt`; Rocq's
  componentwise `HgR`, `HgI` are `HasDerivAt γ (γ' u) u` (`CPathFTC.hasDerivAt_iff_re_im`).
  `null_derivative_loc` is mathlib's `constant_of_has_deriv_right_zero`. The conclusion is
  `F(γ u) = exp (Lg u + i ph u)` (`path_polar_lift_exp`, via `CPolarPath.polar_iff_exp`), so
  `Lg + i·ph` is a continuous logarithm of `F ∘ γ` on `[a, b]`; `path_polar_lift_phase`
  composes this with `CPolarPath.pathint_phase_loc`.

  TRANSCRIPTION. Rocq's section-local `Let`s (`Qlog`, `q1`, `q2`, `P`, `Qi`, `Ee`, `Br`, `Bi`)
  are definitions taking the section data as arguments. Each lemma takes exactly the section
  hypotheses its Rocq proof uses (Rocq discards the others); the section hypothesis
  `a ≤ b` is used by none.

  FINDINGS. All true as stated, none vacuous. Axioms: the standard three.
-/
import TDLean.Spectral.CPolarPath
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Spectral.CPathLift

open Complex Set TDLean.Spectral.CPathFTC

/-- ORACLE: spectral-theory/CPathLift.v : dpl_eq. -/
theorem dpl_eq (f : ℝ → ℝ) (x l l' : ℝ) (H : HasDerivAt f l x) (E : l = l') :
    HasDerivAt f l' x := E ▸ H

section Lift

variable (F Fd : ℂ → ℂ) (gam gam' : ℝ → ℂ) (Lg ph : ℝ → ℝ) (a b : ℝ)

/-- The log-derivative along the path, `Fd(γ u)/F(γ u) · γ'(u)`. -/
noncomputable def Qlog (u : ℝ) : ℂ := Fd (gam u) * (F (gam u))⁻¹ * gam' u

noncomputable def q1 (u : ℝ) : ℝ := (Qlog F Fd gam gam' u).re
noncomputable def q2 (u : ℝ) : ℝ := (Qlog F Fd gam gam' u).im
noncomputable def P (u : ℝ) : ℝ := (F (gam u)).re
noncomputable def Qi (u : ℝ) : ℝ := (F (gam u)).im
noncomputable def Ee (u : ℝ) : ℝ := Real.exp (-Lg u)
noncomputable def Br (u : ℝ) : ℝ :=
  (P F gam u * Real.cos (ph u) + Qi F gam u * Real.sin (ph u)) * Ee Lg u - 1
noncomputable def Bi (u : ℝ) : ℝ :=
  (Qi F gam u * Real.cos (ph u) - P F gam u * Real.sin (ph u)) * Ee Lg u

/-- ORACLE: spectral-theory/CPathLift.v : logderiv_recover. -/
theorem logderiv_recover (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0) (u : ℝ) (hu : u ∈ Icc a b) :
    Fd (gam u) * gam' u = Qlog F Fd gam gam' u * F (gam u) := by
  have := Hne u hu
  rw [Qlog]; field_simp

/-- The path derivative of `F ∘ γ`, from the hypotheses. -/
theorem hasDerivAt_Fgam (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u)) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (fun s => F (gam s)) (Fd (gam u) * gam' u) u :=
  hasDerivAt_comp_path (HF u hu) (Hg u hu)

/-- ORACLE: spectral-theory/CPathLift.v : HP. -/
theorem HP (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (P F gam)
      (q1 F Fd gam gam' u * P F gam u - q2 F Fd gam gam' u * Qi F gam u) u := by
  have h := ((hasDerivAt_iff_re_im _ _ u).1 (hasDerivAt_Fgam F Fd gam gam' a b Hg HF u hu)).1
  rw [logderiv_recover F Fd gam gam' a b Hne u hu] at h
  simpa [P, Qi, q1, q2] using h

/-- ORACLE: spectral-theory/CPathLift.v : HQi. -/
theorem HQi (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (Qi F gam)
      (q1 F Fd gam gam' u * Qi F gam u + q2 F Fd gam gam' u * P F gam u) u := by
  have h := ((hasDerivAt_iff_re_im _ _ u).1 (hasDerivAt_Fgam F Fd gam gam' a b Hg HF u hu)).2
  rw [logderiv_recover F Fd gam gam' a b Hne u hu] at h
  simpa [P, Qi, q1, q2] using h

/-- ORACLE: spectral-theory/CPathLift.v : HEe. -/
theorem HEe (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u) (u : ℝ)
    (hu : u ∈ Icc a b) :
    HasDerivAt (Ee Lg) (Real.exp (-Lg u) * -q1 F Fd gam gam' u) u :=
  (HLd u hu).neg.exp

/-- ORACLE: spectral-theory/CPathLift.v : Hcosph. -/
theorem Hcosph (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ)
    (hu : u ∈ Icc a b) :
    HasDerivAt (fun s => Real.cos (ph s)) (-Real.sin (ph u) * q2 F Fd gam gam' u) u := by
  simpa using (Hpd u hu).cos

/-- ORACLE: spectral-theory/CPathLift.v : Hsinph. -/
theorem Hsinph (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ)
    (hu : u ∈ Icc a b) :
    HasDerivAt (fun s => Real.sin (ph s)) (Real.cos (ph u) * q2 F Fd gam gam' u) u :=
  (Hpd u hu).sin

/-- ORACLE: spectral-theory/CPathLift.v : HS. -/
theorem HS (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (fun s => P F gam s * Real.cos (ph s) + Qi F gam s * Real.sin (ph s))
      ((q1 F Fd gam gam' u * P F gam u - q2 F Fd gam gam' u * Qi F gam u) * Real.cos (ph u)
        + P F gam u * (-Real.sin (ph u) * q2 F Fd gam gam' u)
        + ((q1 F Fd gam gam' u * Qi F gam u + q2 F Fd gam gam' u * P F gam u)
            * Real.sin (ph u) + Qi F gam u * (Real.cos (ph u) * q2 F Fd gam gam' u))) u :=
  ((HP F Fd gam gam' a b Hg HF Hne u hu).mul (Hcosph F Fd gam gam' ph a b Hpd u hu)).add
    ((HQi F Fd gam gam' a b Hg HF Hne u hu).mul (Hsinph F Fd gam gam' ph a b Hpd u hu))

/-- ORACLE: spectral-theory/CPathLift.v : HT. -/
theorem HT (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (fun s => Qi F gam s * Real.cos (ph s) - P F gam s * Real.sin (ph s))
      ((q1 F Fd gam gam' u * Qi F gam u + q2 F Fd gam gam' u * P F gam u) * Real.cos (ph u)
        + Qi F gam u * (-Real.sin (ph u) * q2 F Fd gam gam' u)
        - ((q1 F Fd gam gam' u * P F gam u - q2 F Fd gam gam' u * Qi F gam u)
            * Real.sin (ph u) + P F gam u * (Real.cos (ph u) * q2 F Fd gam gam' u))) u :=
  ((HQi F Fd gam gam' a b Hg HF Hne u hu).mul (Hcosph F Fd gam gam' ph a b Hpd u hu)).sub
    ((HP F Fd gam gam' a b Hg HF Hne u hu).mul (Hsinph F Fd gam gam' ph a b Hpd u hu))

/-- ORACLE: spectral-theory/CPathLift.v : HBr. `Br' = 0` on `[a, b]`. -/
theorem HBr (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (Br F gam Lg ph) 0 u := by
  have h := ((HS F Fd gam gam' ph a b Hg HF Hne Hpd u hu).mul
    (HEe F Fd gam gam' Lg a b HLd u hu)).sub_const 1
  refine dpl_eq _ _ _ _ h ?_
  simp only [Ee]; ring

/-- ORACLE: spectral-theory/CPathLift.v : HBi. `Bi' = 0` on `[a, b]`. -/
theorem HBi (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (Bi F gam Lg ph) 0 u := by
  have h := (HT F Fd gam gam' ph a b Hg HF Hne Hpd u hu).mul
    (HEe F Fd gam gam' Lg a b HLd u hu)
  refine dpl_eq _ _ _ _ h ?_
  simp only [Ee]; ring

/-- ORACLE: spectral-theory/CPathLift.v : exp_cancel. -/
theorem exp_cancel (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- A function with zero derivative at every point of `[a, b]` is constant there
    (Rocq `null_derivative_loc`; mathlib `constant_of_has_deriv_right_zero`). -/
theorem const_of_deriv_zero (f : ℝ → ℝ) (hf : ∀ u ∈ Icc a b, HasDerivAt f 0 u) :
    ∀ u ∈ Icc a b, f u = f a :=
  constant_of_has_deriv_right_zero
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)

/-- ORACLE: spectral-theory/CPathLift.v : Br_const. -/
theorem Br_const (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ) (hu : u ∈ Icc a b) :
    Br F gam Lg ph u = Br F gam Lg ph a :=
  const_of_deriv_zero a b _ (HBr F Fd gam gam' Lg ph a b Hg HF Hne HLd Hpd) u hu

/-- ORACLE: spectral-theory/CPathLift.v : Bi_const. -/
theorem Bi_const (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u) (u : ℝ) (hu : u ∈ Icc a b) :
    Bi F gam Lg ph u = Bi F gam Lg ph a :=
  const_of_deriv_zero a b _ (HBi F Fd gam gam' Lg ph a b Hg HF Hne HLd Hpd) u hu

/-- ORACLE: spectral-theory/CPathLift.v : Br_a. -/
theorem Br_a (HstartR : P F gam a = Real.exp (Lg a) * Real.cos (ph a))
    (HstartI : Qi F gam a = Real.exp (Lg a) * Real.sin (ph a)) : Br F gam Lg ph a = 0 := by
  rw [Br, Ee, HstartR, HstartI]
  have h1 := Real.sin_sq_add_cos_sq (ph a)
  have h2 := exp_cancel (Lg a)
  linear_combination (Real.exp (Lg a) * Real.exp (-Lg a)) * h1 + h2

/-- ORACLE: spectral-theory/CPathLift.v : Bi_a. -/
theorem Bi_a (HstartR : P F gam a = Real.exp (Lg a) * Real.cos (ph a))
    (HstartI : Qi F gam a = Real.exp (Lg a) * Real.sin (ph a)) : Bi F gam Lg ph a = 0 := by
  rw [Bi, HstartR, HstartI]; ring

/-- ORACLE: spectral-theory/CPathLift.v : path_polar_lift.
    The continuous argument is forced: `F(γ u) = e^{Lg u}(cos ph u, sin ph u)` on `[a, b]`. -/
theorem path_polar_lift (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u)
    (HstartR : P F gam a = Real.exp (Lg a) * Real.cos (ph a))
    (HstartI : Qi F gam a = Real.exp (Lg a) * Real.sin (ph a)) (u : ℝ) (hu : u ∈ Icc a b) :
    (F (gam u)).re = Real.exp (Lg u) * Real.cos (ph u)
    ∧ (F (gam u)).im = Real.exp (Lg u) * Real.sin (ph u) := by
  have E1 := Br_const F Fd gam gam' Lg ph a b Hg HF Hne HLd Hpd u hu
  have E2 := Bi_const F Fd gam gam' Lg ph a b Hg HF Hne HLd Hpd u hu
  rw [Br_a F gam Lg ph a HstartR HstartI] at E1
  rw [Bi_a F gam Lg ph a HstartR HstartI] at E2
  simp only [Br, Bi, Ee] at E1 E2
  have hc := exp_cancel (Lg u)
  have hsc := Real.sin_sq_add_cos_sq (ph u)
  set p := P F gam u
  set q := Qi F gam u
  set c := Real.cos (ph u)
  set s := Real.sin (ph u)
  set e := Real.exp (Lg u)
  set e' := Real.exp (-Lg u)
  -- `S = e`, `T = 0` after multiplying by `e`
  have HS2 : p * c + q * s = e := by linear_combination e * E1 - (p * c + q * s) * hc
  have HT2 : q * c - p * s = 0 := by linear_combination e * E2 - (q * c - p * s) * hc
  change p = e * c ∧ q = e * s
  constructor
  · linear_combination c * HS2 - s * HT2 - p * hsc
  · linear_combination s * HS2 + c * HT2 - q * hsc

/-- `path_polar_lift` as a continuous logarithm: `F(γ u) = exp (Lg u + i ph u)` on `[a, b]`. -/
theorem path_polar_lift_exp (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
    (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
    (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u)
    (Hstart : F (gam a) = Complex.exp ((Lg a : ℂ) + (ph a : ℂ) * I)) (u : ℝ)
    (hu : u ∈ Icc a b) : F (gam u) = Complex.exp ((Lg u : ℂ) + (ph u : ℂ) * I) := by
  have h0 := (CPolarPath.polar_iff_exp _ _ _).2 Hstart
  exact (CPolarPath.polar_iff_exp _ _ _).1
    (path_polar_lift F Fd gam gam' Lg ph a b Hg HF Hne HLd Hpd h0.1 h0.2 u hu)

/-- With the lift in hand the log-derivative integral is the phase change:
    `∫ₐᵇ Fd(γ)/F(γ) · γ' = (Lg b - Lg a) + i (ph b - ph a)` (`CPolarPath.pathint_phase_loc`;
    the integrand is `q1 + i q2` by definition). -/
theorem path_polar_lift_phase (Hab : a ≤ b)
    (HLd : ∀ u ∈ Icc a b, HasDerivAt Lg (q1 F Fd gam gam' u) u)
    (Hpd : ∀ u ∈ Icc a b, HasDerivAt ph (q2 F Fd gam gam' u) u)
    (Hf : Continuous fun u => Fd (gam u) * (F (gam u))⁻¹ * gam' u) :
    CPathIntegral.pathint gam gam' (fun z => Fd z * (F z)⁻¹) a b
      = ⟨Lg b - Lg a, ph b - ph a⟩ :=
  CPolarPath.pathint_phase_loc F Fd gam gam' Lg ph (q1 F Fd gam gam') (q2 F Fd gam gam') a b
    Hab (fun u h1 h2 => HLd u ⟨h1, h2⟩) (fun u h1 h2 => Hpd u ⟨h1, h2⟩)
    (fun _ _ _ => Complex.ext rfl rfl) Hf

end Lift

end TDLean.Spectral.CPathLift
