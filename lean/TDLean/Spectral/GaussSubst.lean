/-
  TDLean.Spectral.GaussSubst

  ORACLE: spectral-theory/GaussSubst.v

  WHAT IS PROVED. The substitution `x = √n · sin θ` in the lower Gaussian flank:
  `gauss_lower_subst : ∫₀^√n (1 − x²/n)ⁿ dx = ∫₀^{π/2} √n · cos^{2n+1} θ dθ` for `n > 0`,
  with the toolkit `scaled_sin` (`θ ↦ c sin θ`, derivative `c cos θ`: `scaled_sin_deriv`,
  `scaled_sin_der`), continuity lemmas (`cont_scal_cos`, `cont_pow`, `cont_id`,
  `cont_gaussp`) and `c_sqr : (√n)² = n`.

  IDENTIFICATIONS WITH MATHLIB. `derivable_pt_lim` is `HasDerivAt`
  (`CoqReals.derivable_pt_lim_iff`), `continuity` is `Continuous`; Coq `RiemannInt` over
  `[a,b]` is `∫ x in a..b` for every integrability witness (`RiemannInt.RiemannInt_eq`), so
  the witnesses `prX`, `prC` are dropped. The Coq `C1_fun` `scaled_sin c` is the pair
  `(c sin, c cos)` in the signature of `ContinuousCoV.cov_continuous`
  (= `intervalIntegral.integral_comp_mul_deriv''`), which the proof uses as in Rocq.

  FINDINGS. All 9 Rocq results are true and ported with the same statements. The hypothesis
  `0 < n` of `gauss_lower_subst` is unnecessary: at `n = 0` both sides are `0`
  (`gauss_lower_subst_all`). Axioms: L1.
-/
import TDLean.Spectral.ContinuousCoV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TDLean.Spectral.GaussSubst

open Real TDLean.Spectral.ContinuousCoV

/-- ORACLE: spectral-theory/GaussSubst.v : scaled_sin_deriv. -/
theorem scaled_sin_deriv (c x : ℝ) : HasDerivAt (fun t => c * sin t) (c * cos x) x :=
  (hasDerivAt_sin x).const_mul c

/-- ORACLE: spectral-theory/GaussSubst.v : cont_scal_cos. -/
theorem cont_scal_cos (c : ℝ) : Continuous fun t => c * cos t := by fun_prop

/-- ORACLE (definition): spectral-theory/GaussSubst.v : scaled_sin. `θ ↦ c sin θ`. -/
noncomputable def scaled_sin (c : ℝ) : ℝ → ℝ := fun t => c * sin t

/-- ORACLE: spectral-theory/GaussSubst.v : scaled_sin_val. -/
theorem scaled_sin_val (c t : ℝ) : scaled_sin c t = c * sin t := rfl

/-- ORACLE: spectral-theory/GaussSubst.v : scaled_sin_der.
(Rocq: `derive (scaled_sin c) (diff0 _) t`; here `deriv`.) -/
theorem scaled_sin_der (c t : ℝ) : deriv (scaled_sin c) t = c * cos t :=
  (scaled_sin_deriv c t).deriv

/-- ORACLE: spectral-theory/GaussSubst.v : cont_pow. -/
theorem cont_pow (h : ℝ → ℝ) (k : ℕ) (hh : Continuous h) : Continuous fun x => h x ^ k :=
  hh.pow k

/-- ORACLE: spectral-theory/GaussSubst.v : cont_id. -/
theorem cont_id : Continuous fun x : ℝ => x := continuous_id

/-- ORACLE: spectral-theory/GaussSubst.v : cont_gaussp. -/
theorem cont_gaussp (n : ℕ) : Continuous fun x : ℝ => (1 - x ^ 2 / n) ^ n := by fun_prop

/-- ORACLE: spectral-theory/GaussSubst.v : c_sqr. -/
theorem c_sqr (n : ℕ) (hn : 0 ≤ (n : ℝ)) : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn

/-- ORACLE: spectral-theory/GaussSubst.v : gauss_lower_subst.
`∫₀^√n (1 − x²/n)ⁿ dx = ∫₀^{π/2} √n cos^{2n+1} θ dθ` for `n > 0`. -/
theorem gauss_lower_subst (n : ℕ) (hn : 0 < (n : ℝ)) :
    ∫ x in (0 : ℝ)..Real.sqrt n, (1 - x ^ 2 / n) ^ n =
      ∫ t in (0 : ℝ)..π / 2, Real.sqrt n * cos t ^ (2 * n + 1) := by
  set c := Real.sqrt (n : ℝ)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = n := c_sqr n hn.le
  have hab : (0 : ℝ) ≤ π / 2 := by positivity
  have hcov := cov_continuous (scaled_sin c) (fun t => c * cos t) (scaled_sin_deriv c)
    (cont_scal_cos c) (fun x : ℝ => (1 - x ^ 2 / n) ^ n) 0 (π / 2) hab
    (fun t ht0 ht1 => by
      simp only [scaled_sin, sin_zero, sin_pi_div_two, mul_zero, mul_one]
      refine ⟨mul_nonneg hc0 (sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])), ?_⟩
      exact mul_le_of_le_one_right hc0 (sin_le_one t))
    (fun u _ _ => (cont_gaussp n).continuousAt)
  simp only [scaled_sin, sin_zero, sin_pi_div_two, mul_zero, mul_one] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hbase : 1 - (c * sin t) ^ 2 / n = cos t ^ 2 := by
    rw [mul_pow, hc2, mul_div_cancel_left₀ _ hn.ne']
    linarith [sin_sq_add_cos_sq t]
  simp only [hbase, ← pow_mul]
  ring

/-- `gauss_lower_subst` without the hypothesis `0 < n` (at `n = 0` both sides vanish). -/
theorem gauss_lower_subst_all (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.sqrt n, (1 - x ^ 2 / n) ^ n =
      ∫ t in (0 : ℝ)..π / 2, Real.sqrt n * cos t ^ (2 * n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact gauss_lower_subst n (by exact_mod_cast h)

end TDLean.Spectral.GaussSubst
