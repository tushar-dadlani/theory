/-
  TDLean.Spectral.GaussWallis

  ORACLE: spectral-theory/GaussWallis.v

  WHAT IS PROVED. The reflection `x ↦ c − x` and its two uses:
  * `reflect_integral`: `∫_0^c h(x) dx = ∫_0^c h(c − x) dx` (Rocq: `h` continuous, `c ≥ 0`);
  * `cont_cos_pow`: `x ↦ cos^m x` is continuous;
  * `cos_pow_int`: `∫_0^{π/2} cos^m = W_m` (`WallisIntegral.Wallis`, the sine integral);
  * `gauss_lower_wallis`: `∫_0^{√n} (1 − x²/n)ⁿ dx = √n · W_{2n+1}` for `n > 0`.
  All 4 results ported.

  MATHLIB IDENTIFICATIONS. `reflect_integral` is `intervalIntegral.integral_comp_sub_left`
  (`∫_a^b f(d − x) = ∫_{d−b}^{d−a} f`). Rocq's `RiemannInt` is `∫ x in a..b` for every witness
  (`RiemannInt.RiemannInt_eq`); `_coq` versions keep the witnesses. `gauss_lower_wallis`
  composes `GaussSubst.gauss_lower_subst_all` with `cos_pow_int`.

  FINDINGS. All true. Hypotheses that are not needed: `reflect_integral` holds for every
  `h` and every `c` (no continuity, no sign: `reflect_integral_all`); `gauss_lower_wallis`
  holds at `n = 0` too, both sides being `0` (`gauss_lower_wallis_all`). Axioms: L1.
-/
import TDLean.Spectral.WallisIntegral
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.RiemannInt

namespace TDLean.Spectral.GaussWallis

open Real TDLean.Spectral.CoqReals TDLean.Spectral.WallisIntegral

/-- The reflection with no hypotheses on `h` or `c`. -/
theorem reflect_integral_all (h : ℝ → ℝ) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, h x = ∫ x in (0 : ℝ)..c, h (c - x) := by
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- ORACLE: spectral-theory/GaussWallis.v : reflect_integral.
`∫_0^c h = ∫_0^c h(c − ·)` (the hypotheses are unused, see `reflect_integral_all`). -/
theorem reflect_integral (h : ℝ → ℝ) (c : ℝ) (_hc : 0 ≤ c)
    (_hcont : ∀ u, 0 ≤ u ∧ u ≤ c → ContinuousAt h u) :
    ∫ x in (0 : ℝ)..c, h x = ∫ x in (0 : ℝ)..c, h (c - x) :=
  reflect_integral_all h c

/-- `reflect_integral` for every pair of Rocq witnesses, as in Rocq. -/
theorem reflect_integral_coq (h : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcont : ∀ u, 0 ≤ u ∧ u ≤ c → continuity_pt h u)
    (pr1 : RiemannInt.Riemann_integrable h 0 c)
    (pr2 : RiemannInt.Riemann_integrable (fun x => h (c - x)) 0 c) :
    RiemannInt.RiemannInt pr1 = RiemannInt.RiemannInt pr2 := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact reflect_integral h c hc fun u hu => (continuity_pt_iff h u).1 (hcont u hu)

/-- ORACLE: spectral-theory/GaussWallis.v : cont_cos_pow. -/
theorem cont_cos_pow (m : ℕ) : Continuous fun x => Real.cos x ^ m := by fun_prop

/-- ORACLE: spectral-theory/GaussWallis.v : cos_pow_int. `∫_0^{π/2} cos^m = W_m`. -/
theorem cos_pow_int (m : ℕ) : ∫ x in (0 : ℝ)..π / 2, Real.cos x ^ m = Wallis m := by
  rw [reflect_integral_all, Wallis]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [sin_pow, Real.cos_pi_div_two_sub]

/-- `cos_pow_int` for every Rocq witness. -/
theorem cos_pow_int_coq (m : ℕ)
    (prCos : RiemannInt.Riemann_integrable (fun x => Real.cos x ^ m) 0 (π / 2)) :
    RiemannInt.RiemannInt prCos = Wallis m := by
  rw [RiemannInt.RiemannInt_eq]; exact cos_pow_int m

/-- `gauss_lower_wallis` for every `n`, including `n = 0`. -/
theorem gauss_lower_wallis_all (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.sqrt n, (1 - x ^ 2 / n) ^ n = Real.sqrt n * Wallis (2 * n + 1) := by
  rw [GaussSubst.gauss_lower_subst_all, intervalIntegral.integral_const_mul, cos_pow_int]

/-- ORACLE: spectral-theory/GaussWallis.v : gauss_lower_wallis.
`∫_0^{√n} (1 − x²/n)ⁿ dx = √n · W_{2n+1}` (`0 < n` unused, see `gauss_lower_wallis_all`). -/
theorem gauss_lower_wallis (n : ℕ) (_hn : 0 < (n : ℝ)) :
    ∫ x in (0 : ℝ)..Real.sqrt n, (1 - x ^ 2 / n) ^ n = Real.sqrt n * Wallis (2 * n + 1) :=
  gauss_lower_wallis_all n

/-- `gauss_lower_wallis` for every Rocq witness, as in Rocq. -/
theorem gauss_lower_wallis_coq (n : ℕ) (hn : 0 < (n : ℝ))
    (prX : RiemannInt.Riemann_integrable (fun x => (1 - x ^ 2 / n) ^ n) 0 (Real.sqrt n)) :
    RiemannInt.RiemannInt prX = Real.sqrt n * Wallis (2 * n + 1) := by
  rw [RiemannInt.RiemannInt_eq]; exact gauss_lower_wallis n hn

end TDLean.Spectral.GaussWallis
