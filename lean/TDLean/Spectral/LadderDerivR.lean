/-
  TDLean.Spectral.LadderDerivR

  ORACLE: spectral-theory/LadderDerivR.v

  What the Rocq file proves (classical Rocq reals, `derivable_pt_lim` = two-sided
  derivative at a point, ported as `HasDerivAt`):
  * `Zinf_deriv`: for `x ≠ 1`, `d/dx (1/(1-x)) = 1/(1-x)^2`;
  * `number_operator`: the identity `x * (1/(1-x)^2) = x/(1-x)^2` (for all `x`);
  * `fugacity p s := exp (-s * ln p)` and `fugacity_deriv`:
    `d/ds fugacity p s = -ln p * fugacity p s` (for all `p`, `s`);
  * `euler_factor_energy_deriv`: if `fugacity p s ≠ 1`, then
    `d/ds (1/(1 - fugacity p s)) = -ln p * (fugacity p s / (1 - fugacity p s)^2)`;
  * `ladder_deriv`: the conjunction of the four.

  mathlib identifications.
  * `derivable_pt_lim f x l` ↦ `HasDerivAt f l x`; `Zinf_deriv_deriv` restates it via
    `deriv`.
  * `fugacity_eq_rpow : 0 < p → fugacity p s = p ^ (-s)` (`Real.rpow`).

  Findings.
  * `number_operator` is a field identity `x * (1/a) = x / a` (proved by `ring`); it holds
    for every `x`, including `x = 1`, and says nothing about derivatives. The intended
    content — the number operator `x d/dx` applied to `Z(x) = 1/(1-x)` is `x/(1-x)^2` — is
    proved honestly as `number_operator_deriv : x ≠ 1 → x * deriv Z x = x/(1-x)^2`.
  * Transcription of `ln`: Rocq's `ln` is `0` on `x ≤ 0`, mathlib's `Real.log x` is
    `log |x|`, so `fugacity p s` differs between the two developments for `p < 0`. The
    theorems are uniform in `ln p` and hold in both readings; the physical reading
    `fugacity p s = p^{-s}` needs `0 < p` (`fugacity_eq_rpow`).
  * Rocq's `Print Assumptions ladder_deriv` lists the classical `Reals` axioms; the Lean
    results report `[propext, Classical.choice, Quot.sound]` (tier L1).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace TDLean.Spectral.LadderDerivR

open Real

/-! ## 1. `d/dx` of the partition-function limit `Z(x) = 1/(1-x)` -/

/-- ORACLE: spectral-theory/LadderDerivR.v : Zinf_deriv. -/
theorem Zinf_deriv (x : ℝ) (hx : x ≠ 1) :
    HasDerivAt (fun y => 1 / (1 - y)) (1 / (1 - x) ^ 2) x := by
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hg : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h := (hasDerivAt_const x (1 : ℝ)).div hg hne
  convert h using 1
  field_simp
  ring

/-- `Zinf_deriv` through `deriv`. -/
theorem Zinf_deriv_deriv (x : ℝ) (hx : x ≠ 1) :
    deriv (fun y : ℝ => 1 / (1 - y)) x = 1 / (1 - x) ^ 2 :=
  (Zinf_deriv x hx).deriv

/-- ORACLE: spectral-theory/LadderDerivR.v : number_operator. A field identity, true for
  every `x`; see `number_operator_deriv` for the derivative statement it stands for. -/
theorem number_operator (x : ℝ) : x * (1 / (1 - x) ^ 2) = x / (1 - x) ^ 2 := by ring

/-- The honest number-operator statement: `x · Z'(x) = x/(1-x)^2` for `x ≠ 1`. -/
theorem number_operator_deriv (x : ℝ) (hx : x ≠ 1) :
    x * deriv (fun y : ℝ => 1 / (1 - y)) x = x / (1 - x) ^ 2 := by
  rw [Zinf_deriv_deriv x hx, number_operator]

/-! ## 2. The energy: differentiating the fugacity brings down `log p` -/

/-- ORACLE: spectral-theory/LadderDerivR.v : fugacity. `exp (-s ln p)`. -/
noncomputable def fugacity (p s : ℝ) : ℝ := Real.exp (-s * Real.log p)

/-- For `0 < p`, `fugacity p s = p ^ (-s)`. -/
theorem fugacity_eq_rpow (p s : ℝ) (hp : 0 < p) : fugacity p s = p ^ (-s) := by
  rw [fugacity, Real.rpow_def_of_pos hp, mul_comm]

/-- ORACLE: spectral-theory/LadderDerivR.v : fugacity_deriv. -/
theorem fugacity_deriv (p s : ℝ) :
    HasDerivAt (fun s => fugacity p s) (-Real.log p * fugacity p s) s := by
  have hg : HasDerivAt (fun s : ℝ => -s * Real.log p) (-Real.log p) s := by
    simpa using ((hasDerivAt_id s).neg).mul_const (Real.log p)
  have h := hg.exp
  unfold fugacity
  convert h using 1
  ring

/-- ORACLE: spectral-theory/LadderDerivR.v : euler_factor_energy_deriv. -/
theorem euler_factor_energy_deriv (p s : ℝ) (hfug : fugacity p s ≠ 1) :
    HasDerivAt (fun s => 1 / (1 - fugacity p s))
      (-Real.log p * (fugacity p s / (1 - fugacity p s) ^ 2)) s := by
  have h := (Zinf_deriv (fugacity p s) hfug).comp s (fugacity_deriv p s)
  convert h using 1
  ring

/-- ORACLE: spectral-theory/LadderDerivR.v : ladder_deriv. -/
theorem ladder_deriv :
    (∀ x : ℝ, x ≠ 1 → HasDerivAt (fun y => 1 / (1 - y)) (1 / (1 - x) ^ 2) x)
    ∧ (∀ x : ℝ, x * (1 / (1 - x) ^ 2) = x / (1 - x) ^ 2)
    ∧ (∀ p s : ℝ, HasDerivAt (fun s => fugacity p s) (-Real.log p * fugacity p s) s)
    ∧ (∀ p s : ℝ, fugacity p s ≠ 1 →
        HasDerivAt (fun s => 1 / (1 - fugacity p s))
          (-Real.log p * (fugacity p s / (1 - fugacity p s) ^ 2)) s) :=
  ⟨Zinf_deriv, number_operator, fugacity_deriv, euler_factor_energy_deriv⟩

/-- Non-vacuity of `euler_factor_energy_deriv`: its hypothesis holds at `p = 2`, `s = 1`
  (`fugacity 2 1 = 1/2`). -/
theorem euler_factor_energy_deriv_nonvacuous : fugacity 2 1 ≠ 1 := by
  rw [fugacity_eq_rpow 2 1 two_pos, Real.rpow_neg_one]
  norm_num

end TDLean.Spectral.LadderDerivR
