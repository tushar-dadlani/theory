/-
  TDLean.Spectral.CLogDerivList

  ORACLE: spectral-theory/CLogDerivList.v

  What the Rocq file proves. The logarithmic derivative of `F = prodfac l · G`, where
  `prodfac l z = ∏_{w ∈ l} (z − w)` (`JensenMultiZero.prodfac`) and
  `lsum l z = Σ_{w ∈ l} 1/(z − w)`: away from the points of `l` and off the zeros of `G`,
  `F'/F = lsum l + G'/G` (`logderiv_split`). Helpers: `prodfac l z ≠ 0` off `l`
  (`prodfac_ne0`), the product rule in log-derivative form (`mul_logderiv`),
  `(prodfac l)' = lsum l · prodfac l` off `l` (`prodfac_logderiv`), and the product with `G`
  (`prodG_logderiv`). The list may repeat: a point of multiplicity `m` contributes `m/(z − w)`.

  Transcription. `is_Cderiv F z d` is `HasDerivAt F d z`; `In w l` is `w ∈ l`.

  mathlib identifications (beyond Rocq). `lsum l z = (l.map fun w => (z − w)⁻¹).sum`
  (`lsum_eq_sum`); with mathlib's `logDeriv f z = deriv f z / f z`,
  `logDeriv (prodfac l · G) z = lsum l z + logDeriv G z` (`logDeriv_prodfac_mul`) and
  `logDeriv (prodfac l) z = lsum l z` (`logDeriv_prodfac`).

  Findings. All true as stated, none vacuous. In `logderiv_split` the hypothesis
  `is_Cderiv F z dF` only names `dF`: a derivative of `F` at `z` exists by the other
  hypotheses (`prodG_logderiv`), and `dF` is then forced by uniqueness.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.CDerivUnique
import TDLean.Spectral.CHoloCalculus
import Mathlib.Analysis.Calculus.LogDeriv

namespace TDLean.Spectral.CLogDerivList

open TDLean.Spectral.JensenMultiZero (prodfac prodfac_eq_prod)

/-- ORACLE: spectral-theory/CLogDerivList.v : lsum. `Σ_{w ∈ l} 1/(z − w)`, by recursion. -/
noncomputable def lsum : List ℂ → ℂ → ℂ
  | [], _ => 0
  | w :: l, z => (z - w)⁻¹ + lsum l z

/-- `lsum l z = Σ_{w ∈ l} (z − w)⁻¹` as a list sum. -/
theorem lsum_eq_sum (l : List ℂ) (z : ℂ) : lsum l z = (l.map fun w => (z - w)⁻¹).sum := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [lsum, ih, List.map_cons, List.sum_cons]

/-- ORACLE: spectral-theory/CLogDerivList.v : prodfac_ne0. -/
theorem prodfac_ne0 (l : List ℂ) (z : ℂ) (Hne : ∀ w ∈ l, z ≠ w) : prodfac l z ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons w l ih =>
    exact mul_ne_zero (sub_ne_zero.2 (Hne w List.mem_cons_self))
      (ih fun v hv => Hne v (List.mem_cons_of_mem _ hv))

/-- ORACLE: spectral-theory/CLogDerivList.v : mul_logderiv.
The product rule in log-derivative form. -/
theorem mul_logderiv (f g : ℂ → ℂ) (z a b : ℂ) (Hf : HasDerivAt f (a * f z) z)
    (Hg : HasDerivAt g (b * g z) z) :
    HasDerivAt (fun w => f w * g w) ((a + b) * (f z * g z)) z := by
  convert Hf.mul Hg using 1; ring

/-- ORACLE: spectral-theory/CLogDerivList.v : prodfac_logderiv.
`(prodfac l)' = lsum l · prodfac l` off the points of `l`. -/
theorem prodfac_logderiv (l : List ℂ) (z : ℂ) (Hne : ∀ w ∈ l, z ≠ w) :
    HasDerivAt (prodfac l) (lsum l z * prodfac l z) z := by
  induction l with
  | nil =>
    simpa [prodfac, lsum] using hasDerivAt_const z (1 : ℂ)
  | cons w l ih =>
    have hw : z - w ≠ 0 := sub_ne_zero.2 (Hne w List.mem_cons_self)
    have hlin : HasDerivAt (fun u => u - w) ((z - w)⁻¹ * (z - w)) z := by
      rw [inv_mul_cancel₀ hw]; exact (hasDerivAt_id z).sub_const w
    have := mul_logderiv (fun u => u - w) (prodfac l) z _ _ hlin
      (ih fun v hv => Hne v (List.mem_cons_of_mem _ hv))
    exact this

/-- ORACLE: spectral-theory/CLogDerivList.v : prodG_logderiv. -/
theorem prodG_logderiv (G : ℂ → ℂ) (l : List ℂ) (z dG : ℂ) (Hne : ∀ w ∈ l, z ≠ w)
    (HG : G z ≠ 0) (HdG : HasDerivAt G dG z) :
    HasDerivAt (fun u => prodfac l u * G u) ((lsum l z + dG * (G z)⁻¹) * (prodfac l z * G z))
      z := by
  refine mul_logderiv _ _ z _ _ (prodfac_logderiv l z Hne) ?_
  rwa [mul_assoc, inv_mul_cancel₀ HG, mul_one]

/-- ORACLE: spectral-theory/CLogDerivList.v : logderiv_split.
`F'/F = Σ_{w ∈ l} 1/(z − w) + G'/G` for `F = prodfac l · G`, off `l` and the zeros of `G`. -/
theorem logderiv_split (F G : ℂ → ℂ) (l : List ℂ) (z dF dG : ℂ)
    (Heq : ∀ u, F u = prodfac l u * G u) (Hne : ∀ w ∈ l, z ≠ w) (HG : G z ≠ 0)
    (HdF : HasDerivAt F dF z) (HdG : HasDerivAt G dG z) :
    dF * (F z)⁻¹ = lsum l z + dG * (G z)⁻¹ := by
  have Hpf := prodfac_ne0 l z Hne
  have hF : F = fun u => prodfac l u * G u := funext Heq
  subst hF
  have Huniq := HdF.unique (prodG_logderiv G l z dG Hne HG HdG)
  rw [Huniq]; field_simp

/-! ## mathlib's `logDeriv` -/

/-- `logDeriv (prodfac l) z = Σ_{w ∈ l} 1/(z − w)` off the points of `l`. -/
theorem logDeriv_prodfac (l : List ℂ) (z : ℂ) (Hne : ∀ w ∈ l, z ≠ w) :
    logDeriv (prodfac l) z = lsum l z := by
  rw [logDeriv_apply, (prodfac_logderiv l z Hne).deriv,
    mul_div_assoc, div_self (prodfac_ne0 l z Hne), mul_one]

/-- `logDeriv (prodfac l · G) z = Σ_{w ∈ l} 1/(z − w) + logDeriv G z`, off `l`, for `G`
differentiable at `z` with `G z ≠ 0`. -/
theorem logDeriv_prodfac_mul (G : ℂ → ℂ) (l : List ℂ) (z : ℂ) (Hne : ∀ w ∈ l, z ≠ w)
    (HG : G z ≠ 0) (hd : DifferentiableAt ℂ G z) :
    logDeriv (fun u => prodfac l u * G u) z = lsum l z + logDeriv G z := by
  rw [logDeriv_apply, (prodG_logderiv G l z _ Hne HG hd.hasDerivAt).deriv, logDeriv_apply,
    mul_div_assoc, div_self (mul_ne_zero (prodfac_ne0 l z Hne) HG), mul_one, div_eq_mul_inv]

end TDLean.Spectral.CLogDerivList
