import TDLean.Millennium.BSDLOne
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# BSD-3: `∫₀^∞ φ = 2∫₁^∞ φ = 2S/α` (classical, generic in `φ`)

For any `φ` integrable on `(0, ∞)` with `φ(1/x) = x² φ(x)` (`integral_split_feq`), and any
`φ(t) = Σ tc(a,c) e^{−α(a²+4c²)t}` (`integral_Ioi_one_lattice`): `∫₁^∞ φ = S/α`, with `S` the
certified series of `BSDLOne`. Combined with the theta function's transformation law this is
`Λ(1) = 2S/α`, i.e. `L(E, 1) = 2S`.
-/

namespace TDLean.Millennium.BSD.LOne

open Real MeasureTheory Set

/-- **`∫₀^∞ φ = 2 ∫₁^∞ φ`** for `φ(1/x) = x² φ(x)` (substitute `x ↦ 1/x` on `(0, 1]`). -/
theorem integral_split_feq {φ : ℝ → ℝ} (hint : IntegrableOn φ (Ioi 0))
    (hfe : ∀ x : ℝ, 0 < x → φ (1 / x) = x ^ 2 * φ x) :
    ∫ x in Ioi 0, φ x = 2 * ∫ x in Ioi 1, φ x := by
  have h1 : ∫ x in Ioi 0, φ x = (∫ x in Ioc 0 1, φ x) + ∫ x in Ioi 1, φ x := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h2 : ∫ x in Ioc 0 1, φ x = ∫ x in Ioi 1, φ x := by
    have hc := integral_comp_rpow_Ioi ((Ioc 0 1).indicator φ) (p := -1) (by norm_num)
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self] at hc
    rw [← hc]
    have e : ∫ x in Ioi 0, (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Ioc 0 1).indicator φ (x ^ (-1 : ℝ))
        = ∫ x in Ioi 0, (Ici 1).indicator φ x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
      have hpow : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
        rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
      simp only [hinv, hpow, smul_eq_mul, abs_neg, abs_one, one_mul]
      by_cases h : 1 ≤ x
      · have hm : 1 / x ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hx]; exact h⟩
        rw [indicator_of_mem hm, indicator_of_mem (show x ∈ Ici (1 : ℝ) from h), hfe x hx]
        field_simp
      · have hm : 1 / x ∉ Ioc (0 : ℝ) 1 := fun hm => h (by
          have := hm.2; rw [div_le_one hx] at this; exact this)
        rw [indicator_of_notMem hm, indicator_of_notMem (show x ∉ Ici (1 : ℝ) from h), mul_zero]
    rw [e, setIntegral_indicator measurableSet_Ici,
      show Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 from
        inter_eq_right.mpr (fun y (hy : 1 ≤ y) => show (0 : ℝ) < y by linarith),
      integral_Ici_eq_integral_Ioi]
  rw [h1, h2]; ring

lemma integral_exp_Ioi_one {b : ℝ} (hb : 0 < b) : ∫ x in Ioi (1 : ℝ), rexp (-b * x) = rexp (-b) / b := by
  rw [integral_exp_mul_Ioi (by linarith) 1]
  rw [mul_one, neg_div_neg_eq]

/-- **`∫₁^∞ Σ tc e^{−αNt} dt = S/α`**. -/
theorem integral_Ioi_one_lattice {φ : ℝ → ℝ}
    (hφ : ∀ t : ℝ, 0 < t → HasSum (fun x => tc x * rexp (-α * nrm x * t)) (φ t)) :
    ∫ t in Ioi 1, φ t = S / α := by
  have ha := alpha_pos
  have key : ∀ x : ℤ × ℤ, (0 : ℝ) < nrm x →
      ∫ t in Ioi (1 : ℝ), rexp (-α * nrm x * t) = rexp (-(α * nrm x)) / (α * nrm x) := by
    intro x hN
    rw [← integral_exp_Ioi_one (by positivity : 0 < α * nrm x)]
    congr 1; ext t; ring_nf
  -- each term
  have hterm : ∀ x : ℤ × ℤ, ∫ t in Ioi (1 : ℝ), tc x * rexp (-α * nrm x * t) = f x / α := by
    intro x
    by_cases h : x.1 % 4 = 1
    · have hN : (0 : ℝ) < nrm x := by
        rw [nrm_cast]; have : 1 ≤ x.1.natAbs := by omega
        have : (1 : ℝ) ≤ x.1.natAbs := by exact_mod_cast this
        positivity
      rw [integral_const_mul, key x hN, f]
      field_simp
    · simp [f, tc, h]
  have hint : ∀ x : ℤ × ℤ, Integrable (fun t => tc x * rexp (-α * nrm x * t))
      (volume.restrict (Ioi 1)) := by
    intro x
    by_cases h : x.1 % 4 = 1
    · have hN : (0 : ℝ) < nrm x := by
        rw [nrm_cast]; have : 1 ≤ x.1.natAbs := by omega
        have : (1 : ℝ) ≤ x.1.natAbs := by exact_mod_cast this
        positivity
      convert (exp_neg_integrableOn_Ioi 1 (by positivity : 0 < α * nrm x)).const_mul (tc x)
        using 3
      ring_nf
    · simp [tc, h]
  have hsum : Summable fun x : ℤ × ℤ => ∫ t in Ioi (1 : ℝ), ‖tc x * rexp (-α * nrm x * t)‖ := by
    refine (summable_f.abs.div_const α).congr fun x => ?_
    have e : ∀ t, ‖tc x * rexp (-α * nrm x * t)‖ = |tc x| * rexp (-α * nrm x * t) := by
      intro t; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp only [e]
    by_cases h : x.1 % 4 = 1
    · have hN : (0 : ℝ) < nrm x := by
        rw [nrm_cast]; have : 1 ≤ x.1.natAbs := by omega
        have : (1 : ℝ) ≤ x.1.natAbs := by exact_mod_cast this
        positivity
      rw [integral_const_mul, key x hN, f,
        abs_mul, abs_div, abs_of_pos hN, abs_of_pos (Real.exp_pos _)]
      field_simp
    · simp [f, tc, h]
  have hH := hasSum_integral_of_summable_integral_norm hint hsum
  have e2 : ∫ t in Ioi (1 : ℝ), (∑' x, tc x * rexp (-α * nrm x * t)) = ∫ t in Ioi 1, φ t :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => (hφ t (by linarith)).tsum_eq
  rw [← e2, ← hH.tsum_eq]
  simp only [hterm]
  rw [tsum_div_const, S]
end TDLean.Millennium.BSD.LOne
