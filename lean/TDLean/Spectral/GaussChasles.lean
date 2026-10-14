/-
  TDLean.Spectral.GaussChasles

  ORACLE: spectral-theory/GaussChasles.v

  WHAT IS PROVED. Both Rocq results: the Chasles decomposition of the Gaussian cosine integral
  `sg t m` (`GaussPeriodCoeff.sg`) into unit cells,
  * `chasles_R : ∫_0^{M+1} sg = ∑_{n=0}^{M} ∫_n^{n+1} sg`,
  * `chasles_L : ∫_{-(M+1)}^0 sg = ∑_{n=0}^{M} ∫_{-(n+1)}^{-n} sg`,
  for every family of Rocq `Riemann_integrable` witnesses (`chasles_R`, `chasles_L`) and, in
  mathlib form, with `∫ x in a..b` and `∑ n ∈ range (M+1)` (`chasles_R_integral`,
  `chasles_L_integral`).

  MATHLIB IDENTIFICATIONS. `RiemannInt pr = ∫ x in a..b` for every witness
  (`RiemannInt.RiemannInt_eq`), `sum_f_R0 f M = ∑ i ∈ range (M+1), f i`
  (`CoqReals.sum_f_R0_eq`); the decomposition is
  `intervalIntegral.sum_integral_adjacent_intervals`.

  FINDINGS. True and correctly stated. Nothing about `sg` is used beyond local
  integrability: the general forms `chasles_R_general`, `chasles_L_general` hold for every
  `f : ℝ → ℝ` integrable on each unit cell. Axioms: the standard three.
-/
import TDLean.Spectral.GaussPeriodCoeff
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.GaussChasles

open MeasureTheory Finset TDLean.Spectral.GaussPeriodCoeff TDLean.Spectral.CoqReals

/-- Right half for any `f` integrable on the unit cells. -/
theorem chasles_R_general (f : ℝ → ℝ) (M : ℕ)
    (hf : ∀ n : ℕ, IntervalIntegrable f volume n (n + 1)) :
    ∫ x in (0 : ℝ)..((M + 1 : ℕ) : ℝ), f x =
      ∑ n ∈ range (M + 1), ∫ x in (n : ℝ)..(n : ℝ) + 1, f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ)) (n := M + 1) fun k _ => by
      simpa using hf k
  simp only [Nat.cast_zero, Nat.cast_succ] at h
  push_cast; exact h.symm

/-- Left half for any `f` integrable on the unit cells. -/
theorem chasles_L_general (f : ℝ → ℝ) (M : ℕ)
    (hf : ∀ n : ℕ, IntervalIntegrable f volume (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ))) :
    ∫ x in (-((M + 1 : ℕ) : ℝ))..0, f x =
      ∑ n ∈ range (M + 1), ∫ x in (-((n + 1 : ℕ) : ℝ))..(-(n : ℝ)), f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => -(k : ℝ)) (n := M + 1) fun k _ => (hf k).symm
  simp only [Nat.cast_zero, neg_zero] at h
  rw [intervalIntegral.integral_symm, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_symm]; simp

/-- `chasles_R` in mathlib form. -/
theorem chasles_R_integral (t : ℝ) (m M : ℕ) :
    ∫ x in (0 : ℝ)..((M + 1 : ℕ) : ℝ), sg t m x =
      ∑ n ∈ range (M + 1), ∫ x in (n : ℝ)..(n : ℝ) + 1, sg t m x :=
  chasles_R_general _ M fun _ => sg_int t m _ _

/-- `chasles_L` in mathlib form. -/
theorem chasles_L_integral (t : ℝ) (m M : ℕ) :
    ∫ x in (-((M + 1 : ℕ) : ℝ))..0, sg t m x =
      ∑ n ∈ range (M + 1), ∫ x in (-((n + 1 : ℕ) : ℝ))..(-(n : ℝ)), sg t m x :=
  chasles_L_general _ M fun _ => sg_int t m _ _

/-- ORACLE: spectral-theory/GaussChasles.v : chasles_R.
    `∫_0^{M+1} sg = ∑_{n ≤ M} ∫_n^{n+1} sg`, for every family of Rocq witnesses. -/
theorem chasles_R (t : ℝ) (m M : ℕ)
    (pr : RiemannInt.Riemann_integrable (sg t m) 0 ((M + 1 : ℕ) : ℝ))
    (cells : ∀ n : ℕ, RiemannInt.Riemann_integrable (sg t m) n ((n : ℝ) + 1)) :
    RiemannInt.RiemannInt pr = sum_f_R0 (fun n => RiemannInt.RiemannInt (cells n)) M := by
  rw [sum_f_R0_eq, RiemannInt.RiemannInt_eq, chasles_R_integral]
  exact Finset.sum_congr rfl fun n _ => (RiemannInt.RiemannInt_eq _).symm

/-- ORACLE: spectral-theory/GaussChasles.v : chasles_L.
    `∫_{-(M+1)}^0 sg = ∑_{n ≤ M} ∫_{-(n+1)}^{-n} sg`, for every family of Rocq witnesses. -/
theorem chasles_L (t : ℝ) (m M : ℕ)
    (pr : RiemannInt.Riemann_integrable (sg t m) (-((M + 1 : ℕ) : ℝ)) 0)
    (cells : ∀ n : ℕ, RiemannInt.Riemann_integrable (sg t m) (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ))) :
    RiemannInt.RiemannInt pr = sum_f_R0 (fun n => RiemannInt.RiemannInt (cells n)) M := by
  rw [sum_f_R0_eq, RiemannInt.RiemannInt_eq, chasles_L_integral]
  exact Finset.sum_congr rfl fun n _ => (RiemannInt.RiemannInt_eq _).symm

end TDLean.Spectral.GaussChasles
