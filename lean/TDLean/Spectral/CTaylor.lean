/-
  TDLean.Spectral.CTaylor

  ORACLE: spectral-theory/CTaylor.v

  WHAT IS PROVED. All five Rocq results, the algebraic and integral ingredients of Taylor's
  theorem with finite remainder: `1 ≠ 0` (`C1_ne0`), `z ≠ 0 → zⁿ ≠ 0` (`Cpow_ne0`); the
  finite geometric decomposition of the Cauchy kernel
  `1/(z - w) = ∑_{k<n} w^k / z^{k+1} + w^n / (z^n (z - w))` for `z ≠ 0`, `z ≠ w`
  (`kernel_geom`, with the terms `tterm`, `trem`); a finite sum of continuous functions is
  continuous (`Ccont_Csum`); and the integral of a finite sum is the sum of the integrals
  (`Cintf_Csum`).

  MATHLIB IDENTIFICATIONS. `Cpow a n = a ^ n`, `Csum f n = ∑ k ∈ range n, f k`
  (`RootsOfUnity.Cpow_eq`, `Csum_eq`); `Ccont = Continuous` and `Cintf = ∫ x in a..b`
  (`CIntegral2`). `kernel_geom` is the geometric-series identity `geom_sum_eq` for the ratio
  `w/z` (`kernel_geom_geom_sum`); `Ccont_Csum` is `continuous_finset_sum`; `Cintf_Csum` is
  `intervalIntegral.integral_finset_sum`.

  FINDINGS. All true as stated. `Cintf_Csum`'s hypothesis `a ≤ b` is not needed (dropped).
  The hypothesis `z ≠ 0` of `kernel_geom` is necessary: at `z = 0`, `w = 1`, `n = 1` the
  right side is `0` (Rocq's `Cinv 0 = 0`) and the left side `-1` (`kernel_geom_needs_z_ne0`).
  Axioms: the standard three.
-/
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.CWinding
import TDLean.Spectral.CDeriv
import TDLean.Spectral.RootsOfUnity

namespace TDLean.Spectral.CTaylor

open Finset MeasureTheory

/-- ORACLE: spectral-theory/CTaylor.v : C1_ne0. -/
theorem C1_ne0 : (1 : ℂ) ≠ 0 := one_ne_zero

/-- ORACLE: spectral-theory/CTaylor.v : Cpow_ne0. -/
theorem Cpow_ne0 (z : ℂ) (n : ℕ) (hz : z ≠ 0) : z ^ n ≠ 0 := pow_ne_zero n hz

/-- ORACLE: spectral-theory/CTaylor.v : tterm. `w^k / z^{k+1}`. -/
noncomputable def tterm (w z : ℂ) (k : ℕ) : ℂ := w ^ k * (z ^ (k + 1))⁻¹

/-- ORACLE: spectral-theory/CTaylor.v : trem. `w^n / (z^n (z - w))`. -/
noncomputable def trem (w z : ℂ) (n : ℕ) : ℂ := w ^ n * (z ^ n * (z - w))⁻¹

/-- ORACLE: spectral-theory/CTaylor.v : kernel_geom.
    `1/(z - w) = ∑_{k<n} w^k/z^{k+1} + w^n/(z^n (z - w))` for `z ≠ 0`, `z ≠ w`. -/
theorem kernel_geom (w z : ℂ) (n : ℕ) (hz : z ≠ 0) (hzw : z - w ≠ 0) :
    (z - w)⁻¹ = ∑ k ∈ range n, tterm w z k + trem w z n := by
  induction n with
  | zero => simp [trem]
  | succ n ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    simp only [tterm, trem]
    have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
    field_simp
    ring

/-- `kernel_geom` is the finite geometric series for `w/z`, divided by `z`. -/
theorem kernel_geom_geom_sum (w z : ℂ) (n : ℕ) (hz : z ≠ 0) :
    ∑ k ∈ range n, tterm w z k = z⁻¹ * ∑ k ∈ range n, (w / z) ^ k := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [tterm, div_pow, pow_succ]
  field_simp

/-- The hypothesis `z ≠ 0` of `kernel_geom` is necessary. -/
theorem kernel_geom_needs_z_ne0 :
    ((0 : ℂ) - 1)⁻¹ ≠ ∑ k ∈ range 1, tterm 1 0 k + trem 1 0 1 := by
  simp [tterm, trem]

/-- ORACLE: spectral-theory/CTaylor.v : Ccont_Csum. (Rocq `Ccont` is `Continuous`.) -/
theorem Ccont_Csum (h : ℕ → ℝ → ℂ) (hh : ∀ k, Continuous (h k)) (n : ℕ) :
    Continuous fun u => ∑ k ∈ range n, h k u :=
  continuous_finset_sum _ fun k _ => hh k

/-- ORACLE: spectral-theory/CTaylor.v : Cintf_Csum.
    (The Rocq hypothesis `a ≤ b` is not needed.) -/
theorem Cintf_Csum (h : ℕ → ℝ → ℂ) (n : ℕ) (hh : ∀ k, Continuous (h k)) (a b : ℝ) :
    ∫ u in a..b, ∑ k ∈ range n, h k u = ∑ k ∈ range n, ∫ u in a..b, h k u :=
  intervalIntegral.integral_finset_sum fun k _ => (hh k).intervalIntegrable a b

/-- `Cintf_Csum` for the Rocq componentwise integral `CIntegral2.Cintf`. -/
theorem Cintf_Csum_coq (h : ℕ → ℝ → ℂ) (n : ℕ) (hh : ∀ k, CIntegral2.Ccont (h k)) (a b : ℝ) :
    CIntegral2.Cintf (fun u => ∑ k ∈ range n, h k u) a b =
      ∑ k ∈ range n, CIntegral2.Cintf (h k) a b := by
  have hc : ∀ k, Continuous (h k) := fun k => (CIntegral2.Ccont_iff _).1 (hh k)
  rw [CIntegral2.Cintf_eq ((CIntegral2.Ccont_iff _).2 (Ccont_Csum h hc n)), Cintf_Csum h n hc]
  exact sum_congr rfl fun k _ => (CIntegral2.Cintf_eq (hh k) a b).symm

end TDLean.Spectral.CTaylor
