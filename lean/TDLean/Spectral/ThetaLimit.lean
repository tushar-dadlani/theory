/-
  TDLean.Spectral.ThetaLimit

  ORACLE: spectral-theory/ThetaLimit.v

  WHAT IS PROVED. All 7 Rocq results (Rocq `Un_cv u l` is `Tendsto u atTop (𝓝 l)` and
  `cv_infty u` is `Tendsto u atTop atTop`, `CoqReals.Un_cv_iff`, `cv_infty_iff`):
  `div_le_div` (cross-multiplication), `cv_infty_sqrtsqrt` (`N^{1/4} → ∞`),
  `inv_sqrtsqrt_cv0`, `four_over_sqrtsqrt_cv0` (`4 N^{−1/4} → 0`), `ln_over_sqrt_cv0`
  (`log N / √N → 0`, via `log x ≤ 4 x^{1/4}`), `psi_theta_diff_cv0`
  (`(ψ(N) − θ(N))/N → 0`, from `PsiThetaTail.psi_minus_theta_bound`) and the headline
  `theta_asymp_of_psi`: `ψ(N)/N → 1 ⇒ θ(N)/N → 1`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `ψ`, `θ` are `TDLean.PNT.psi`, `TDLean.PNT.theta`
  at integers (`Chebyshev.psi_eq_PNT_psi`, `ChebyshevPrime.theta_eq_PNT_theta`);
  `theta_asymp_of_psi_coq` states the headline with the literal Rocq `CoqReals.Un_cv`.
  `sqrt_sqrt_eq_rpow`: `√√x = x^{1/4}` (rpow).

  BEYOND ROCQ. The hypothesis of `theta_asymp_of_psi` holds: `psi_asymp` (`ψ(N)/N → 1`) from
  the repository's prime number theorem `TDLean.PNT.tendsto_psi`, hence `theta_asymp`
  (`θ(N)/N → 1`) unconditionally. The converse direction is
  `PsiThetaTail.psi_tendsto_iff_theta_tendsto`.

  FINDINGS. All true as stated, none vacuous. `theta_asymp_of_psi` is an implication between
  two statements that are both true (by the PNT); Rocq proves neither side.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.PsiThetaTail
import TDLean.Spectral.GaussValue
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.ThetaLimit

open Filter Topology
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.ChebyshevPrime (theta theta_eq_PNT_theta)

/-- ORACLE: spectral-theory/ThetaLimit.v : div_le_div. -/
theorem div_le_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd]; exact h

/-- `√√x = x^{1/4}` for `x ≥ 0`. -/
theorem sqrt_sqrt_eq_rpow (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

/-- ORACLE: spectral-theory/ThetaLimit.v : cv_infty_sqrtsqrt. `√√N → ∞`. -/
theorem cv_infty_sqrtsqrt :
    Tendsto (fun k : ℕ => Real.sqrt (Real.sqrt k)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp GaussValue.cv_infty_sqrt

/-- ORACLE: spectral-theory/ThetaLimit.v : inv_sqrtsqrt_cv0. `(√√N)⁻¹ → 0`. -/
theorem inv_sqrtsqrt_cv0 :
    Tendsto (fun N : ℕ => (Real.sqrt (Real.sqrt N))⁻¹) atTop (𝓝 0) :=
  cv_infty_sqrtsqrt.inv_tendsto_atTop

/-- ORACLE: spectral-theory/ThetaLimit.v : four_over_sqrtsqrt_cv0. `4/√√N → 0`. -/
theorem four_over_sqrtsqrt_cv0 :
    Tendsto (fun N : ℕ => 4 / Real.sqrt (Real.sqrt N)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using inv_sqrtsqrt_cv0.const_mul 4

/-- ORACLE: spectral-theory/ThetaLimit.v : ln_over_sqrt_cv0. `log N / √N → 0`. -/
theorem ln_over_sqrt_cv0 :
    Tendsto (fun N : ℕ => Real.log N / Real.sqrt N) atTop (𝓝 0) := by
  refine GammaFunction.Un_cv_squeeze0 _ _ ⟨1, fun n hn => ?_⟩ four_over_sqrtsqrt_cv0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hss : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.2 hs
  have hln0 : 0 ≤ Real.log n := ChebyshevBound.lpos n hn
  have hsq : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
    Real.mul_self_sqrt hs.le
  have hlnb : Real.log n ≤ 4 * Real.sqrt (Real.sqrt n) := by
    have h2 := ChebyshevPrime.ln_le_2sqrt (Real.sqrt n) hs
    have hh := ChebyshevPrime.ln_sqrt_half n hn0
    linarith
  refine ⟨div_nonneg hln0 hs.le, div_le_div _ _ _ _ hs hss ?_⟩
  nlinarith

/-- ORACLE: spectral-theory/ThetaLimit.v : psi_theta_diff_cv0. `(ψ(N) − θ(N))/N → 0`. -/
theorem psi_theta_diff_cv0 :
    Tendsto (fun N : ℕ => (psi N - theta N) / N) atTop (𝓝 0) := by
  refine GammaFunction.Un_cv_squeeze0 _ _ ⟨2, fun n hn => ?_⟩ ln_over_sqrt_cv0
  obtain ⟨hlo, hhi⟩ := PsiThetaTail.psi_minus_theta_bound n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  refine ⟨div_nonneg hlo hn0.le, div_le_div _ _ _ _ hn0 hs ?_⟩
  nlinarith

/-- ORACLE: spectral-theory/ThetaLimit.v : theta_asymp_of_psi. `ψ(N)/N → 1 ⇒ θ(N)/N → 1`. -/
theorem theta_asymp_of_psi (h : Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1) := by
  simpa [sub_div] using h.sub psi_theta_diff_cv0

/-- The headline with Rocq's literal `Un_cv` (`CoqReals.Un_cv`). -/
theorem theta_asymp_of_psi_coq (h : CoqReals.Un_cv (fun N => psi N / N) 1) :
    CoqReals.Un_cv (fun N => theta N / N) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (theta_asymp_of_psi ((CoqReals.Un_cv_iff _ _).1 h))

/-- Beyond Rocq: `ψ(N)/N → 1`, from the repository's PNT `TDLean.PNT.tendsto_psi`. -/
theorem psi_asymp : Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) := by
  refine (TDLean.PNT.tendsto_psi.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  simp [Function.comp, psi_eq_PNT_psi]

/-- Beyond Rocq: `θ(N)/N → 1` unconditionally (the hypothesis of `theta_asymp_of_psi` holds). -/
theorem theta_asymp : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1) :=
  theta_asymp_of_psi psi_asymp

/-- `θ(N)/N → 1` in the repository's real-variable `TDLean.PNT.theta`. -/
theorem theta_asymp_PNT :
    Tendsto (fun N : ℕ => TDLean.PNT.theta N / N) atTop (𝓝 1) := by
  simpa [theta_eq_PNT_theta] using theta_asymp

end TDLean.Spectral.ThetaLimit
