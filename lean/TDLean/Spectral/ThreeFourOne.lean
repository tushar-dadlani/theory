/-
  TDLean.Spectral.ThreeFourOne
  ORACLE: spectral-theory/ThreeFourOne.v

  WHAT IS PROVED. The Mertens 3-4-1 product inequality: for `σ > 1` and real `τ`,
  `|ζ(σ)|³ |ζ(σ + iτ)|⁴ |ζ(σ + 2iτ)| ≥ 1` (`tfo_zeta`, with Rocq's `zetaC`). Route as in Rocq:
  with `Qfac a b p = |1 − p^{−(a+ib)}|^{−1}`, `|1 − p^{−(a+ib)}|² = 1 − 2r cos(b ln p) + r²`
  at `r = p^{−a}` (`Dexpr`), so `ln Qfac = L(b ln p, r)` (`Qfac_L`) and the per-prime
  inequality `Qfac(a,0)³ Qfac(a,b)⁴ Qfac(a,2b) ≥ 1` (`per_prime_prod`) is
  `EulerFactorLog.per_prime_log`. The finite products over `p ≤ N+1` inherit it
  (`finite_ineq`), they are the moduli of the Euler products `EF` (`EFmod_eq`), and
  `EF → zetaC` (`CEulerProductFull.EF_cv`) passes it to the limit. All 18 Rocq results and the
  definitions `Qfac`, `EFmod` are ported.

  TRANSCRIPTION. `mkC a b` is `(⟨a, b⟩ : ℂ)`; `Cmod` is `‖·‖`; `Cnorm2` is `Complex.normSq`;
  `Cminus C1 z` is `1 − z`; `IZR p` is `(p : ℝ)`; `Cpw`, `Rpower`, `ln` are Rocq's
  (`CexpFull.Cpw`, `CoqReals.Rpower`, `CoqReals.ln`); `fold_right Rmult 1 (map f ps)` is
  `(ps.map f).prod`; `Un_cv` is `Tendsto · atTop (𝓝 ·)`; `S N` is `N + 1`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Qfac_eq_cpow`: `Qfac a b p = ‖1 − (p : ℂ)^{−(a+ib)}‖⁻¹` (mathlib `cpow`) for `p > 0`.
  * `tfo_zetaSeries`: the inequality for the repository's `TDLean.Zeta.zetaSeries`
    (`Σ' 1/n^s`), with only `1 < σ` (via `CZeta.zetaC_eq_zetaSeries`).
  * `zetaSeries_ne_zero`: hence `ζ(σ + iτ) ≠ 0` for `σ > 1`.

  FINDINGS. True as stated, not vacuous. In `tfo_zeta` the six hypotheses `H00 … H21` only
  name `zetaC` and all follow from `1 < a`. `EFmod_eq` does not need `1 < a`
  (`‖z⁻¹‖ = ‖z‖⁻¹` holds also at `0`); the hypothesis is kept as in Rocq. The inequality alone
  says nothing on `Re s = 1`; non-vanishing there is not proved in this file.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEulerProductFull
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.EulerFactorLog
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CZeta

namespace TDLean.Spectral.ThreeFourOne

open Complex Filter Topology
open TDLean.Spectral.CoqReals (Rpower ln ln_of_pos)
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.EulerProductZeta (primes_upto)
open TDLean.Spectral.CEulerProductFull (EF efac xp two_le_of_mem)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.EulerFactorLog (L)

/-! ## 0. small real-analysis helpers -/

/-- ORACLE: spectral-theory/ThreeFourOne.v : exp_le'. -/
theorem exp_le' (x y : ℝ) (H : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 H

/-- ORACLE: spectral-theory/ThreeFourOne.v : ln_sqrt'. -/
theorem ln_sqrt' (x : ℝ) (Hx : 0 < x) : Real.log (Real.sqrt x) = 2⁻¹ * Real.log x := by
  rw [Real.log_sqrt Hx.le]; ring

/-- ORACLE: spectral-theory/ThreeFourOne.v : ln_powS. -/
theorem ln_powS (x : ℝ) (n : ℕ) (_Hx : 0 < x) : Real.log (x ^ n) = n * Real.log x :=
  Real.log_pow x n

/-- ORACLE: spectral-theory/ThreeFourOne.v : Un_cv_pow. -/
theorem Un_cv_pow (u : ℕ → ℝ) (a : ℝ) (n : ℕ) (H : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun N => u N ^ n) atTop (𝓝 (a ^ n)) :=
  H.pow n

/-! ## 1. list-product homomorphisms -/

/-- ORACLE: spectral-theory/ThreeFourOne.v : Rprod_ones. -/
theorem Rprod_ones (ps : List ℤ) : (ps.map fun _ => (1 : ℝ)).prod = 1 := by simp

/-- ORACLE: spectral-theory/ThreeFourOne.v : Rprod_mult. -/
theorem Rprod_mult (f g : ℤ → ℝ) (ps : List ℤ) :
    (ps.map fun p => f p * g p).prod = (ps.map f).prod * (ps.map g).prod :=
  List.prod_map_mul

/-- ORACLE: spectral-theory/ThreeFourOne.v : Rprod_pow. -/
theorem Rprod_pow (f : ℤ → ℝ) (k : ℕ) (ps : List ℤ) :
    (ps.map fun p => f p ^ k).prod = (ps.map f).prod ^ k := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]

/-! ## 2. the per-prime Euler factor as a real quantity -/

/-- ORACLE (definition): spectral-theory/ThreeFourOne.v : Qfac.
`|1 − p^{−(a+ib)}|^{−1}`. -/
noncomputable def Qfac (a b : ℝ) (p : ℤ) : ℝ := ‖1 - Cpw (p : ℝ) (-⟨a, b⟩)‖⁻¹

/-- `Qfac` with mathlib's `cpow`, for `p > 0`. -/
theorem Qfac_eq_cpow (a b : ℝ) (p : ℤ) (hp : (0 : ℝ) < p) :
    Qfac a b p = ‖1 - ((p : ℝ) : ℂ) ^ (-(⟨a, b⟩ : ℂ))‖⁻¹ := by
  rw [Qfac, Cpw_eq_cpow hp]

/-- ORACLE: spectral-theory/ThreeFourOne.v : Dexpr.
`|1 − p^{−(a+ib)}|² = 1 − 2 r cos(b ln p) + r²`, `r = p^{−a}` (every integer `p`). -/
theorem Dexpr (a b : ℝ) (p : ℤ) :
    normSq (1 - Cpw (p : ℝ) (-⟨a, b⟩))
      = 1 - 2 * Rpower (p : ℝ) (-a) * Real.cos (b * ln p) + Rpower (p : ℝ) (-a) ^ 2 := by
  rw [normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, CPowBase.Re_Cpw, CPowBase.Im_Cpw, neg_re, neg_im]
  have h1 : -b * ln (p : ℝ) = -(b * ln p) := by ring
  rw [h1, Real.cos_neg, Real.sin_neg]
  have hp := Real.sin_sq_add_cos_sq (b * ln (p : ℝ))
  linear_combination (Rpower (p : ℝ) (-a)) ^ 2 * hp

/-- ORACLE: spectral-theory/ThreeFourOne.v : r_bounds. -/
theorem r_bounds (a : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) :
    0 < Rpower (p : ℝ) (-a) ∧ Rpower (p : ℝ) (-a) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Rpower, ln_of_pos (by linarith)]
  have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith)

/-- ORACLE: spectral-theory/ThreeFourOne.v : Dpos. -/
theorem Dpos (a b : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) :
    0 < 1 - 2 * Rpower (p : ℝ) (-a) * Real.cos (b * ln p) + Rpower (p : ℝ) (-a) ^ 2 := by
  obtain ⟨h0, h1⟩ := r_bounds a p Hp Ha
  have := Real.cos_le_one (b * ln (p : ℝ))
  nlinarith

/-- ORACLE: spectral-theory/ThreeFourOne.v : den_ne0'. -/
theorem den_ne0' (a b : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) :
    1 - Cpw (p : ℝ) (-⟨a, b⟩) ≠ 0 := by
  intro he
  have hD := Dpos a b p Hp Ha
  rw [← Dexpr, he, map_zero] at hD
  exact lt_irrefl _ hD

/-- ORACLE: spectral-theory/ThreeFourOne.v : Cmod_den_pos. -/
theorem Cmod_den_pos (a b : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) :
    0 < ‖1 - Cpw (p : ℝ) (-⟨a, b⟩)‖ :=
  norm_pos_iff.2 (den_ne0' a b p Hp Ha)

/-- ORACLE: spectral-theory/ThreeFourOne.v : Qfac_pos. -/
theorem Qfac_pos (a b : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) : 0 < Qfac a b p :=
  inv_pos.2 (Cmod_den_pos a b p Hp Ha)

/-- ORACLE: spectral-theory/ThreeFourOne.v : Qfac_L. `ln Qfac(a, b, p) = L(b ln p, p^{−a})`. -/
theorem Qfac_L (a b : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) :
    Real.log (Qfac a b p) = L (b * ln p) (Rpower (p : ℝ) (-a)) := by
  rw [Qfac, Complex.norm_def, Dexpr, Real.log_inv, ln_sqrt' _ (Dpos a b p Hp Ha), L]
  ring

/-! ## 3. the per-prime product inequality -/

/-- ORACLE: spectral-theory/ThreeFourOne.v : per_prime_prod.
`Qfac(a,0)³ Qfac(a,b)⁴ Qfac(a,2b) ≥ 1` for `p ≥ 2`, `a > 1`. -/
theorem per_prime_prod (a b : ℝ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) (Ha : 1 < a) :
    1 ≤ Qfac a 0 p ^ 3 * Qfac a b p ^ 4 * Qfac a (2 * b) p := by
  have HA := Qfac_pos a 0 p Hp Ha
  have HB := Qfac_pos a b p Hp Ha
  have HC := Qfac_pos a (2 * b) p Hp Ha
  have Hpp : 0 ≤ 3 * Real.log (Qfac a 0 p) + 4 * Real.log (Qfac a b p)
      + Real.log (Qfac a (2 * b) p) := by
    rw [Qfac_L _ _ _ Hp Ha, Qfac_L _ _ _ Hp Ha, Qfac_L _ _ _ Hp Ha, zero_mul,
      show 2 * b * ln (p : ℝ) = 2 * (b * ln p) by ring]
    have hr := r_bounds a p Hp Ha
    have h := EulerFactorLog.per_prime_log (b * ln (p : ℝ)) _ ⟨hr.1.le, hr.2⟩
    simpa using h
  have hy : 0 < Qfac a 0 p ^ 3 * Qfac a b p ^ 4 * Qfac a (2 * b) p := by positivity
  have hlog : Real.log (Qfac a 0 p ^ 3 * Qfac a b p ^ 4 * Qfac a (2 * b) p)
      = 3 * Real.log (Qfac a 0 p) + 4 * Real.log (Qfac a b p)
        + Real.log (Qfac a (2 * b) p) := by
    rw [Real.log_mul (by positivity) HC.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [← Real.exp_log hy, hlog]
  exact Real.one_le_exp Hpp

/-! ## 4. the finite Euler products -/

/-- ORACLE (definition): spectral-theory/ThreeFourOne.v : EFmod.
`∏_{p ≤ N+1} Qfac(a, b, p)`. -/
noncomputable def EFmod (a b : ℝ) (N : ℕ) : ℝ := ((primes_upto (N + 1)).map (Qfac a b)).prod

/-- ORACLE: spectral-theory/ThreeFourOne.v : EFmod_eq.
(`1 < a` is not used: `‖z⁻¹‖ = ‖z‖⁻¹` for every `z`.) -/
theorem EFmod_eq (a b : ℝ) (N : ℕ) (_Ha : 1 < a) : EFmod a b N = ‖EF ⟨a, b⟩ N‖ := by
  rw [EF, CEulerProductZeta.Cmod_Cwprod, List.map_map, EFmod]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [Qfac, efac, xp, norm_inv]

/-- ORACLE: spectral-theory/ThreeFourOne.v : finite_ineq. -/
theorem finite_ineq (a b : ℝ) (N : ℕ) (Ha : 1 < a) :
    1 ≤ EFmod a 0 N ^ 3 * EFmod a b N ^ 4 * EFmod a (2 * b) N := by
  have Hprod : 1 ≤ ((primes_upto (N + 1)).map
      fun p => Qfac a 0 p ^ 3 * Qfac a b p ^ 4 * Qfac a (2 * b) p).prod := by
    refine (Rprod_ones (primes_upto (N + 1))).symm.le.trans
      (CEulerProductZeta.Rprod_map_le _ _ _ fun p hp => ⟨zero_le_one, ?_⟩)
    exact per_prime_prod a b p (two_le_of_mem _ p hp) Ha
  rw [Rprod_mult (fun p => Qfac a 0 p ^ 3 * Qfac a b p ^ 4) (Qfac a (2 * b)),
    Rprod_mult (fun p => Qfac a 0 p ^ 3) (fun p => Qfac a b p ^ 4),
    Rprod_pow (Qfac a 0) 3, Rprod_pow (Qfac a b) 4] at Hprod
  exact Hprod

/-! ## 5. to the limit -/

/-- ORACLE: spectral-theory/ThreeFourOne.v : tfo_zeta.
**The 3-4-1 inequality**: `|ζ(a)|³ |ζ(a+ib)|⁴ |ζ(a+2ib)| ≥ 1` for `a > 1` (Rocq's `zetaC`). -/
theorem tfo_zeta (a b : ℝ) (Ha : 1 < a)
    (H00 : 0 < (⟨a, 0⟩ : ℂ).re) (H01 : 1 - (⟨a, 0⟩ : ℂ) ≠ 0)
    (H10 : 0 < (⟨a, b⟩ : ℂ).re) (H11 : 1 - (⟨a, b⟩ : ℂ) ≠ 0)
    (H20 : 0 < (⟨a, 2 * b⟩ : ℂ).re) (H21 : 1 - (⟨a, 2 * b⟩ : ℂ) ≠ 0) :
    1 ≤ ‖zetaC ⟨a, 0⟩ H00 H01‖ ^ 3 * ‖zetaC ⟨a, b⟩ H10 H11‖ ^ 4
      * ‖zetaC ⟨a, 2 * b⟩ H20 H21‖ := by
  have h := ((((CEulerProductFull.EF_cv Ha H00 H01).norm.pow 3).mul
    ((CEulerProductFull.EF_cv Ha H10 H11).norm.pow 4)).mul
    (CEulerProductFull.EF_cv Ha H20 H21).norm)
  refine ge_of_tendsto h (Eventually.of_forall fun N => ?_)
  have := finite_ineq a b N Ha
  rwa [EFmod_eq _ _ _ Ha, EFmod_eq _ _ _ Ha, EFmod_eq _ _ _ Ha] at this

/-! ## Beyond Rocq: the repository's `ζ = Σ' 1/n^s` -/

/-- **The 3-4-1 inequality for `TDLean.Zeta.zetaSeries`**: for `σ > 1` and real `τ`,
`|ζ(σ)|³ |ζ(σ+iτ)|⁴ |ζ(σ+2iτ)| ≥ 1`. -/
theorem tfo_zetaSeries (σ τ : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖TDLean.Zeta.zetaSeries ⟨σ, 0⟩‖ ^ 3 * ‖TDLean.Zeta.zetaSeries ⟨σ, τ⟩‖ ^ 4
      * ‖TDLean.Zeta.zetaSeries ⟨σ, 2 * τ⟩‖ := by
  have H0 : ∀ t : ℝ, 0 < (⟨σ, t⟩ : ℂ).re := fun t => by simp; linarith
  have H1 : ∀ t : ℝ, 1 - (⟨σ, t⟩ : ℂ) ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h := tfo_zeta σ τ hσ (H0 0) (H1 0) (H0 τ) (H1 τ) (H0 (2 * τ)) (H1 (2 * τ))
  rwa [CZeta.zetaC_eq_zetaSeries _ _ _ hσ, CZeta.zetaC_eq_zetaSeries _ _ _ hσ,
    CZeta.zetaC_eq_zetaSeries _ _ _ hσ] at h

/-- Consequence: `ζ(σ + iτ) ≠ 0` for `σ > 1`. -/
theorem zetaSeries_ne_zero (σ τ : ℝ) (hσ : 1 < σ) : TDLean.Zeta.zetaSeries ⟨σ, τ⟩ ≠ 0 := by
  intro h
  have := tfo_zetaSeries σ τ hσ
  rw [h, norm_zero] at this
  norm_num at this

end TDLean.Spectral.ThreeFourOne
