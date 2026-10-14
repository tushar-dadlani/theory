/-
  TDLean.Spectral.PrimorialChebyshev

  ORACLE: spectral-theory/PrimorialChebyshev.v

  WHAT IS PROVED. All twelve Rocq results and the four definitions.
  * Count-indexed: for `Q i ≥ 2`, `log (Π_{i<k} Q i) = Σ_{i<k} log (Q i)` (`log_nprimorial`,
    `thetasum`) and this is `≥ k log 2` (`thetasum_ge`, `log_nprimorial_ge`).
  * Magnitude-indexed: `Nprimorial N = Π_{p ≤ N} p` (via `pfac`) and
    `log (Nprimorial N) = θ(N)` (`log_Nprimorial`), so `log N# ≤ Kup · N`
    (`log_Nprimorial_upper`, from `θ ≤ ψ ≤ Kup · N`).
  * `pnt_iff_primorial_rate`: `θ(N)/N → 1 ↔ log (N#)/N → 1`; `primorial_exp_chebyshev`
    bundles the three.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `Nprimorial_eq_primorial : Nprimorial N = primorial N` (mathlib's `N#`), and
    `thetasum_eq_sum : thetasum Q k = Σ_{i ∈ range k} log (Q i)`.
  * `pnt_theta_holds : pnt_theta`. Rocq calls `pnt_theta` "the repo's open sharp-PNT target",
    not proved there. In Lean it is a theorem: the repository's prime number theorem
    `TDLean.PNT.tendsto_theta` (Newman's proof) restricted to integers, through
    `ChebyshevPrime.theta_eq_PNT_theta`. Hence `primorial_rate`:
    `log (N#)/N → 1`, i.e. `N# = e^{(1+o(1)) N}`, unconditionally.

  FINDINGS. All true as stated, none vacuous. The only correction is to the header comment:
  the equivalence's left side, called open in Rocq, is proved (`pnt_theta_holds`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimorialRiemann
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.CoqReals
import TDLean.PNT.Transfer
import Mathlib.NumberTheory.Primorial

namespace TDLean.Spectral.PrimorialChebyshev

open Finset Filter Topology
open TDLean.Spectral.ChebyshevBound (Kup psi_upper Rsum)
open TDLean.Spectral.ChebyshevPrime (theta tterm theta_le_psi theta_eq_PNT_theta)
open TDLean.Spectral.PrimePowerReindex (primeb Rlsum Rlsum_eq_sum Rsum_eq_list)
open TDLean.Spectral.PrimorialRiemann (nprimorial nprimorial_ge_pow2)

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : ln_mono_le. -/
theorem ln_mono_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : Real.log a ≤ Real.log b :=
  Real.log_le_log ha hab

/-! ## 1. Count-indexed: the abstract primorial -/

section Abstract

variable (Q : ℕ → ℕ)

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : thetasum. `Σ_{i<k} log (Q i)`. -/
noncomputable def thetasum : ℕ → ℝ
  | 0 => 0
  | k + 1 => thetasum k + Real.log (Q k)

/-- `thetasum` is the `Finset` sum. -/
theorem thetasum_eq_sum (k : ℕ) : thetasum Q k = ∑ i ∈ range k, Real.log (Q i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [thetasum, ih, sum_range_succ]

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : nprim_pos. -/
theorem nprim_pos (HQ : ∀ i, 2 ≤ Q i) (k : ℕ) : 0 < nprimorial Q k :=
  lt_of_lt_of_le (by positivity) (nprimorial_ge_pow2 Q HQ k)

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : log_nprimorial. -/
theorem log_nprimorial (HQ : ∀ i, 2 ≤ Q i) (k : ℕ) :
    Real.log (nprimorial Q k : ℝ) = thetasum Q k := by
  induction k with
  | zero => simp [nprimorial, thetasum]
  | succ k ih =>
    have h1 : (nprimorial Q k : ℝ) ≠ 0 := by exact_mod_cast (nprim_pos Q HQ k).ne'
    have h2 : (Q k : ℝ) ≠ 0 := by exact_mod_cast (show 0 < Q k by have := HQ k; omega).ne'
    rw [nprimorial, Nat.cast_mul, Real.log_mul h1 h2, ih, thetasum]

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : thetasum_ge. -/
theorem thetasum_ge (HQ : ∀ i, 2 ≤ Q i) (k : ℕ) : (k : ℝ) * Real.log 2 ≤ thetasum Q k := by
  induction k with
  | zero => simp [thetasum]
  | succ k ih =>
    have h : Real.log 2 ≤ Real.log (Q k) :=
      ln_mono_le _ _ (by norm_num) (by exact_mod_cast HQ k)
    rw [thetasum]; push_cast; linarith

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : log_nprimorial_ge. -/
theorem log_nprimorial_ge (HQ : ∀ i, 2 ≤ Q i) (k : ℕ) :
    (k : ℝ) * Real.log 2 ≤ Real.log (nprimorial Q k : ℝ) := by
  rw [log_nprimorial Q HQ]; exact thetasum_ge Q HQ k

end Abstract

/-! ## 2. Magnitude-indexed: `N# = Π_{p ≤ N} p` and `log N# = θ(N)` -/

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : pfac. -/
def pfac (k : ℕ) : ℕ := if primeb k then k else 1

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : pfac_pos. -/
theorem pfac_pos (k : ℕ) : 1 ≤ pfac k := by
  unfold pfac
  split_ifs with h
  · exact (PrimePowerReindex.primeb_nprime k h).1.trans' (by norm_num)
  · exact le_rfl

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : fold_prod_pos. -/
theorem fold_prod_pos (l : List ℕ) : 0 < (l.map pfac).foldr (· * ·) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons]; exact Nat.mul_pos (pfac_pos a) ih

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : ln_INR_listprod. -/
theorem ln_INR_listprod (l : List ℕ) :
    Real.log (((l.map pfac).foldr (· * ·) 1 : ℕ) : ℝ) = Rlsum (l.map tterm) := by
  induction l with
  | nil => simp [Rlsum]
  | cons a l ih =>
    have h1 : (pfac a : ℝ) ≠ 0 := by exact_mod_cast (show 0 < pfac a from pfac_pos a).ne'
    have h2 : (((l.map pfac).foldr (· * ·) 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (fold_prod_pos l).ne'
    rw [List.map_cons, List.foldr_cons, Nat.cast_mul, Real.log_mul h1 h2, ih, List.map_cons,
      PrimePowerReindex.Rlsum_cons]
    congr 1
    unfold pfac tterm
    split_ifs <;> simp

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : Nprimorial. `Π_{1 ≤ k ≤ N} pfac k`. -/
def Nprimorial (N : ℕ) : ℕ := ((List.range' 1 N).map pfac).foldr (· * ·) 1

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : log_Nprimorial. **`log N# = θ(N)`**. -/
theorem log_Nprimorial (N : ℕ) : Real.log (Nprimorial N : ℝ) = theta N := by
  rw [Nprimorial, ln_INR_listprod, Rlsum_eq_sum, ChebyshevPrime.theta, Rsum_eq_list]

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : log_Nprimorial_upper.
`log N# ≤ N · Kup`, i.e. `N# ≤ e^{Kup · N}`. -/
theorem log_Nprimorial_upper (N : ℕ) : Real.log (Nprimorial N : ℝ) ≤ N * Kup := by
  rw [log_Nprimorial]; exact (theta_le_psi N).trans (psi_upper N)

/-- `Nprimorial` is mathlib's `primorial`. -/
theorem Nprimorial_eq_primorial (N : ℕ) : Nprimorial N = primorial N := by
  have hpos : (0 : ℝ) < Nprimorial N := by exact_mod_cast fold_prod_pos _
  have hpos' : (0 : ℝ) < primorial N := by exact_mod_cast primorial_pos N
  have h := log_Nprimorial N
  rw [theta_eq_PNT_theta, TDLean.PNT.theta_eq_log_primorial, Nat.floor_natCast] at h
  exact_mod_cast Real.log_injOn_pos hpos hpos' h

/-! ## 3. Sharp PNT ⟺ `N# = e^{(1+o(1))N}`, and PNT holds -/

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : pnt_theta. `θ(N)/N → 1`
(Rocq's `Un_cv`, read through `CoqReals.Un_cv_iff`). -/
def pnt_theta : Prop := Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1)

/-- `pnt_theta` in Rocq's own vocabulary. -/
theorem pnt_theta_iff_Un_cv : pnt_theta ↔ CoqReals.Un_cv (fun N => theta N / N) 1 :=
  (CoqReals.Un_cv_iff _ _).symm

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : pnt_iff_primorial_rate. -/
theorem pnt_iff_primorial_rate :
    pnt_theta ↔ Tendsto (fun N : ℕ => Real.log (Nprimorial N : ℝ) / N) atTop (𝓝 1) := by
  simp only [pnt_theta, log_Nprimorial]

/-- ORACLE: spectral-theory/PrimorialChebyshev.v : primorial_exp_chebyshev. -/
theorem primorial_exp_chebyshev :
    (∀ N, Real.log (Nprimorial N : ℝ) = theta N) ∧
    (∀ N, Real.log (Nprimorial N : ℝ) ≤ N * Kup) ∧
    (pnt_theta ↔ Tendsto (fun N : ℕ => Real.log (Nprimorial N : ℝ) / N) atTop (𝓝 1)) :=
  ⟨log_Nprimorial, log_Nprimorial_upper, pnt_iff_primorial_rate⟩

/-- **`pnt_theta` holds** (Rocq: open). The repository's PNT `TDLean.PNT.tendsto_theta`
along the integers. -/
theorem pnt_theta_holds : pnt_theta := by
  have h := TDLean.PNT.tendsto_theta.comp tendsto_natCast_atTop_atTop
  refine h.congr fun N => ?_
  simp [Function.comp, theta_eq_PNT_theta]

/-- **`log (N#)/N → 1`**: the primorial is `e^{(1+o(1)) N}`, unconditionally. -/
theorem primorial_rate :
    Tendsto (fun N : ℕ => Real.log (primorial N : ℝ) / N) atTop (𝓝 1) := by
  have h := pnt_iff_primorial_rate.1 pnt_theta_holds
  simpa only [Nprimorial_eq_primorial] using h

end TDLean.Spectral.PrimorialChebyshev
