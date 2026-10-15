/-
  TDLean.Spectral.XiInfinitelyManyZeros

  ORACLE: spectral-theory/XiInfinitelyManyZeros.v

  WHAT THE ROCQ FILE PROVES, UNCONDITIONALLY.
  * `prodfac_upper`: `‖prodfac l z‖ ≤ (‖z‖ + b)^{#l}` when `‖w‖ ≤ b` on `l`;
  * `ln_le_id` (`log x ≤ x`), `INR_to_nat_up` (`T < toNat (up T)`, Coq's `up T = ⌊T⌋ + 1`),
    `eventually_dominates` (`a M + b log M + c < M log M` for all large `M`, `b ≥ 0`),
    `Re_mul_RtoC`;
  * `xi_zeros_unbounded_modulus`: for every `R0 > 0` some zero of `ξ` has `‖z‖ ≥ R0`;
  * `maxmod_nonneg`, `xi_zero_outside`: no finite list contains every zero of `ξ`.
  Proof (Rocq): by contradiction, all zeros in `‖z‖ < R0` makes `ξ = prodfac l · G` with `G`
  entire, zero-free, sub-quadratic `log`, hence `G = A e^{bz}` (Borel–Carathéodory), so
  `log ‖ξ(2N)‖ = O(N)`, against `N log N` from `XiRealGrowth`. All 9 results are ported.

  The two headline theorems were ALREADY proved in Lean, by the same argument, as
  `XiFiniteFactor.xi_zeros_unbounded` / `xi_zeros_infinite` (where they refute the false
  hypothesis `Hall` of `XiFiniteFactor` and `XiFiniteSubQuad`). Here they are linked, not
  re-proved. In the Rocq proof `Hall` appears only inside the reductio, which is legitimate:
  this file is the one that shows `Hall` false.

  BEYOND ROCQ. `xi_zero_outside_finset`, `xi_zeros_not_bounded` (mathlib's
  `Bornology.IsBounded`), `xi_zeros_not_list` (no list contains all zeros),
  `eventually_dominates_atTop` (`Filter.Eventually` form), `xi_zero_outside_zeroEnum` (the
  zero found can be taken from any `XiZeroEnum.ZeroEnum`).

  FINDINGS. All true as stated, none vacuous, names accurate (`R0 ≤ ‖z‖`, not `<`). Nothing
  about where the zeros lie (no RH content). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiFiniteFactor
import TDLean.Spectral.XiFiniteSubQuad
import TDLean.Spectral.XiZeroEnum
import TDLean.Spectral.CDyadicSum

namespace TDLean.Spectral.XiInfinitelyManyZeros

open Filter
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CDyadicSum (maxmod maxmod_ub)

/-! ## A. The finite product is at most polynomial -/

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : prodfac_upper.
`‖prodfac l z‖ ≤ (‖z‖ + b)^{#l}` when `0 ≤ b` and `‖w‖ ≤ b` for every `w ∈ l`. -/
theorem prodfac_upper (l : List ℂ) (b : ℝ) (z : ℂ) (Hb0 : 0 ≤ b) (Hb : ∀ w ∈ l, ‖w‖ ≤ b) :
    ‖prodfac l z‖ ≤ (‖z‖ + b) ^ l.length := by
  induction l with
  | nil => simp [prodfac]
  | cons a l ih =>
    simp only [prodfac, norm_mul, List.length_cons, pow_succ]
    have hfac : ‖z - a‖ ≤ ‖z‖ + b := (norm_sub_le z a).trans (by linarith [Hb a (by simp)])
    have hrest := ih fun w hw => Hb w (by simp [hw])
    rw [mul_comm]
    exact mul_le_mul hrest hfac (norm_nonneg _) (by positivity)

/-! ## B. `N log N` eventually dominates `a N + b log N + c` -/

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : ln_le_id. `log x ≤ x` for `x > 0`. -/
theorem ln_le_id (x : ℝ) (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : INR_to_nat_up.
`T < toNat (up T)` for `T > 0`, with Coq's `up T = ⌊T⌋ + 1`. -/
theorem INR_to_nat_up (T : ℝ) (hT : 0 < T) : T < (((⌊T⌋ + 1).toNat : ℕ) : ℝ) := by
  have h0 : (0 : ℤ) ≤ ⌊T⌋ + 1 := by have := Int.floor_nonneg.2 hT.le; omega
  have : ((((⌊T⌋ + 1).toNat : ℕ) : ℤ) : ℝ) = ((⌊T⌋ + 1 : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg h0]
  rw [Int.cast_natCast] at this
  rw [this]; push_cast; exact Int.lt_floor_add_one T

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : eventually_dominates.
For `b ≥ 0`: `a M + b log M + c < M log M` for all large `M : ℕ`. -/
theorem eventually_dominates (a b c : ℝ) (hb : 0 ≤ b) :
    ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
      a * M + b * Real.log M + c < (M : ℝ) * Real.log M := by
  set T := max (Real.exp (a + b + 1)) (max (c + 1) 3)
  have hT1 : Real.exp (a + b + 1) ≤ T := le_max_left _ _
  have hTc : c + 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(⌊T⌋ + 1).toNat, fun M hM => ?_⟩
  have hMT : T < (M : ℝ) :=
    (INR_to_nat_up T (by linarith)).trans_le (by exact_mod_cast hM)
  have hMpos : (0 : ℝ) < M := by linarith
  have hlnlow : a + b + 1 ≤ Real.log M := by
    rw [← Real.log_exp (a + b + 1)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlnhigh := ln_le_id M hMpos
  have hbig : (M : ℝ) * (a + b + 1) ≤ M * Real.log M :=
    mul_le_mul_of_nonneg_left hlnlow hMpos.le
  have hbln : b * Real.log M ≤ b * M := mul_le_mul_of_nonneg_left hlnhigh hb
  nlinarith

/-- `eventually_dominates` as a `Filter.Eventually` statement. -/
theorem eventually_dominates_atTop (a b c : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ M : ℕ in atTop, a * M + b * Real.log M + c < (M : ℝ) * Real.log M := by
  obtain ⟨N0, h⟩ := eventually_dominates a b c hb
  exact eventually_atTop.2 ⟨N0, h⟩

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : Re_mul_RtoC. -/
theorem Re_mul_RtoC (b : ℂ) (s : ℝ) : (b * (s : ℂ)).re = b.re * s := by simp

/-! ## C. The zeros of `ξ` are unbounded -/

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : xi_zeros_unbounded_modulus.
For every `R0 > 0` some zero `z` of `ξ` has `R0 ≤ ‖z‖` (`XiFiniteFactor.xi_zeros_unbounded`,
which needs no `0 < R0`). -/
theorem xi_zeros_unbounded_modulus (R0 : ℝ) (_HR0 : 0 < R0) :
    ∃ z, XiC z = 0 ∧ R0 ≤ ‖z‖ :=
  XiFiniteFactor.xi_zeros_unbounded R0

/-- **The zero set of `ξ` is not bounded** (mathlib's `Bornology.IsBounded`). -/
theorem xi_zeros_not_bounded : ¬ Bornology.IsBounded {z : ℂ | XiC z = 0} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨z, hz, hRz⟩ := XiFiniteFactor.xi_zeros_unbounded (R + 1)
  have := hR hz
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-! ## D. A zero outside any finite list -/

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : maxmod_nonneg. -/
theorem maxmod_nonneg (l : List ℂ) : 0 ≤ maxmod l := by
  induction l with
  | nil => simp [maxmod]
  | cons a l ih => exact ih.trans (le_max_right _ _)

/-- ORACLE: spectral-theory/XiInfinitelyManyZeros.v : xi_zero_outside.
For every list `s` some zero of `ξ` is not in `s`. -/
theorem xi_zero_outside (s : List ℂ) : ∃ z, XiC z = 0 ∧ z ∉ s := by
  obtain ⟨z, hz, hm⟩ := xi_zeros_unbounded_modulus (maxmod s + 1)
    (by linarith [maxmod_nonneg s])
  exact ⟨z, hz, fun hin => by linarith [maxmod_ub s z hin]⟩

/-- No list contains every zero of `ξ`. -/
theorem xi_zeros_not_list : ¬ ∃ l : List ℂ, ∀ z, XiC z = 0 → z ∈ l := fun ⟨l, hl⟩ => by
  obtain ⟨z, hz, hn⟩ := xi_zero_outside l
  exact hn (hl z hz)

/-- The `Finset` form: some zero of `ξ` lies outside any finite set
(from `XiFiniteFactor.xi_zeros_infinite`). -/
theorem xi_zero_outside_finset (s : Finset ℂ) : ∃ z, XiC z = 0 ∧ z ∉ s :=
  XiFiniteFactor.xi_zeros_infinite.exists_notMem_finset s

/-- The zero found can be taken from any enumeration of the zeros (`XiZeroEnum.ZeroEnum`). -/
theorem xi_zero_outside_zeroEnum {rho : ℕ → ℂ} (h : XiZeroEnum.ZeroEnum rho) (s : List ℂ) :
    ∃ n, XiC (rho n) = 0 ∧ rho n ∉ s := by
  obtain ⟨z, hz, hn⟩ := xi_zero_outside s
  have hr : z ∈ Set.range rho := by rw [h.range_eq]; exact hz
  obtain ⟨n, rfl⟩ := hr
  exact ⟨n, hz, hn⟩

end TDLean.Spectral.XiInfinitelyManyZeros
