/-
  TDLean.Spectral.XiZeroModulus

  ORACLE: spectral-theory/XiZeroModulus.v

  WHAT THE ROCQ FILE PROVES. With `minmod l d` the minimum of `d` and the moduli of the
  entries of a finite list (`minmod_pos`, `minmod_le_in`, `minmod_le_default`,
  `Rmin_pos_both`):
  * `xi_zero_modulus_lower`: `∃ r0 > 0, ∀ z, ξ z = 0 → r0 ≤ ‖z‖`, from
    `XiZeroCount.xi_zero_count` at `R_c = 8` (the finitely many zeros in `‖z‖ < R_j` form a
    list of nonzero points; take the smaller of their least modulus and `R_j`);
  * `enum_term_is_zero`: every term of a `ZeroEnum` is a zero of `ξ`;
  * `enum_modulus_lower`: `∃ r0 > 0, ∀ n, r0 ≤ ‖rho n‖` for every `ZeroEnum rho`.
  All 8 results and the definition `minmod` are ported with their names; the proof of
  `xi_zero_modulus_lower` is the Rocq one.

  BEYOND ROCQ. The constant the Rocq header says it cannot reach is in the repository:
  `XiHlow` (no numerics on the low zeros, only `Tgb 3 < 1/12`) gives `r0 = 1` and better:
  `xi_zero_modulus_gt_two` (every zero has `‖z‖ > 2`), `enum_modulus_gt_two` and
  `enum_Hlow` (the literal `Hlow : ∀ n, 1 ≤ ‖rho n‖` for every `ZeroEnum rho`), and
  `xi_zero_modulus_lower_FE` for `TDLean.FE.xi`.

  FINDINGS. True as stated, nothing vacuous. The header's claims that `r0 = 1` "needs the
  low-box numerics" and that `Hlow` is discharged by no file are superseded: `XiHlow` proves
  `1 ≤ ‖ρ‖` (and here `2 < ‖ρ‖`) from an elementary bound on the theta tail, so the 18-file
  refactor the footer prices is unnecessary. Nothing about where the zeros lie beyond
  `‖ρ‖ > 2`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.XiZeroEnum
import TDLean.Spectral.XiHlow

namespace TDLean.Spectral.XiZeroModulus

open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)

/-! ## Part A — minimum modulus over a finite list, with a default -/

/-- ORACLE (definition): spectral-theory/XiZeroModulus.v : minmod.
`min (d, ‖c₁‖, …, ‖cₖ‖)`. -/
noncomputable def minmod : List ℂ → ℝ → ℝ
  | [], d => d
  | c :: t, d => min ‖c‖ (minmod t d)

/-- ORACLE: spectral-theory/XiZeroModulus.v : Rmin_pos_both. -/
theorem Rmin_pos_both (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < min x y := lt_min hx hy

/-- ORACLE: spectral-theory/XiZeroModulus.v : minmod_pos. -/
theorem minmod_pos (l : List ℂ) (d : ℝ) (hd : 0 < d) (h : ∀ c ∈ l, 0 < ‖c‖) :
    0 < minmod l d := by
  induction l with
  | nil => exact hd
  | cons a l ih =>
    exact Rmin_pos_both _ _ (h a (by simp)) (ih fun c hc => h c (by simp [hc]))

/-- ORACLE: spectral-theory/XiZeroModulus.v : minmod_le_in. -/
theorem minmod_le_in (l : List ℂ) (d : ℝ) (c : ℂ) (hc : c ∈ l) : minmod l d ≤ ‖c‖ := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hc)

/-- ORACLE: spectral-theory/XiZeroModulus.v : minmod_le_default. -/
theorem minmod_le_default (l : List ℂ) (d : ℝ) : minmod l d ≤ d := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (min_le_right _ _).trans ih

/-! ## Part B — the lower bound -/

/-- ORACLE: spectral-theory/XiZeroModulus.v : xi_zero_modulus_lower.
The zeros of `ξ` are bounded away from `0` (Rocq proof: `xi_zero_count 8`). -/
theorem xi_zero_modulus_lower : ∃ r0 : ℝ, 0 < r0 ∧ ∀ z, XiC z = 0 → r0 ≤ ‖z‖ := by
  obtain ⟨l, Rj, HRj0, -, -, Hin, -, Hcomp, -, -⟩ := XiZeroCount.xi_zero_count 8 (by norm_num)
  refine ⟨minmod l Rj, minmod_pos l Rj HRj0 fun c hc => (Hin c hc).1, fun z hz => ?_⟩
  rcases lt_or_ge ‖z‖ Rj with hlt | hge
  · exact minmod_le_in l Rj z (Hcomp z hlt hz)
  · exact (minmod_le_default l Rj).trans hge

/-! ## Part C — for the terms of an enumeration -/

/-- ORACLE: spectral-theory/XiZeroModulus.v : enum_term_is_zero. -/
theorem enum_term_is_zero (rho : ℕ → ℂ) (h : ZeroEnum rho) (n : ℕ) : XiC (rho n) = 0 :=
  XiZeroEnum.enum_is_zero rho h (rho n) (n + 1) (XiZeroEnum.mem_takeN.2 ⟨n, by omega, rfl⟩)

/-- ORACLE: spectral-theory/XiZeroModulus.v : enum_modulus_lower. -/
theorem enum_modulus_lower (rho : ℕ → ℂ) (h : ZeroEnum rho) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ n, r0 ≤ ‖rho n‖ := by
  obtain ⟨r0, hr0, hall⟩ := xi_zero_modulus_lower
  exact ⟨r0, hr0, fun n => hall _ (enum_term_is_zero rho h n)⟩

/-! ## Beyond Rocq: the explicit constant (`XiHlow`) -/

/-- **Every zero of `ξ` has `‖z‖ > 2`**, so `r0 = 2` works (any `r0 ≤ 2`). -/
theorem xi_zero_modulus_gt_two (z : ℂ) (hz : XiC z = 0) : 2 < ‖z‖ := by
  by_contra h
  exact XiHlow.xi_no_zero_disk_two z (not_lt.1 h) hz

/-- `xi_zero_modulus_lower` with the explicit witness `r0 = 2`. -/
theorem xi_zero_modulus_lower_two : ∀ z, XiC z = 0 → (2 : ℝ) ≤ ‖z‖ := fun z hz =>
  (xi_zero_modulus_gt_two z hz).le

/-- The same for the repository's `TDLean.FE.xi`. -/
theorem xi_zero_modulus_lower_FE (z : ℂ) (hz : TDLean.FE.xi z = 0) : 2 < ‖z‖ :=
  XiHlow.xi_zero_norm_gt_two z hz

/-- Every term of an enumeration has modulus `> 2`. -/
theorem enum_modulus_gt_two (rho : ℕ → ℂ) (h : ZeroEnum rho) (n : ℕ) : 2 < ‖rho n‖ :=
  xi_zero_modulus_gt_two _ (enum_term_is_zero rho h n)

/-- **The Hadamard chain's `Hlow` holds for every enumeration**, with the literal `1`. -/
theorem enum_Hlow (rho : ℕ → ℂ) (h : ZeroEnum rho) (n : ℕ) : 1 ≤ ‖rho n‖ := by
  linarith [enum_modulus_gt_two rho h n]

end TDLean.Spectral.XiZeroModulus
