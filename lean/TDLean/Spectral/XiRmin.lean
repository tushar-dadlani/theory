/-
  TDLean.Spectral.XiRmin

  ORACLE: spectral-theory/XiRmin.v

  WHAT THE ROCQ FILE PROVES. With `LowSet x :≡ 0 ≤ x ∧ ∀ z, ξ z = 0 → x ≤ ‖z‖` (the
  non-negative lower bounds for the moduli of the zeros of `ξ`):
  * `LowSet_ne` (some lower bound exists, `XiZeroModulus.xi_zero_modulus_lower`) and
    `LowSet_bound` (`LowSet` is bounded above by the modulus of any zero,
    `XiInfinitelyManyZeros.xi_zero_outside`);
  * `rmin := sup LowSet` (Rocq: `completeness`; here `sSup`), `rmin_lub`;
  * `rmin_pos : 0 < rmin`, `rmin_le : ξ z = 0 → rmin ≤ ‖z‖`, `rmin_le_enum`.
  All 6 results and the definitions `LowSet`, `rmin` are ported with their names. Rocq's
  `bound E` is `BddAbove {x | E x}` and `is_lub E m` is `IsLUB {x | E x} m`.

  BEYOND ROCQ. `rmin` is the least modulus of a zero, and it is attained:
  `rmin_eq_sInf` (`rmin = sInf {‖z‖ | ξ z = 0}`), `rmin_eq_norm_xiEnum_zero`
  (`rmin = ‖xiEnum 0‖`, the first term of the modulus-sorted enumeration
  `XiZeroEnum.xiEnum`), `exists_zero_norm_eq_rmin` (some zero has modulus exactly `rmin`) and
  `two_lt_rmin` (`2 < rmin`, from `XiZeroModulus.xi_zero_modulus_gt_two`).

  FINDINGS. All true as stated, none vacuous. The header's framing ("a lower bound", positivity
  only) undersells it: the supremum of the lower bounds is a minimum, and `rmin > 2`. Nothing
  about where the zeros lie beyond `‖ρ‖ ≥ rmin > 2`; no numerical value of `rmin`
  (`≈ 14.13`) is proved. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiZeroModulus
import TDLean.Spectral.XiInfinitelyManyZeros

namespace TDLean.Spectral.XiRmin

open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroEnum (ZeroEnum xiEnum zeroEnum_xiEnum xiEnum_monotone)

/-- ORACLE (definition): spectral-theory/XiRmin.v : LowSet.
The non-negative lower bounds for the moduli of the zeros of `ξ`. -/
def LowSet (x : ℝ) : Prop := 0 ≤ x ∧ ∀ z, XiC z = 0 → x ≤ ‖z‖

/-- ORACLE: spectral-theory/XiRmin.v : LowSet_ne. -/
theorem LowSet_ne : ∃ x, LowSet x := by
  obtain ⟨r0, hr0, hall⟩ := XiZeroModulus.xi_zero_modulus_lower
  exact ⟨r0, hr0.le, hall⟩

/-- ORACLE: spectral-theory/XiRmin.v : LowSet_bound.
(Rocq `bound LowSet`: some real bounds `LowSet` above.) -/
theorem LowSet_bound : BddAbove {x | LowSet x} := by
  obtain ⟨z0, hz0, -⟩ := XiInfinitelyManyZeros.xi_zero_outside []
  exact ⟨‖z0‖, fun x hx => hx.2 z0 hz0⟩

/-- ORACLE (definition): spectral-theory/XiRmin.v : rmin.
The supremum of `LowSet` (Rocq: `completeness`). -/
noncomputable def rmin : ℝ := sSup {x | LowSet x}

/-- ORACLE: spectral-theory/XiRmin.v : rmin_lub. -/
theorem rmin_lub : IsLUB {x | LowSet x} rmin := by
  obtain ⟨x, hx⟩ := LowSet_ne
  exact isLUB_csSup ⟨x, hx⟩ LowSet_bound

/-- ORACLE: spectral-theory/XiRmin.v : rmin_pos. -/
theorem rmin_pos : 0 < rmin := by
  obtain ⟨r0, hr0, hall⟩ := XiZeroModulus.xi_zero_modulus_lower
  exact hr0.trans_le (rmin_lub.1 ⟨hr0.le, hall⟩)

/-- ORACLE: spectral-theory/XiRmin.v : rmin_le. -/
theorem rmin_le (z : ℂ) (hz : XiC z = 0) : rmin ≤ ‖z‖ :=
  rmin_lub.2 fun _ hx => hx.2 z hz

/-- ORACLE: spectral-theory/XiRmin.v : rmin_le_enum.
Every term of a sequence of zeros of `ξ` has modulus `≥ rmin`. -/
theorem rmin_le_enum (rho : ℕ → ℂ) (hz : ∀ n, XiC (rho n) = 0) (n : ℕ) : rmin ≤ ‖rho n‖ :=
  rmin_le _ (hz n)

/-! ## Beyond Rocq: `rmin` is the least modulus of a zero, attained, and `> 2` -/

/-- `rmin` is the norm of the first term of the modulus-sorted enumeration `xiEnum`. -/
theorem rmin_eq_norm_xiEnum_zero : rmin = ‖xiEnum 0‖ := by
  have h0 : XiC (xiEnum 0) = 0 := XiZeroModulus.enum_term_is_zero _ zeroEnum_xiEnum 0
  refine le_antisymm (rmin_le _ h0) (rmin_lub.1 ⟨norm_nonneg _, fun z hz => ?_⟩)
  obtain ⟨n, rfl⟩ : z ∈ Set.range xiEnum := by rw [zeroEnum_xiEnum.range_eq]; exact hz
  exact xiEnum_monotone (Nat.zero_le n)

/-- **Some zero of `ξ` has modulus exactly `rmin`.** -/
theorem exists_zero_norm_eq_rmin : ∃ z, XiC z = 0 ∧ ‖z‖ = rmin :=
  ⟨xiEnum 0, XiZeroModulus.enum_term_is_zero _ zeroEnum_xiEnum 0, rmin_eq_norm_xiEnum_zero.symm⟩

/-- **`rmin = min {‖z‖ | ξ z = 0}`** (as `sInf`). -/
theorem rmin_eq_sInf : rmin = sInf ((fun z : ℂ => ‖z‖) '' {z | XiC z = 0}) := by
  obtain ⟨z0, hz0, hn⟩ := exists_zero_norm_eq_rmin
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨_, z0, hz0, rfl⟩ fun _ ⟨z, hz, he⟩ => he ▸ rmin_le z hz
  · exact hn ▸ csInf_le ⟨0, fun _ ⟨_, _, he⟩ => he ▸ norm_nonneg _⟩ ⟨z0, hz0, rfl⟩

/-- **`2 < rmin`**: every zero of `ξ` has modulus `> 2`, and the minimum is attained. -/
theorem two_lt_rmin : 2 < rmin := by
  obtain ⟨z0, hz0, hn⟩ := exists_zero_norm_eq_rmin
  exact hn ▸ XiZeroModulus.xi_zero_modulus_gt_two z0 hz0

/-- The hypothesis `Hlow` of the Hadamard chain, in the strengthened form `rmin ≤ ‖ρₙ‖`, holds
for every `ZeroEnum`. -/
theorem rmin_le_zeroEnum {rho : ℕ → ℂ} (h : ZeroEnum rho) (n : ℕ) : rmin ≤ ‖rho n‖ :=
  rmin_le_enum rho (XiZeroModulus.enum_term_is_zero rho h) n

end TDLean.Spectral.XiRmin
