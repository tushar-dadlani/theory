import TDLean.Millennium.BSDQGauss4

/-!
# Quartic twists: the conductor `N_D` and the root number `ε_D`, computably, choice-free

From the Gauss-sum identity `gaussD` the self-dual table of `E_D : y² = x³ − Dx` (`D ≠ 0`, `|D|`
fourth-power-free) is determined by the 2-adic data `e = v₂(D)`, `a = [D<0] + #{ℓ ≡ 3 (4)}` mod 2, the
odd radical `r` (with `c ≡ r⁻¹ ≡ r` mod `2^t`), and the odd character values `ω' = Λ(i) = ±1`,
`W₁ = Λ(1 + i)` (`W₁² = ω'`, `LD_W1`). The orbit identities (checked numerically for all 96 parameter
tuples, `scripts/explore/cm/quartic_two_adic.py`) give:

* `K = 2` exactly when `(e, a) ∈ {(0, 0), (2, 1)}`, else `K = 1`;
* `N_D = 2^{a₂} r²` with `a₂ = 5` (`K = 2`), `6` (`K = 1`, `e` even), `8` (`e` odd) (`ND`);
* `ε_D = s(r)(Re W₁ + Im W₁)` for `K = 2`, `s(r) ω'` for `(e, a) ∈ {(0,1), (2,0)}`, and
  `∓ s(r)` for `e` odd (`epsD`), where `s(r) = ±1` according as `r ≡ ±1 (mod 4)`.

`epsD_pm` : `ε_D ∈ {±1}` for every admissible `D`. Kernel-checked values (`decide +kernel`):
`D = 1` : `N = 32`, `ε = +1`; `D = −1` : `N = 64`, `ε = +1`; `D = 4` : `N = 64`, `ε = +1`;
`D = ±2` : `N = 256`, `ε = ∓1`; and agreement with the classical root numbers (parity of the rank)
for `|D| ≤ 20` (`eps_table`).

This file only fixes the *values*; the functional equation `Λ_D(2 − w) = ε_D Λ_D(w)` itself is not
proved here.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT

/-- `K = 2` (the self-dual table lives on even coefficients). -/
def K2 (D : ℤ) : Bool := (eD D == 0 && aD D == 0) || (eD D == 2 && aD D == 1)

/-- The 2-adic exponent `a₂` of the conductor. -/
def a2D (D : ℤ) : ℕ := if K2 D then 5 else if eD D % 2 = 0 then 6 else 8

/-- **The conductor** `N_D = 2^{a₂} r²`. -/
def ND (D : ℤ) : ℕ := 2 ^ a2D D * (rD D * rD D)

/-- `s(r) = ±1` for `r ≡ ±1 (mod 4)`. -/
def sgn4 (r : ℕ) : ℤ := if r % 4 = 1 then 1 else -1

/-- **The root number** `ε_D`. -/
def epsD (D : ℤ) : ℤ :=
  let s := sgn4 (rD D)
  if K2 D then s * ((LD D 1 1).re + (LD D 1 1).im)
  else if eD D % 2 = 0 then s * (LD D 0 1).re
  else if aD D = 0 then (if eD D = 1 then -s else s)
  else (if eD D = 1 then s else -s)

theorem sgn4_pm (r : ℕ) : sgn4 r = 1 ∨ sgn4 r = -1 := by
  unfold sgn4; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isU_W : ∀ c, c < 5 → (iU17 c * iU17 c = 1 ∨ iU17 c * iU17 c = -1) →
    ((iU17 c).re + (iU17 c).im = 1 ∨ (iU17 c).re + (iU17 c).im = -1) := by decide +kernel

theorem pm_mul {s x : ℤ} (hs : s = 1 ∨ s = -1) (hx : x = 1 ∨ x = -1) : s * x = 1 ∨ s * x = -1 := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl <;> decide

/-- `ε_D = ±1`. -/
theorem epsD_pm {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    epsD D = 1 ∨ epsD D = -1 := by
  have hs := sgn4_pm (rD D)
  unfold epsD
  simp only
  split
  · refine pm_mul hs ?_
    obtain ⟨c, hc⟩ := LD_unit D 1 1
    obtain ⟨c', hc', ec⟩ := iU_red c
    have hw := LD_W1 hD0 hfree
    rw [hc, ec] at hw ⊢
    refine isU_W c' hc' ?_
    rw [hw]
    rcases LD_i hD0 hfree with h | h
    · exact Or.inl h
    · exact Or.inr h
  · split
    · refine pm_mul hs ?_
      rcases LD_i hD0 hfree with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr rfl
    · rcases hs with h | h <;> rw [h] <;> split <;> split <;> decide

/-! ## Kernel-checked values -/

theorem ND_one : ND 1 = 32 := by decide +kernel
theorem epsD_one : epsD 1 = 1 := by decide +kernel
theorem ND_neg_one : ND (-1) = 64 := by decide +kernel
theorem epsD_neg_one : epsD (-1) = 1 := by decide +kernel
theorem ND_four : ND 4 = 64 := by decide +kernel
theorem epsD_four : epsD 4 = 1 := by decide +kernel
theorem ND_two : ND 2 = 256 ∧ ND (-2) = 256 := by decide +kernel
theorem epsD_two : epsD 2 = -1 ∧ epsD (-2) = 1 := by decide +kernel

/-- The classical table (numerical theta FE, `scripts/explore/cm/quartic_fe.py 20`): `(D, N_D, ε_D)` for
every fourth-power-free `0 < |D| ≤ 20`. -/
def classicalTable : List (ℤ × ℕ × ℤ) :=
  [((-20), 800, (-1)), ((-19), 11552, (-1)), ((-18), 2304, (-1)), ((-17), 18496, 1), ((-15), 7200, (-1)), ((-14), 12544, 1), ((-13), 10816, (-1)), ((-12), 576, 1), ((-11), 3872, 1), ((-10), 6400, 1), ((-9), 576, (-1)), ((-8), 256, (-1)), ((-7), 1568, 1), ((-6), 2304, 1), ((-5), 1600, (-1)), ((-4), 32, 1), ((-3), 288, (-1)), ((-2), 256, 1), ((-1), 64, 1), (1, 32, 1), (2, 256, (-1)), (3, 576, 1), (4, 64, 1), (5, 800, (-1)), (6, 2304, (-1)), (7, 3136, (-1)), (8, 256, 1), (9, 288, 1), (10, 6400, (-1)), (11, 7744, 1), (12, 288, (-1)), (13, 5408, 1), (14, 12544, (-1)), (15, 14400, (-1)), (17, 9248, 1), (18, 2304, 1), (19, 23104, 1), (20, 1600, (-1))]

/-- `N_D` and `ε_D` agree with the classical conductors and root numbers for `|D| ≤ 20`. -/
theorem eps_table : classicalTable.all (fun t => ND t.1 == t.2.1 && epsD t.1 == t.2.2) = true := by
  decide +kernel

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.epsD_pm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.epsD_pm
