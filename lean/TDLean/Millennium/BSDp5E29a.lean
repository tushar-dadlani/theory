/-
  TDLean.Millennium.BSDp5E29a -- **BSD rank 1 for `E₂₉ : y² = x³ − 841x`: the sign table of
  `aₙ(E₂₉) = cP 29 n` for `n ≤ 204`** (choice-free).

  `tN29`: the sixteen `n ≤ 204` with `aₙ(E₂₉) < 0`, at `−aₙ`. Four `decide +kernel` blocks of residues
  `n = 4i + 1` (`i < 51`), each value on the box `[−16, 16]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hneg29`**: `cP 29 n ≥ −tN29 n` for `2 ≤ n ≤ 204`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- `max(0, −aₙ)` for `y² = x³ − 841x`, `n ≤ 204`. -/
def tN29 (n : Nat) : Nat :=
  if n = 5 then 2 else if n = 9 then 3 else if n = 17 then 2 else if n = 25 then 1 else if n = 41 then 10
  else if n = 49 then 7 else if n = 65 then 12 else if n = 89 then 10 else if n = 97 then 18
  else if n = 117 then 18 else if n = 121 then 11 else if n = 157 then 22 else if n = 173 then 26
  else if n = 181 then 18 else if n = 185 then 4 else if n = 197 then 2 else 0

set_option maxRecDepth 100000 in
theorem sgnB0_29 : ∀ i, i < 16 → sgnG 29 tN29 16 (4 * i + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB1_29 : ∀ i, i < 16 → sgnG 29 tN29 16 (4 * (i + 16) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB2_29 : ∀ i, i < 16 → sgnG 29 tN29 16 (4 * (i + 32) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB3_29 : ∀ i, i < 3 → sgnG 29 tN29 16 (4 * (i + 48) + 1) := by decide +kernel

theorem sgn_all29 : ∀ i, i < 51 → sgnG 29 tN29 16 (4 * i + 1) := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnB0_29 i h0
  by_cases h1 : i < 32
  · have h := sgnB1_29 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnB2_29 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  · have h := sgnB3_29 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h

/-- **The sign table**: `cP 29 n ≥ −tN29 n` for `2 ≤ n ≤ 204`. -/
theorem hneg29 : ∀ n, 2 ≤ n → n ≤ 4 * 51 → -((tN29 n : Nat) : Int) ≤ cP 29 n :=
  hnegG 29 tN29 16 51 (by decide) sgn_all29

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hneg29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hneg29
