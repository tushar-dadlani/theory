/-
  TDLean.Millennium.BSDp5E37a -- **BSD rank 1 for `E₃₇ : y² = x³ − 1369x`: the sign table of
  `aₙ(E₃₇) = cP 37 n` for `n ≤ 204`** (choice-free).

  `tN37`: the nineteen `n ≤ 204` with `aₙ(E₃₇) < 0`, at `−aₙ`. Four `decide +kernel` blocks of residues
  `n = 4i + 1` (`i < 51`), each value on the box `[−16, 16]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hneg37`**: `cP 37 n ≥ −tN37 n` for `2 ≤ n ≤ 204`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- `max(0, −aₙ)` for `y² = x³ − 1369x`, `n ≤ 204`. -/
def tN37 (n : Nat) : Nat :=
  if n = 9 then 3 else if n = 13 then 6 else if n = 17 then 2 else if n = 25 then 1 else if n = 45 then 6
  else if n = 49 then 7 else if n = 65 then 12 else if n = 73 then 6 else if n = 85 then 4
  else if n = 89 then 10 else if n = 97 then 18 else if n = 101 then 2 else if n = 109 then 6
  else if n = 121 then 11 else if n = 125 then 12 else if n = 137 then 22 else if n = 173 then 26
  else if n = 181 then 18 else if n = 197 then 2 else 0

set_option maxRecDepth 100000 in
theorem sgnB0_37 : ∀ i, i < 16 → sgnG 37 tN37 16 (4 * i + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB1_37 : ∀ i, i < 16 → sgnG 37 tN37 16 (4 * (i + 16) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB2_37 : ∀ i, i < 16 → sgnG 37 tN37 16 (4 * (i + 32) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB3_37 : ∀ i, i < 3 → sgnG 37 tN37 16 (4 * (i + 48) + 1) := by decide +kernel

theorem sgn_all37 : ∀ i, i < 51 → sgnG 37 tN37 16 (4 * i + 1) := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnB0_37 i h0
  by_cases h1 : i < 32
  · have h := sgnB1_37 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnB2_37 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  · have h := sgnB3_37 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h

/-- **The sign table**: `cP 37 n ≥ −tN37 n` for `2 ≤ n ≤ 204`. -/
theorem hneg37 : ∀ n, 2 ≤ n → n ≤ 4 * 51 → -((tN37 n : Nat) : Int) ≤ cP 37 n :=
  hnegG 37 tN37 16 51 (by decide) sgn_all37

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hneg37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hneg37
