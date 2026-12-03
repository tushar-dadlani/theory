/-
  TDLean.Millennium.BSDp5E53a -- **BSD rank 1 for `E₅₃ : y² = x³ − 2809x`: the sign table of
  `aₙ(E₅₃) = cP 53 n` for `n ≤ 320`** (choice-free).

  `tN53`: the 26 `n ≤ 320` with `aₙ(E₅₃) < 0`, at `−aₙ`. 5 `decide +kernel` blocks of residues
  `n = 4i + 1` (`i < 80`), each value on the box `[−17, 17]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hneg53`**: `cP 53 n ≥ −tN53 n` for `2 ≤ n ≤ 320`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
/-- `max(0, −aₙ)` for `y² = x³ − 2809x`, `n ≤ 320`. -/
def tN53 (n : Nat) : Nat :=
  if n = 9 then 3 else if n = 25 then 1 else if n = 29 then 10 else if n = 37 then 2 else
  if n = 41 then 10 else if n = 45 then 6 else if n = 49 then 7 else if n = 109 then 6 else
  if n = 113 then 14 else if n = 117 then 18 else if n = 121 then 11 else if n = 125 then 12 else
  if n = 145 then 20 else if n = 153 then 6 else if n = 157 then 22 else if n = 185 then 4 else
  if n = 197 then 2 else if n = 205 then 20 else if n = 233 then 26 else if n = 241 then 30 else
  if n = 245 then 14 else if n = 257 then 2 else if n = 269 then 26 else if n = 289 then 13 else
  if n = 293 then 34 else if n = 313 then 26 else 0

set_option maxRecDepth 100000 in
theorem sgnB0_53 : ∀ i, i < 16 → sgnG 53 tN53 17 (4 * i + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB1_53 : ∀ i, i < 16 → sgnG 53 tN53 17 (4 * (i + 16) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB2_53 : ∀ i, i < 16 → sgnG 53 tN53 17 (4 * (i + 32) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB3_53 : ∀ i, i < 16 → sgnG 53 tN53 17 (4 * (i + 48) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB4_53 : ∀ i, i < 16 → sgnG 53 tN53 17 (4 * (i + 64) + 1) := by decide +kernel

theorem sgn_all53 : ∀ i, i < 80 → sgnG 53 tN53 17 (4 * i + 1) := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnB0_53 i h0
  by_cases h1 : i < 32
  · have h := sgnB1_53 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnB2_53 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnB3_53 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  · have h := sgnB4_53 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h

/-- **The sign table**: `cP 53 n ≥ −tN53 n` for `2 ≤ n ≤ 320`. -/
theorem hneg53 : ∀ n, 2 ≤ n → n ≤ 4 * 80 → -((tN53 n : Nat) : Int) ≤ cP 53 n :=
  hnegG 53 tN53 17 80 (by decide) sgn_all53

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hneg53' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hneg53
