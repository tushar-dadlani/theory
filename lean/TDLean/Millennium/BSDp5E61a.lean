/-
  TDLean.Millennium.BSDp5E61a -- **BSD rank 1 for `E₆₁ : y² = x³ − 3721x`: the signed coefficient table
  of `aₙ(E₆₁) = cP 61 n` for `n ≤ 444`** (choice-free).

  `tb61`: rows `(n, aₙ, jₙ)` for the 40 `n ≤ 433` used by the certificate (38 with `aₙ < 0`, 2 with
  `aₙ > 0`; `jₙ` is the shift of `BSDp5Gen3.hd3`). 7 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 111`), each value on the box `[−21, 21]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow61`**: `tbD tb61 n ≤ cP 61 n` for `2 ≤ n ≤ 444`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- The rows `(n, aₙ, jₙ)` for `y² = x³ − 3721x`. -/
def tb61 : List (Nat × Int × Nat) :=
  [(5, -2, 2), (9, -3, 1), (13, 6, 1), (17, -2, 0), (25, -1, 0), (29, 10, 0), (49, -7, 0), (53, -14, 0),
   (65, -12, 0), (73, -6, 0), (89, -10, 0), (113, -14, 0), (117, -18, 0), (121, -11, 0), (137, -22, 0),
   (145, -20, 0), (157, -22, 0), (185, -4, 0), (197, -2, 0), (205, -20, 0), (221, -12, 0), (233, -26, 0),
   (241, -30, 0), (261, -30, 0), (269, -26, 0), (281, -10, 0), (289, -13, 0), (293, -34, 0), (313, -26, 0),
   (325, -6, 0), (333, -6, 0), (337, -18, 0), (361, -19, 0), (369, -30, 0), (373, -14, 0), (397, -38, 0),
   (401, -2, 0), (405, -18, 0), (421, -30, 0), (433, -34, 0)]

set_option maxRecDepth 100000 in
theorem sgnL0_61 : ∀ i, i < 16 → sgnL 61 (tbD tb61) 21 i := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL1_61 : ∀ i, i < 16 → sgnL 61 (tbD tb61) 21 (i + 16) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL2_61 : ∀ i, i < 16 → sgnL 61 (tbD tb61) 21 (i + 32) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL3_61 : ∀ i, i < 16 → sgnL 61 (tbD tb61) 21 (i + 48) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL4_61 : ∀ i, i < 16 → sgnL 61 (tbD tb61) 21 (i + 64) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL5_61 : ∀ i, i < 16 → sgnL 61 (tbD tb61) 21 (i + 80) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL6_61 : ∀ i, i < 15 → sgnL 61 (tbD tb61) 21 (i + 96) := by decide +kernel

theorem sgnL_all61 : ∀ i, i < 111 → sgnL 61 (tbD tb61) 21 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_61 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_61 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_61 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_61 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_61 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_61 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  · have h := sgnL6_61 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h

/-- **The signed table**: `tbD tb61 n ≤ cP 61 n` for `2 ≤ n ≤ 444`. -/
theorem hlow61 : ∀ n, 2 ≤ n → n ≤ 4 * 111 → tbD tb61 n ≤ cP 61 n := fun n h2 hn =>
  hlowG 61 (tbD tb61) 21 111 (by decide) sgnL_all61 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow61' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow61
