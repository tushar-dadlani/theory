/-
  TDLean.Millennium.BSDp5E101a -- **BSD rank 1 for `E₁₀₁ : y² = x³ − 10201x`: the signed coefficient table
  of `aₙ(E₁₀₁) = cP 101 n` for `n ≤ 804`** (choice-free).

  `tb101`: rows `(n, aₙ, jₙ)` for the 73 `n ≤ 797` used by the certificate (69 with `aₙ < 0`, 4 with
  `aₙ > 0`; `jₙ` is the shift of `BSDp5Gen3.hd3`). 13 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 201`), each value on the box `[−28, 28]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow101`**: `tbD tb101 n ≤ cP 101 n` for `2 ≤ n ≤ 804`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- The rows `(n, aₙ, jₙ)` for `y² = x³ − 10201x`. -/
def tb101 : List (Nat × Int × Nat) :=
  [(5, -2, 2), (9, -3, 1), (13, 6, 2), (17, 2, 2), (25, -1, 1), (29, 10, 1), (37, -2, 0), (41, -10, 0),
   (45, 6, 0), (49, -7, 0), (53, -14, 0), (65, -12, 0), (85, -4, 0), (89, -10, 0), (109, -6, 0),
   (117, -18, 0), (121, -11, 0), (137, -22, 0), (145, -20, 0), (149, -14, 0), (153, -6, 0), (181, -18, 0),
   (193, -14, 0), (197, -2, 0), (229, -30, 0), (257, -2, 0), (261, -30, 0), (289, -13, 0), (305, -20, 0),
   (313, -26, 0), (325, -6, 0), (337, -18, 0), (353, -34, 0), (361, -19, 0), (365, -12, 0), (397, -38, 0),
   (401, -2, 0), (405, -18, 0), (409, -6, 0), (425, -2, 0), (433, -34, 0), (449, -14, 0), (457, -42, 0),
   (461, -38, 0), (481, -12, 0), (485, -36, 0), (509, -10, 0), (521, -22, 0), (529, -23, 0), (533, -60, 0),
   (541, -42, 0), (549, -30, 0), (565, -28, 0), (577, -2, 0), (593, -46, 0), (625, -19, 0), (629, -4, 0),
   (637, -42, 0), (641, -50, 0), (653, -26, 0), (657, -18, 0), (677, -2, 0), (689, -84, 0), (697, -20, 0),
   (701, -10, 0), (709, -30, 0), (725, -10, 0), (729, -27, 0), (733, -54, 0), (761, -38, 0), (769, -50, 0),
   (785, -44, 0), (797, -22, 0)]

set_option maxRecDepth 100000 in
theorem sgnL0_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 i := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL1_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 16) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL2_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 32) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL3_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 48) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL4_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 64) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL5_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 80) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL6_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 96) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL7_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 112) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL8_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_101 : ∀ i, i < 16 → sgnL 101 (tbD tb101) 28 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_101 : ∀ i, i < 9 → sgnL 101 (tbD tb101) 28 (i + 192) := by decide +kernel

theorem sgnL_all101 : ∀ i, i < 201 → sgnL 101 (tbD tb101) 28 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_101 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_101 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_101 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_101 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_101 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_101 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  by_cases h6 : i < 112
  · have h := sgnL6_101 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h
  by_cases h7 : i < 128
  · have h := sgnL7_101 (i - 112) (by omega); rwa [show i - 112 + 112 = i by omega] at h
  by_cases h8 : i < 144
  · have h := sgnL8_101 (i - 128) (by omega); rwa [show i - 128 + 128 = i by omega] at h
  by_cases h9 : i < 160
  · have h := sgnL9_101 (i - 144) (by omega); rwa [show i - 144 + 144 = i by omega] at h
  by_cases h10 : i < 176
  · have h := sgnL10_101 (i - 160) (by omega); rwa [show i - 160 + 160 = i by omega] at h
  by_cases h11 : i < 192
  · have h := sgnL11_101 (i - 176) (by omega); rwa [show i - 176 + 176 = i by omega] at h
  · have h := sgnL12_101 (i - 192) (by omega); rwa [show i - 192 + 192 = i by omega] at h

/-- **The signed table**: `tbD tb101 n ≤ cP 101 n` for `2 ≤ n ≤ 804`. -/
theorem hlow101 : ∀ n, 2 ≤ n → n ≤ 4 * 201 → tbD tb101 n ≤ cP 101 n := fun n h2 hn =>
  hlowG 101 (tbD tb101) 28 201 (by decide) sgnL_all101 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow101' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow101
