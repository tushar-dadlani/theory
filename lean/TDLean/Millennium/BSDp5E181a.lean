/-
  TDLean.Millennium.BSDp5E181a -- **BSD rank 1 for `E₁₈₁ : y² = x³ − 32761x`: the signed coefficient table
  of `aₙ(E₁₈₁) = cP 181 n` for `n ≤ 1104`** (choice-free).

  `tb181`: rows `(n, aₙ, jₙ)` for the 165 `n ≤ 1097` used by the certificate (66 with `aₙ < 0`, 99 with
  `aₙ > 0`; `jₙ` unused here). 18 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 276`), each value on the box `[−33, 33]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow181`**: `tbD tb181 n ≤ cP 181 n` for `2 ≤ n ≤ 1104`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- The rows `(n, aₙ, jₙ)` for `y² = x³ − 32761x`. -/
def tb181 : List (Nat × Int × Nat) :=
  [(5, -2, 0), (9, -3, 0), (13, 6, 0), (17, -2, 0), (25, -1, 0), (29, -10, 0), (37, -2, 0), (41, -10, 0),
   (45, 6, 0), (49, -7, 0), (53, -14, 0), (61, 10, 0), (65, -12, 0), (73, -6, 0), (81, 9, 0), (85, 4, 0),
   (89, -10, 0), (97, -18, 0), (101, -2, 0), (109, -6, 0), (113, 14, 0), (117, -18, 0), (121, -11, 0),
   (125, 12, 0), (137, -22, 0), (145, 20, 0), (149, -14, 0), (153, 6, 0), (157, -22, 0), (169, 23, 0),
   (173, 26, 0), (185, 4, 0), (193, -14, 0), (197, -2, 0), (205, 20, 0), (221, -12, 0), (225, 3, 0),
   (229, 30, 0), (233, 26, 0), (241, -30, 0), (245, 14, 0), (257, -2, 0), (261, 30, 0), (265, 28, 0),
   (269, 26, 0), (277, 18, 0), (281, 10, 0), (289, -13, 0), (293, 34, 0), (305, -20, 0), (313, 26, 0),
   (317, 22, 0), (325, -6, 0), (333, 6, 0), (337, 18, 0), (349, -10, 0), (353, 34, 0), (361, -19, 0),
   (365, 12, 0), (369, 30, 0), (373, 14, 0), (377, -60, 0), (389, -34, 0), (397, -38, 0), (401, 2, 0),
   (405, -18, 0), (409, 6, 0), (421, 30, 0), (425, 2, 0), (433, -34, 0), (441, 21, 0), (445, 20, 0),
   (449, -14, 0), (457, -42, 0), (461, 38, 0), (477, 42, 0), (481, -12, 0), (485, 36, 0), (493, 20, 0),
   (505, 4, 0), (509, -10, 0), (521, 22, 0), (529, -23, 0), (533, -60, 0), (541, 42, 0), (545, 12, 0),
   (549, -30, 0), (557, 38, 0), (565, -28, 0), (569, -26, 0), (577, 2, 0), (585, 36, 0), (593, 46, 0),
   (601, -10, 0), (605, 22, 0), (613, -34, 0), (617, 38, 0), (625, -19, 0), (629, 4, 0), (637, -42, 0),
   (641, -50, 0), (653, 26, 0), (657, 18, 0), (661, 50, 0), (673, 46, 0), (677, 2, 0), (685, 44, 0),
   (689, -84, 0), (697, 20, 0), (701, 10, 0), (709, 30, 0), (725, 10, 0), (729, -27, 0), (733, 54, 0),
   (745, 28, 0), (757, -18, 0), (761, -38, 0), (765, -12, 0), (769, 50, 0), (773, -34, 0), (785, 44, 0),
   (793, 60, 0), (797, 22, 0), (801, 30, 0), (809, -10, 0), (821, 50, 0), (829, -54, 0), (833, 14, 0),
   (841, 71, 0), (845, -46, 0), (853, 46, 0), (857, 58, 0), (865, -52, 0), (873, 54, 0), (877, 58, 0),
   (881, -50, 0), (901, 28, 0), (909, 6, 0), (925, 2, 0), (929, 46, 0), (937, 38, 0), (941, -58, 0),
   (949, -36, 0), (953, 26, 0), (961, -31, 0), (965, 28, 0), (977, 62, 0), (981, 18, 0), (985, 4, 0),
   (997, -62, 0), (1009, 30, 0), (1013, 46, 0), (1017, -42, 0), (1021, 22, 0), (1025, 10, 0), (1033, 6, 0),
   (1037, -20, 0), (1049, 10, 0), (1053, 54, 0), (1061, 62, 0), (1069, 26, 0), (1073, 20, 0),
   (1089, 33, 0), (1093, 66, 0), (1097, 58, 0)]

set_option maxRecDepth 100000 in
theorem sgnL0_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 i := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL1_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 16) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL2_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 32) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL3_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 48) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL4_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 64) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL5_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 80) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL6_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 96) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL7_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 112) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL8_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 208) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL14_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_181 : ∀ i, i < 16 → sgnL 181 (tbD tb181) 33 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_181 : ∀ i, i < 4 → sgnL 181 (tbD tb181) 33 (i + 272) := by decide +kernel

theorem sgnL_all181 : ∀ i, i < 276 → sgnL 181 (tbD tb181) 33 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_181 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_181 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_181 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_181 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_181 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_181 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  by_cases h6 : i < 112
  · have h := sgnL6_181 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h
  by_cases h7 : i < 128
  · have h := sgnL7_181 (i - 112) (by omega); rwa [show i - 112 + 112 = i by omega] at h
  by_cases h8 : i < 144
  · have h := sgnL8_181 (i - 128) (by omega); rwa [show i - 128 + 128 = i by omega] at h
  by_cases h9 : i < 160
  · have h := sgnL9_181 (i - 144) (by omega); rwa [show i - 144 + 144 = i by omega] at h
  by_cases h10 : i < 176
  · have h := sgnL10_181 (i - 160) (by omega); rwa [show i - 160 + 160 = i by omega] at h
  by_cases h11 : i < 192
  · have h := sgnL11_181 (i - 176) (by omega); rwa [show i - 176 + 176 = i by omega] at h
  by_cases h12 : i < 208
  · have h := sgnL12_181 (i - 192) (by omega); rwa [show i - 192 + 192 = i by omega] at h
  by_cases h13 : i < 224
  · have h := sgnL13_181 (i - 208) (by omega); rwa [show i - 208 + 208 = i by omega] at h
  by_cases h14 : i < 240
  · have h := sgnL14_181 (i - 224) (by omega); rwa [show i - 224 + 224 = i by omega] at h
  by_cases h15 : i < 256
  · have h := sgnL15_181 (i - 240) (by omega); rwa [show i - 240 + 240 = i by omega] at h
  by_cases h16 : i < 272
  · have h := sgnL16_181 (i - 256) (by omega); rwa [show i - 256 + 256 = i by omega] at h
  · have h := sgnL17_181 (i - 272) (by omega); rwa [show i - 272 + 272 = i by omega] at h

/-- **The signed table**: `tbD tb181 n ≤ cP 181 n` for `2 ≤ n ≤ 1104`. -/
theorem hlow181 : ∀ n, 2 ≤ n → n ≤ 4 * 276 → tbD tb181 n ≤ cP 181 n := fun n h2 hn =>
  hlowG 181 (tbD tb181) 33 276 (by decide) sgnL_all181 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow181' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow181
