/-
  TDLean.Millennium.BSDp5E293a -- **BSD rank 1 for `E₂₉₃ : y² = x³ − 85849x`: the signed coefficient table
  of `aₙ(E₂₉₃) = cP 293 n` for `n ≤ 1552`** (choice-free).

  `tb293`: rows `(n, aₙ, jₙ)` for the 225 `n ≤ 1549` used by the certificate (120 with `aₙ < 0`, 105 with
  `aₙ > 0`; `jₙ` unused here; `tb293` and blocks 0–12 in `BSDp5E293a0`). 25 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 388`), each value on the box `[−39, 39]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow293`**: `tbD tb293 n ≤ cP 293 n` for `2 ≤ n ≤ 1552`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E293a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL13_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 208) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL14_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 320) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL21_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 352) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL23_293 : ∀ i, i < 16 → sgnL 293 (tbD tb293) 39 (i + 368) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL24_293 : ∀ i, i < 4 → sgnL 293 (tbD tb293) 39 (i + 384) := by decide +kernel

theorem sgnL_all293 : ∀ i, i < 388 → sgnL 293 (tbD tb293) 39 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_293 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_293 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_293 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_293 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_293 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_293 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  by_cases h6 : i < 112
  · have h := sgnL6_293 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h
  by_cases h7 : i < 128
  · have h := sgnL7_293 (i - 112) (by omega); rwa [show i - 112 + 112 = i by omega] at h
  by_cases h8 : i < 144
  · have h := sgnL8_293 (i - 128) (by omega); rwa [show i - 128 + 128 = i by omega] at h
  by_cases h9 : i < 160
  · have h := sgnL9_293 (i - 144) (by omega); rwa [show i - 144 + 144 = i by omega] at h
  by_cases h10 : i < 176
  · have h := sgnL10_293 (i - 160) (by omega); rwa [show i - 160 + 160 = i by omega] at h
  by_cases h11 : i < 192
  · have h := sgnL11_293 (i - 176) (by omega); rwa [show i - 176 + 176 = i by omega] at h
  by_cases h12 : i < 208
  · have h := sgnL12_293 (i - 192) (by omega); rwa [show i - 192 + 192 = i by omega] at h
  by_cases h13 : i < 224
  · have h := sgnL13_293 (i - 208) (by omega); rwa [show i - 208 + 208 = i by omega] at h
  by_cases h14 : i < 240
  · have h := sgnL14_293 (i - 224) (by omega); rwa [show i - 224 + 224 = i by omega] at h
  by_cases h15 : i < 256
  · have h := sgnL15_293 (i - 240) (by omega); rwa [show i - 240 + 240 = i by omega] at h
  by_cases h16 : i < 272
  · have h := sgnL16_293 (i - 256) (by omega); rwa [show i - 256 + 256 = i by omega] at h
  by_cases h17 : i < 288
  · have h := sgnL17_293 (i - 272) (by omega); rwa [show i - 272 + 272 = i by omega] at h
  by_cases h18 : i < 304
  · have h := sgnL18_293 (i - 288) (by omega); rwa [show i - 288 + 288 = i by omega] at h
  by_cases h19 : i < 320
  · have h := sgnL19_293 (i - 304) (by omega); rwa [show i - 304 + 304 = i by omega] at h
  by_cases h20 : i < 336
  · have h := sgnL20_293 (i - 320) (by omega); rwa [show i - 320 + 320 = i by omega] at h
  by_cases h21 : i < 352
  · have h := sgnL21_293 (i - 336) (by omega); rwa [show i - 336 + 336 = i by omega] at h
  by_cases h22 : i < 368
  · have h := sgnL22_293 (i - 352) (by omega); rwa [show i - 352 + 352 = i by omega] at h
  by_cases h23 : i < 384
  · have h := sgnL23_293 (i - 368) (by omega); rwa [show i - 368 + 368 = i by omega] at h
  · have h := sgnL24_293 (i - 384) (by omega); rwa [show i - 384 + 384 = i by omega] at h

/-- **The signed table**: `tbD tb293 n ≤ cP 293 n` for `2 ≤ n ≤ 1552`. -/
theorem hlow293 : ∀ n, 2 ≤ n → n ≤ 4 * 388 → tbD tb293 n ≤ cP 293 n := fun n h2 hn =>
  hlowG 293 (tbD tb293) 39 388 (by decide) sgnL_all293 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow293' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow293
