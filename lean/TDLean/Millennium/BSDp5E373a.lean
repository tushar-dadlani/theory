/-
  TDLean.Millennium.BSDp5E373a -- **BSD rank 1 for `E₃₇₃ : y² = x³ − 139129x`: the signed coefficient table
  of `aₙ(E₃₇₃) = cP 373 n` for `n ≤ 1904`** (choice-free).

  `tb373`: rows `(n, aₙ, jₙ)` for the 274 `n ≤ 1901` used by the certificate (`tb373` in `BSDp5E373a0`, blocks 0–22 in `BSDp5E373a0`–`a2`; 131 with `aₙ < 0`, 143 with
  `aₙ > 0`; `jₙ` unused here). 30 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 476`), each value on the box `[−43, 43]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow373`**: `tbD tb373 n ≤ cP 373 n` for `2 ≤ n ≤ 1904`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E373a2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL23_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 368) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL24_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 384) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL25_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 400) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL26_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 416) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL27_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 432) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL28_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 448) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL29_373 : ∀ i, i < 12 → sgnL 373 (tbD tb373) 43 (i + 464) := by decide +kernel

theorem sgnL_all373 : ∀ i, i < 476 → sgnL 373 (tbD tb373) 43 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_373 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_373 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_373 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_373 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_373 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_373 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  by_cases h6 : i < 112
  · have h := sgnL6_373 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h
  by_cases h7 : i < 128
  · have h := sgnL7_373 (i - 112) (by omega); rwa [show i - 112 + 112 = i by omega] at h
  by_cases h8 : i < 144
  · have h := sgnL8_373 (i - 128) (by omega); rwa [show i - 128 + 128 = i by omega] at h
  by_cases h9 : i < 160
  · have h := sgnL9_373 (i - 144) (by omega); rwa [show i - 144 + 144 = i by omega] at h
  by_cases h10 : i < 176
  · have h := sgnL10_373 (i - 160) (by omega); rwa [show i - 160 + 160 = i by omega] at h
  by_cases h11 : i < 192
  · have h := sgnL11_373 (i - 176) (by omega); rwa [show i - 176 + 176 = i by omega] at h
  by_cases h12 : i < 208
  · have h := sgnL12_373 (i - 192) (by omega); rwa [show i - 192 + 192 = i by omega] at h
  by_cases h13 : i < 224
  · have h := sgnL13_373 (i - 208) (by omega); rwa [show i - 208 + 208 = i by omega] at h
  by_cases h14 : i < 240
  · have h := sgnL14_373 (i - 224) (by omega); rwa [show i - 224 + 224 = i by omega] at h
  by_cases h15 : i < 256
  · have h := sgnL15_373 (i - 240) (by omega); rwa [show i - 240 + 240 = i by omega] at h
  by_cases h16 : i < 272
  · have h := sgnL16_373 (i - 256) (by omega); rwa [show i - 256 + 256 = i by omega] at h
  by_cases h17 : i < 288
  · have h := sgnL17_373 (i - 272) (by omega); rwa [show i - 272 + 272 = i by omega] at h
  by_cases h18 : i < 304
  · have h := sgnL18_373 (i - 288) (by omega); rwa [show i - 288 + 288 = i by omega] at h
  by_cases h19 : i < 320
  · have h := sgnL19_373 (i - 304) (by omega); rwa [show i - 304 + 304 = i by omega] at h
  by_cases h20 : i < 336
  · have h := sgnL20_373 (i - 320) (by omega); rwa [show i - 320 + 320 = i by omega] at h
  by_cases h21 : i < 352
  · have h := sgnL21_373 (i - 336) (by omega); rwa [show i - 336 + 336 = i by omega] at h
  by_cases h22 : i < 368
  · have h := sgnL22_373 (i - 352) (by omega); rwa [show i - 352 + 352 = i by omega] at h
  by_cases h23 : i < 384
  · have h := sgnL23_373 (i - 368) (by omega); rwa [show i - 368 + 368 = i by omega] at h
  by_cases h24 : i < 400
  · have h := sgnL24_373 (i - 384) (by omega); rwa [show i - 384 + 384 = i by omega] at h
  by_cases h25 : i < 416
  · have h := sgnL25_373 (i - 400) (by omega); rwa [show i - 400 + 400 = i by omega] at h
  by_cases h26 : i < 432
  · have h := sgnL26_373 (i - 416) (by omega); rwa [show i - 416 + 416 = i by omega] at h
  by_cases h27 : i < 448
  · have h := sgnL27_373 (i - 432) (by omega); rwa [show i - 432 + 432 = i by omega] at h
  by_cases h28 : i < 464
  · have h := sgnL28_373 (i - 448) (by omega); rwa [show i - 448 + 448 = i by omega] at h
  · have h := sgnL29_373 (i - 464) (by omega); rwa [show i - 464 + 464 = i by omega] at h

/-- **The signed table**: `tbD tb373 n ≤ cP 373 n` for `2 ≤ n ≤ 1904`. -/
theorem hlow373 : ∀ n, 2 ≤ n → n ≤ 4 * 476 → tbD tb373 n ≤ cP 373 n := fun n h2 hn =>
  hlowG 373 (tbD tb373) 43 476 (by decide) sgnL_all373 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow373' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow373
