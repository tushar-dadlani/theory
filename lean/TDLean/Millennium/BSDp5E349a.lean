/-
  TDLean.Millennium.BSDp5E349a -- **BSD rank 1 for `E₃₄₉ : y² = x³ − 121801x`: the signed coefficient table
  of `aₙ(E₃₄₉) = cP 349 n` for `n ≤ 2304`** (choice-free).

  `tb349`: rows `(n, aₙ, jₙ)` for the 328 `n ≤ 2297` used by the certificate (`tb349` in `BSDp5E349a0`, blocks 0–31 in `BSDp5E349a0`–`a3`; 168 with `aₙ < 0`, 160 with
  `aₙ > 0`; `jₙ` unused here). 36 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 576`), each value on the box `[−48, 48]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow349`**: `tbD tb349 n ≤ cP 349 n` for `2 ≤ n ≤ 2304`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E349a3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL32_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 512) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL33_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 528) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL34_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 544) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL35_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 560) := by decide +kernel

theorem sgnL_all349 : ∀ i, i < 576 → sgnL 349 (tbD tb349) 48 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_349 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_349 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_349 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_349 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_349 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_349 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  by_cases h6 : i < 112
  · have h := sgnL6_349 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h
  by_cases h7 : i < 128
  · have h := sgnL7_349 (i - 112) (by omega); rwa [show i - 112 + 112 = i by omega] at h
  by_cases h8 : i < 144
  · have h := sgnL8_349 (i - 128) (by omega); rwa [show i - 128 + 128 = i by omega] at h
  by_cases h9 : i < 160
  · have h := sgnL9_349 (i - 144) (by omega); rwa [show i - 144 + 144 = i by omega] at h
  by_cases h10 : i < 176
  · have h := sgnL10_349 (i - 160) (by omega); rwa [show i - 160 + 160 = i by omega] at h
  by_cases h11 : i < 192
  · have h := sgnL11_349 (i - 176) (by omega); rwa [show i - 176 + 176 = i by omega] at h
  by_cases h12 : i < 208
  · have h := sgnL12_349 (i - 192) (by omega); rwa [show i - 192 + 192 = i by omega] at h
  by_cases h13 : i < 224
  · have h := sgnL13_349 (i - 208) (by omega); rwa [show i - 208 + 208 = i by omega] at h
  by_cases h14 : i < 240
  · have h := sgnL14_349 (i - 224) (by omega); rwa [show i - 224 + 224 = i by omega] at h
  by_cases h15 : i < 256
  · have h := sgnL15_349 (i - 240) (by omega); rwa [show i - 240 + 240 = i by omega] at h
  by_cases h16 : i < 272
  · have h := sgnL16_349 (i - 256) (by omega); rwa [show i - 256 + 256 = i by omega] at h
  by_cases h17 : i < 288
  · have h := sgnL17_349 (i - 272) (by omega); rwa [show i - 272 + 272 = i by omega] at h
  by_cases h18 : i < 304
  · have h := sgnL18_349 (i - 288) (by omega); rwa [show i - 288 + 288 = i by omega] at h
  by_cases h19 : i < 320
  · have h := sgnL19_349 (i - 304) (by omega); rwa [show i - 304 + 304 = i by omega] at h
  by_cases h20 : i < 336
  · have h := sgnL20_349 (i - 320) (by omega); rwa [show i - 320 + 320 = i by omega] at h
  by_cases h21 : i < 352
  · have h := sgnL21_349 (i - 336) (by omega); rwa [show i - 336 + 336 = i by omega] at h
  by_cases h22 : i < 368
  · have h := sgnL22_349 (i - 352) (by omega); rwa [show i - 352 + 352 = i by omega] at h
  by_cases h23 : i < 384
  · have h := sgnL23_349 (i - 368) (by omega); rwa [show i - 368 + 368 = i by omega] at h
  by_cases h24 : i < 400
  · have h := sgnL24_349 (i - 384) (by omega); rwa [show i - 384 + 384 = i by omega] at h
  by_cases h25 : i < 416
  · have h := sgnL25_349 (i - 400) (by omega); rwa [show i - 400 + 400 = i by omega] at h
  by_cases h26 : i < 432
  · have h := sgnL26_349 (i - 416) (by omega); rwa [show i - 416 + 416 = i by omega] at h
  by_cases h27 : i < 448
  · have h := sgnL27_349 (i - 432) (by omega); rwa [show i - 432 + 432 = i by omega] at h
  by_cases h28 : i < 464
  · have h := sgnL28_349 (i - 448) (by omega); rwa [show i - 448 + 448 = i by omega] at h
  by_cases h29 : i < 480
  · have h := sgnL29_349 (i - 464) (by omega); rwa [show i - 464 + 464 = i by omega] at h
  by_cases h30 : i < 496
  · have h := sgnL30_349 (i - 480) (by omega); rwa [show i - 480 + 480 = i by omega] at h
  by_cases h31 : i < 512
  · have h := sgnL31_349 (i - 496) (by omega); rwa [show i - 496 + 496 = i by omega] at h
  by_cases h32 : i < 528
  · have h := sgnL32_349 (i - 512) (by omega); rwa [show i - 512 + 512 = i by omega] at h
  by_cases h33 : i < 544
  · have h := sgnL33_349 (i - 528) (by omega); rwa [show i - 528 + 528 = i by omega] at h
  by_cases h34 : i < 560
  · have h := sgnL34_349 (i - 544) (by omega); rwa [show i - 544 + 544 = i by omega] at h
  · have h := sgnL35_349 (i - 560) (by omega); rwa [show i - 560 + 560 = i by omega] at h

/-- **The signed table**: `tbD tb349 n ≤ cP 349 n` for `2 ≤ n ≤ 2304`. -/
theorem hlow349 : ∀ n, 2 ≤ n → n ≤ 4 * 576 → tbD tb349 n ≤ cP 349 n := fun n h2 hn =>
  hlowG 349 (tbD tb349) 48 576 (by decide) sgnL_all349 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow349' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow349
