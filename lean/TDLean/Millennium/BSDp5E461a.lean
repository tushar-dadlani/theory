/-
  TDLean.Millennium.BSDp5E461a -- **BSD rank 1 for `E₄₆₁ : y² = x³ − 212521x`: the signed coefficient table
  of `aₙ(E₄₆₁) = cP 461 n` for `n ≤ 2676`** (choice-free).

  `tb461`: rows `(n, aₙ, jₙ)` for the 377 `n ≤ 2669` used by the certificate (`tb461` in `BSDp5E461a0`, blocks 0–34 in `BSDp5E461a0`–`a4`; 197 with `aₙ < 0`, 180 with
  `aₙ > 0`; `jₙ` unused here). 42 `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < 669`), each value on the box `[−51, 51]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow461`**: `tbD tb461 n ≤ cP 461 n` for `2 ≤ n ≤ 2676`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E461a4

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL35_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 560) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL36_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 576) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL37_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 592) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL38_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 608) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL39_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 624) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL40_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 640) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL41_461 : ∀ i, i < 13 → sgnL 461 (tbD tb461) 51 (i + 656) := by decide +kernel

theorem sgnL_all461 : ∀ i, i < 669 → sgnL 461 (tbD tb461) 51 i := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnL0_461 i h0
  by_cases h1 : i < 32
  · have h := sgnL1_461 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnL2_461 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  by_cases h3 : i < 64
  · have h := sgnL3_461 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h
  by_cases h4 : i < 80
  · have h := sgnL4_461 (i - 64) (by omega); rwa [show i - 64 + 64 = i by omega] at h
  by_cases h5 : i < 96
  · have h := sgnL5_461 (i - 80) (by omega); rwa [show i - 80 + 80 = i by omega] at h
  by_cases h6 : i < 112
  · have h := sgnL6_461 (i - 96) (by omega); rwa [show i - 96 + 96 = i by omega] at h
  by_cases h7 : i < 128
  · have h := sgnL7_461 (i - 112) (by omega); rwa [show i - 112 + 112 = i by omega] at h
  by_cases h8 : i < 144
  · have h := sgnL8_461 (i - 128) (by omega); rwa [show i - 128 + 128 = i by omega] at h
  by_cases h9 : i < 160
  · have h := sgnL9_461 (i - 144) (by omega); rwa [show i - 144 + 144 = i by omega] at h
  by_cases h10 : i < 176
  · have h := sgnL10_461 (i - 160) (by omega); rwa [show i - 160 + 160 = i by omega] at h
  by_cases h11 : i < 192
  · have h := sgnL11_461 (i - 176) (by omega); rwa [show i - 176 + 176 = i by omega] at h
  by_cases h12 : i < 208
  · have h := sgnL12_461 (i - 192) (by omega); rwa [show i - 192 + 192 = i by omega] at h
  by_cases h13 : i < 224
  · have h := sgnL13_461 (i - 208) (by omega); rwa [show i - 208 + 208 = i by omega] at h
  by_cases h14 : i < 240
  · have h := sgnL14_461 (i - 224) (by omega); rwa [show i - 224 + 224 = i by omega] at h
  by_cases h15 : i < 256
  · have h := sgnL15_461 (i - 240) (by omega); rwa [show i - 240 + 240 = i by omega] at h
  by_cases h16 : i < 272
  · have h := sgnL16_461 (i - 256) (by omega); rwa [show i - 256 + 256 = i by omega] at h
  by_cases h17 : i < 288
  · have h := sgnL17_461 (i - 272) (by omega); rwa [show i - 272 + 272 = i by omega] at h
  by_cases h18 : i < 304
  · have h := sgnL18_461 (i - 288) (by omega); rwa [show i - 288 + 288 = i by omega] at h
  by_cases h19 : i < 320
  · have h := sgnL19_461 (i - 304) (by omega); rwa [show i - 304 + 304 = i by omega] at h
  by_cases h20 : i < 336
  · have h := sgnL20_461 (i - 320) (by omega); rwa [show i - 320 + 320 = i by omega] at h
  by_cases h21 : i < 352
  · have h := sgnL21_461 (i - 336) (by omega); rwa [show i - 336 + 336 = i by omega] at h
  by_cases h22 : i < 368
  · have h := sgnL22_461 (i - 352) (by omega); rwa [show i - 352 + 352 = i by omega] at h
  by_cases h23 : i < 384
  · have h := sgnL23_461 (i - 368) (by omega); rwa [show i - 368 + 368 = i by omega] at h
  by_cases h24 : i < 400
  · have h := sgnL24_461 (i - 384) (by omega); rwa [show i - 384 + 384 = i by omega] at h
  by_cases h25 : i < 416
  · have h := sgnL25_461 (i - 400) (by omega); rwa [show i - 400 + 400 = i by omega] at h
  by_cases h26 : i < 432
  · have h := sgnL26_461 (i - 416) (by omega); rwa [show i - 416 + 416 = i by omega] at h
  by_cases h27 : i < 448
  · have h := sgnL27_461 (i - 432) (by omega); rwa [show i - 432 + 432 = i by omega] at h
  by_cases h28 : i < 464
  · have h := sgnL28_461 (i - 448) (by omega); rwa [show i - 448 + 448 = i by omega] at h
  by_cases h29 : i < 480
  · have h := sgnL29_461 (i - 464) (by omega); rwa [show i - 464 + 464 = i by omega] at h
  by_cases h30 : i < 496
  · have h := sgnL30_461 (i - 480) (by omega); rwa [show i - 480 + 480 = i by omega] at h
  by_cases h31 : i < 512
  · have h := sgnL31_461 (i - 496) (by omega); rwa [show i - 496 + 496 = i by omega] at h
  by_cases h32 : i < 528
  · have h := sgnL32_461 (i - 512) (by omega); rwa [show i - 512 + 512 = i by omega] at h
  by_cases h33 : i < 544
  · have h := sgnL33_461 (i - 528) (by omega); rwa [show i - 528 + 528 = i by omega] at h
  by_cases h34 : i < 560
  · have h := sgnL34_461 (i - 544) (by omega); rwa [show i - 544 + 544 = i by omega] at h
  by_cases h35 : i < 576
  · have h := sgnL35_461 (i - 560) (by omega); rwa [show i - 560 + 560 = i by omega] at h
  by_cases h36 : i < 592
  · have h := sgnL36_461 (i - 576) (by omega); rwa [show i - 576 + 576 = i by omega] at h
  by_cases h37 : i < 608
  · have h := sgnL37_461 (i - 592) (by omega); rwa [show i - 592 + 592 = i by omega] at h
  by_cases h38 : i < 624
  · have h := sgnL38_461 (i - 608) (by omega); rwa [show i - 608 + 608 = i by omega] at h
  by_cases h39 : i < 640
  · have h := sgnL39_461 (i - 624) (by omega); rwa [show i - 624 + 624 = i by omega] at h
  by_cases h40 : i < 656
  · have h := sgnL40_461 (i - 640) (by omega); rwa [show i - 640 + 640 = i by omega] at h
  · have h := sgnL41_461 (i - 656) (by omega); rwa [show i - 656 + 656 = i by omega] at h

/-- **The signed table**: `tbD tb461 n ≤ cP 461 n` for `2 ≤ n ≤ 2676`. -/
theorem hlow461 : ∀ n, 2 ≤ n → n ≤ 4 * 669 → tbD tb461 n ≤ cP 461 n := fun n h2 hn =>
  hlowG 461 (tbD tb461) 51 669 (by decide) sgnL_all461 n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow461' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow461
