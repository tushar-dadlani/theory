import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 2161, 2281, 2393, 2417, 2441 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_2161_0 : Sblk 2161 0 1000 = (64, -24) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2161_1 : Sblk 2161 1000 1000 = (74, 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2161_2 : Sblk 2161 2000 160 = (6, 12) := by decide +kernel

theorem S_val_2161 : K41.S 2161 = (144, 0) := by
  rw [S_eq_ch 2161 [1000, 1000, 160] (by decide),
    show Sch 2161 0 [1000, 1000, 160] =
      gaddZ (Sblk 2161 0 1000) (gaddZ (Sblk 2161 1000 1000) (gaddZ (Sblk 2161 2000 160) ((0, 0)))) from rfl,
    Sb_2161_0, Sb_2161_1, Sb_2161_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2281_0 : Sblk 2281 0 1000 = (16, 8) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2281_1 : Sblk 2281 1000 1000 = (16, -44) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2281_2 : Sblk 2281 2000 280 = (-16, 36) := by decide +kernel

theorem S_val_2281 : K41.S 2281 = (16, 0) := by
  rw [S_eq_ch 2281 [1000, 1000, 280] (by decide),
    show Sch 2281 0 [1000, 1000, 280] =
      gaddZ (Sblk 2281 0 1000) (gaddZ (Sblk 2281 1000 1000) (gaddZ (Sblk 2281 2000 280) ((0, 0)))) from rfl,
    Sb_2281_0, Sb_2281_1, Sb_2281_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2393_0 : Sblk 2393 0 1000 = (100, 4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2393_1 : Sblk 2393 1000 1000 = (-6, 4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2393_2 : Sblk 2393 2000 392 = (50, -8) := by decide +kernel

theorem S_val_2393 : K41.S 2393 = (144, 0) := by
  rw [S_eq_ch 2393 [1000, 1000, 392] (by decide),
    show Sch 2393 0 [1000, 1000, 392] =
      gaddZ (Sblk 2393 0 1000) (gaddZ (Sblk 2393 1000 1000) (gaddZ (Sblk 2393 2000 392) ((0, 0)))) from rfl,
    Sb_2393_0, Sb_2393_1, Sb_2393_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2417_0 : Sblk 2417 0 1000 = (8, -224) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2417_1 : Sblk 2417 1000 1000 = (-16, 152) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2417_2 : Sblk 2417 2000 416 = (24, 72) := by decide +kernel

theorem S_val_2417 : K41.S 2417 = (16, 0) := by
  rw [S_eq_ch 2417 [1000, 1000, 416] (by decide),
    show Sch 2417 0 [1000, 1000, 416] =
      gaddZ (Sblk 2417 0 1000) (gaddZ (Sblk 2417 1000 1000) (gaddZ (Sblk 2417 2000 416) ((0, 0)))) from rfl,
    Sb_2417_0, Sb_2417_1, Sb_2417_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2441_0 : Sblk 2441 0 1000 = (4, 136) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2441_1 : Sblk 2441 1000 1000 = (34, -100) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2441_2 : Sblk 2441 2000 440 = (-22, -36) := by decide +kernel

theorem S_val_2441 : K41.S 2441 = (16, 0) := by
  rw [S_eq_ch 2441 [1000, 1000, 440] (by decide),
    show Sch 2441 0 [1000, 1000, 440] =
      gaddZ (Sblk 2441 0 1000) (gaddZ (Sblk 2441 1000 1000) (gaddZ (Sblk 2441 2000 440) ((0, 0)))) from rfl,
    Sb_2441_0, Sb_2441_1, Sb_2441_2]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2161' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2161

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2281' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2281

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2393' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2393

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2417' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2417

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2441' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2441
