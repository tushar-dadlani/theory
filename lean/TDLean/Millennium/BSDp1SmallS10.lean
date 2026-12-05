import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 4201, 4217, 4241 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_4201_0 : Sblk 4201 0 1000 = (-68, 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4201_1 : Sblk 4201 1000 1000 = (60, 136) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4201_2 : Sblk 4201 2000 1000 = (96, -140) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4201_3 : Sblk 4201 3000 1000 = (-136, -8) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4201_4 : Sblk 4201 4000 200 = (64, 0) := by decide +kernel

theorem S_val_4201 : K41.S 4201 = (16, 0) := by
  rw [S_eq_ch 4201 [1000, 1000, 1000, 1000, 200] (by decide),
    show Sch 4201 0 [1000, 1000, 1000, 1000, 200] =
      gaddZ (Sblk 4201 0 1000) (gaddZ (Sblk 4201 1000 1000) (gaddZ (Sblk 4201 2000 1000) (gaddZ (Sblk 4201 3000 1000) (gaddZ (Sblk 4201 4000 200) ((0, 0)))))) from rfl,
    Sb_4201_0, Sb_4201_1, Sb_4201_2, Sb_4201_3, Sb_4201_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4217_0 : Sblk 4217 0 1000 = (78, 8) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4217_1 : Sblk 4217 1000 1000 = (-42, -104) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4217_2 : Sblk 4217 2000 1000 = (-132, 68) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4217_3 : Sblk 4217 3000 1000 = (96, 36) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4217_4 : Sblk 4217 4000 216 = (16, -8) := by decide +kernel

theorem S_val_4217 : K41.S 4217 = (16, 0) := by
  rw [S_eq_ch 4217 [1000, 1000, 1000, 1000, 216] (by decide),
    show Sch 4217 0 [1000, 1000, 1000, 1000, 216] =
      gaddZ (Sblk 4217 0 1000) (gaddZ (Sblk 4217 1000 1000) (gaddZ (Sblk 4217 2000 1000) (gaddZ (Sblk 4217 3000 1000) (gaddZ (Sblk 4217 4000 216) ((0, 0)))))) from rfl,
    Sb_4217_0, Sb_4217_1, Sb_4217_2, Sb_4217_3, Sb_4217_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4241_0 : Sblk 4241 0 1000 = (60, 20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4241_1 : Sblk 4241 1000 1000 = (-30, 4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4241_2 : Sblk 4241 2000 1000 = (-66, 20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4241_3 : Sblk 4241 3000 1000 = (44, -12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4241_4 : Sblk 4241 4000 240 = (8, -32) := by decide +kernel

theorem S_val_4241 : K41.S 4241 = (16, 0) := by
  rw [S_eq_ch 4241 [1000, 1000, 1000, 1000, 240] (by decide),
    show Sch 4241 0 [1000, 1000, 1000, 1000, 240] =
      gaddZ (Sblk 4241 0 1000) (gaddZ (Sblk 4241 1000 1000) (gaddZ (Sblk 4241 2000 1000) (gaddZ (Sblk 4241 3000 1000) (gaddZ (Sblk 4241 4000 240) ((0, 0)))))) from rfl,
    Sb_4241_0, Sb_4241_1, Sb_4241_2, Sb_4241_3, Sb_4241_4]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4201' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4201

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4217' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4217

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4241' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4241
