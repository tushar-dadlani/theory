import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 4457, 4561 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_4457_0 : Sblk 4457 0 1000 = (30, -96) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4457_1 : Sblk 4457 1000 1000 = (-14, 24) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4457_2 : Sblk 4457 2000 1000 = (26, -52) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4457_3 : Sblk 4457 3000 1000 = (-24, 88) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4457_4 : Sblk 4457 4000 456 = (-2, 36) := by decide +kernel

theorem S_val_4457 : K41.S 4457 = (16, 0) := by
  rw [S_eq_ch 4457 [1000, 1000, 1000, 1000, 456] (by decide),
    show Sch 4457 0 [1000, 1000, 1000, 1000, 456] =
      gaddZ (Sblk 4457 0 1000) (gaddZ (Sblk 4457 1000 1000) (gaddZ (Sblk 4457 2000 1000) (gaddZ (Sblk 4457 3000 1000) (gaddZ (Sblk 4457 4000 456) ((0, 0)))))) from rfl,
    Sb_4457_0, Sb_4457_1, Sb_4457_2, Sb_4457_3, Sb_4457_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4561_0 : Sblk 4561 0 1000 = (-62, -72) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4561_1 : Sblk 4561 1000 1000 = (108, -92) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4561_2 : Sblk 4561 2000 1000 = (-34, 56) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4561_3 : Sblk 4561 3000 1000 = (38, 96) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4561_4 : Sblk 4561 4000 560 = (-34, 12) := by decide +kernel

theorem S_val_4561 : K41.S 4561 = (16, 0) := by
  rw [S_eq_ch 4561 [1000, 1000, 1000, 1000, 560] (by decide),
    show Sch 4561 0 [1000, 1000, 1000, 1000, 560] =
      gaddZ (Sblk 4561 0 1000) (gaddZ (Sblk 4561 1000 1000) (gaddZ (Sblk 4561 2000 1000) (gaddZ (Sblk 4561 3000 1000) (gaddZ (Sblk 4561 4000 560) ((0, 0)))))) from rfl,
    Sb_4561_0, Sb_4561_1, Sb_4561_2, Sb_4561_3, Sb_4561_4]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4457' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4457

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4561' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4561
