import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 3457, 3529, 3617, 3673 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_3457_0 : Sblk 3457 0 1000 = (18, 44) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3457_1 : Sblk 3457 1000 1000 = (0, -36) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3457_2 : Sblk 3457 2000 1000 = (-32, 4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3457_3 : Sblk 3457 3000 456 = (30, -12) := by decide +kernel

theorem S_val_3457 : K41.S 3457 = (16, 0) := by
  rw [S_eq_ch 3457 [1000, 1000, 1000, 456] (by decide),
    show Sch 3457 0 [1000, 1000, 1000, 456] =
      gaddZ (Sblk 3457 0 1000) (gaddZ (Sblk 3457 1000 1000) (gaddZ (Sblk 3457 2000 1000) (gaddZ (Sblk 3457 3000 456) ((0, 0))))) from rfl,
    Sb_3457_0, Sb_3457_1, Sb_3457_2, Sb_3457_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3529_0 : Sblk 3529 0 1000 = (-4, -100) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3529_1 : Sblk 3529 1000 1000 = (-16, 56) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3529_2 : Sblk 3529 2000 1000 = (-24, -36) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3529_3 : Sblk 3529 3000 528 = (60, 80) := by decide +kernel

theorem S_val_3529 : K41.S 3529 = (16, 0) := by
  rw [S_eq_ch 3529 [1000, 1000, 1000, 528] (by decide),
    show Sch 3529 0 [1000, 1000, 1000, 528] =
      gaddZ (Sblk 3529 0 1000) (gaddZ (Sblk 3529 1000 1000) (gaddZ (Sblk 3529 2000 1000) (gaddZ (Sblk 3529 3000 528) ((0, 0))))) from rfl,
    Sb_3529_0, Sb_3529_1, Sb_3529_2, Sb_3529_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3617_0 : Sblk 3617 0 1000 = (-42, -40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3617_1 : Sblk 3617 1000 1000 = (164, 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3617_2 : Sblk 3617 2000 1000 = (32, 72) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3617_3 : Sblk 3617 3000 616 = (-10, -32) := by decide +kernel

theorem S_val_3617 : K41.S 3617 = (144, 0) := by
  rw [S_eq_ch 3617 [1000, 1000, 1000, 616] (by decide),
    show Sch 3617 0 [1000, 1000, 1000, 616] =
      gaddZ (Sblk 3617 0 1000) (gaddZ (Sblk 3617 1000 1000) (gaddZ (Sblk 3617 2000 1000) (gaddZ (Sblk 3617 3000 616) ((0, 0))))) from rfl,
    Sb_3617_0, Sb_3617_1, Sb_3617_2, Sb_3617_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3673_0 : Sblk 3673 0 1000 = (54, -64) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3673_1 : Sblk 3673 1000 1000 = (-76, 96) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3673_2 : Sblk 3673 2000 1000 = (-36, -24) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3673_3 : Sblk 3673 3000 672 = (74, -8) := by decide +kernel

theorem S_val_3673 : K41.S 3673 = (16, 0) := by
  rw [S_eq_ch 3673 [1000, 1000, 1000, 672] (by decide),
    show Sch 3673 0 [1000, 1000, 1000, 672] =
      gaddZ (Sblk 3673 0 1000) (gaddZ (Sblk 3673 1000 1000) (gaddZ (Sblk 3673 2000 1000) (gaddZ (Sblk 3673 3000 672) ((0, 0))))) from rfl,
    Sb_3673_0, Sb_3673_1, Sb_3673_2, Sb_3673_3]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3457' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3457

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3529' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3529

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3617' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3617

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3673' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3673
