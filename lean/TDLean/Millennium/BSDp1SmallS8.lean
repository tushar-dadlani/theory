import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 3697, 3793, 3833, 3889 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_3697_0 : Sblk 3697 0 1000 = (78, -64) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3697_1 : Sblk 3697 1000 1000 = (10, -100) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3697_2 : Sblk 3697 2000 1000 = (40, 156) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3697_3 : Sblk 3697 3000 696 = (16, 8) := by decide +kernel

theorem S_val_3697 : K41.S 3697 = (144, 0) := by
  rw [S_eq_ch 3697 [1000, 1000, 1000, 696] (by decide),
    show Sch 3697 0 [1000, 1000, 1000, 696] =
      gaddZ (Sblk 3697 0 1000) (gaddZ (Sblk 3697 1000 1000) (gaddZ (Sblk 3697 2000 1000) (gaddZ (Sblk 3697 3000 696) ((0, 0))))) from rfl,
    Sb_3697_0, Sb_3697_1, Sb_3697_2, Sb_3697_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3793_0 : Sblk 3793 0 1000 = (52, 60) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3793_1 : Sblk 3793 1000 1000 = (32, -120) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3793_2 : Sblk 3793 2000 1000 = (54, 80) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3793_3 : Sblk 3793 3000 792 = (6, -20) := by decide +kernel

theorem S_val_3793 : K41.S 3793 = (144, 0) := by
  rw [S_eq_ch 3793 [1000, 1000, 1000, 792] (by decide),
    show Sch 3793 0 [1000, 1000, 1000, 792] =
      gaddZ (Sblk 3793 0 1000) (gaddZ (Sblk 3793 1000 1000) (gaddZ (Sblk 3793 2000 1000) (gaddZ (Sblk 3793 3000 792) ((0, 0))))) from rfl,
    Sb_3793_0, Sb_3793_1, Sb_3793_2, Sb_3793_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3833_0 : Sblk 3833 0 1000 = (42, -112) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3833_1 : Sblk 3833 1000 1000 = (44, -112) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3833_2 : Sblk 3833 2000 1000 = (62, 120) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3833_3 : Sblk 3833 3000 832 = (-4, 104) := by decide +kernel

theorem S_val_3833 : K41.S 3833 = (144, 0) := by
  rw [S_eq_ch 3833 [1000, 1000, 1000, 832] (by decide),
    show Sch 3833 0 [1000, 1000, 1000, 832] =
      gaddZ (Sblk 3833 0 1000) (gaddZ (Sblk 3833 1000 1000) (gaddZ (Sblk 3833 2000 1000) (gaddZ (Sblk 3833 3000 832) ((0, 0))))) from rfl,
    Sb_3833_0, Sb_3833_1, Sb_3833_2, Sb_3833_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3889_0 : Sblk 3889 0 1000 = (-32, -68) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3889_1 : Sblk 3889 1000 1000 = (52, 16) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3889_2 : Sblk 3889 2000 1000 = (32, 16) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3889_3 : Sblk 3889 3000 888 = (-36, 36) := by decide +kernel

theorem S_val_3889 : K41.S 3889 = (16, 0) := by
  rw [S_eq_ch 3889 [1000, 1000, 1000, 888] (by decide),
    show Sch 3889 0 [1000, 1000, 1000, 888] =
      gaddZ (Sblk 3889 0 1000) (gaddZ (Sblk 3889 1000 1000) (gaddZ (Sblk 3889 2000 1000) (gaddZ (Sblk 3889 3000 888) ((0, 0))))) from rfl,
    Sb_3889_0, Sb_3889_1, Sb_3889_2, Sb_3889_3]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3697' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3697

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3793' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3793

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3833' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3833

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3889' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3889
