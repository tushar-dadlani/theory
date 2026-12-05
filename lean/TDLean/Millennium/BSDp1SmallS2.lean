import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 1721, 1753, 1801, 1873, 1913, 2017, 2081, 2089 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_1721_0 : Sblk 1721 0 1000 = (-24, -12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1721_1 : Sblk 1721 1000 720 = (40, 12) := by decide +kernel

theorem S_val_1721 : K41.S 1721 = (16, 0) := by
  rw [S_eq_ch 1721 [1000, 720] (by decide),
    show Sch 1721 0 [1000, 720] =
      gaddZ (Sblk 1721 0 1000) (gaddZ (Sblk 1721 1000 720) ((0, 0))) from rfl,
    Sb_1721_0, Sb_1721_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1753_0 : Sblk 1753 0 1000 = (2, 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1753_1 : Sblk 1753 1000 752 = (14, -12) := by decide +kernel

theorem S_val_1753 : K41.S 1753 = (16, 0) := by
  rw [S_eq_ch 1753 [1000, 752] (by decide),
    show Sch 1753 0 [1000, 752] =
      gaddZ (Sblk 1753 0 1000) (gaddZ (Sblk 1753 1000 752) ((0, 0))) from rfl,
    Sb_1753_0, Sb_1753_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1801_0 : Sblk 1801 0 1000 = (-10, -40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1801_1 : Sblk 1801 1000 800 = (26, 40) := by decide +kernel

theorem S_val_1801 : K41.S 1801 = (16, 0) := by
  rw [S_eq_ch 1801 [1000, 800] (by decide),
    show Sch 1801 0 [1000, 800] =
      gaddZ (Sblk 1801 0 1000) (gaddZ (Sblk 1801 1000 800) ((0, 0))) from rfl,
    Sb_1801_0, Sb_1801_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1873_0 : Sblk 1873 0 1000 = (58, 64) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1873_1 : Sblk 1873 1000 872 = (86, -64) := by decide +kernel

theorem S_val_1873 : K41.S 1873 = (144, 0) := by
  rw [S_eq_ch 1873 [1000, 872] (by decide),
    show Sch 1873 0 [1000, 872] =
      gaddZ (Sblk 1873 0 1000) (gaddZ (Sblk 1873 1000 872) ((0, 0))) from rfl,
    Sb_1873_0, Sb_1873_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1913_0 : Sblk 1913 0 1000 = (20, -36) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1913_1 : Sblk 1913 1000 912 = (-4, 36) := by decide +kernel

theorem S_val_1913 : K41.S 1913 = (16, 0) := by
  rw [S_eq_ch 1913 [1000, 912] (by decide),
    show Sch 1913 0 [1000, 912] =
      gaddZ (Sblk 1913 0 1000) (gaddZ (Sblk 1913 1000 912) ((0, 0))) from rfl,
    Sb_1913_0, Sb_1913_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2017_0 : Sblk 2017 0 1000 = (2, -52) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2017_1 : Sblk 2017 1000 1000 = (6, 40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2017_2 : Sblk 2017 2000 16 = (8, 12) := by decide +kernel

theorem S_val_2017 : K41.S 2017 = (16, 0) := by
  rw [S_eq_ch 2017 [1000, 1000, 16] (by decide),
    show Sch 2017 0 [1000, 1000, 16] =
      gaddZ (Sblk 2017 0 1000) (gaddZ (Sblk 2017 1000 1000) (gaddZ (Sblk 2017 2000 16) ((0, 0)))) from rfl,
    Sb_2017_0, Sb_2017_1, Sb_2017_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2081_0 : Sblk 2081 0 1000 = (62, -116) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2081_1 : Sblk 2081 1000 1000 = (76, 128) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2081_2 : Sblk 2081 2000 80 = (6, -12) := by decide +kernel

theorem S_val_2081 : K41.S 2081 = (144, 0) := by
  rw [S_eq_ch 2081 [1000, 1000, 80] (by decide),
    show Sch 2081 0 [1000, 1000, 80] =
      gaddZ (Sblk 2081 0 1000) (gaddZ (Sblk 2081 1000 1000) (gaddZ (Sblk 2081 2000 80) ((0, 0)))) from rfl,
    Sb_2081_0, Sb_2081_1, Sb_2081_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2089_0 : Sblk 2089 0 1000 = (14, -52) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2089_1 : Sblk 2089 1000 1000 = (-10, 56) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2089_2 : Sblk 2089 2000 88 = (12, -4) := by decide +kernel

theorem S_val_2089 : K41.S 2089 = (16, 0) := by
  rw [S_eq_ch 2089 [1000, 1000, 88] (by decide),
    show Sch 2089 0 [1000, 1000, 88] =
      gaddZ (Sblk 2089 0 1000) (gaddZ (Sblk 2089 1000 1000) (gaddZ (Sblk 2089 2000 88) ((0, 0)))) from rfl,
    Sb_2089_0, Sb_2089_1, Sb_2089_2]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1721' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1721

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1753' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1753

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1801' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1801

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1873' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1873

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1913' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1913

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2017' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2017

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2081' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2081

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2089' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2089
