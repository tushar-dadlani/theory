import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 2473, 2609, 2753, 2801 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_2473_0 : Sblk 2473 0 1000 = (110, -76) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2473_1 : Sblk 2473 1000 1000 = (4, 140) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2473_2 : Sblk 2473 2000 472 = (30, -64) := by decide +kernel

theorem S_val_2473 : K41.S 2473 = (144, 0) := by
  rw [S_eq_ch 2473 [1000, 1000, 472] (by decide),
    show Sch 2473 0 [1000, 1000, 472] =
      gaddZ (Sblk 2473 0 1000) (gaddZ (Sblk 2473 1000 1000) (gaddZ (Sblk 2473 2000 472) ((0, 0)))) from rfl,
    Sb_2473_0, Sb_2473_1, Sb_2473_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2609_0 : Sblk 2609 0 1000 = (28, 48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2609_1 : Sblk 2609 1000 1000 = (-14, 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2609_2 : Sblk 2609 2000 608 = (2, -60) := by decide +kernel

theorem S_val_2609 : K41.S 2609 = (16, 0) := by
  rw [S_eq_ch 2609 [1000, 1000, 608] (by decide),
    show Sch 2609 0 [1000, 1000, 608] =
      gaddZ (Sblk 2609 0 1000) (gaddZ (Sblk 2609 1000 1000) (gaddZ (Sblk 2609 2000 608) ((0, 0)))) from rfl,
    Sb_2609_0, Sb_2609_1, Sb_2609_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2753_0 : Sblk 2753 0 1000 = (44, -236) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2753_1 : Sblk 2753 1000 1000 = (-36, 68) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2753_2 : Sblk 2753 2000 752 = (8, 168) := by decide +kernel

theorem S_val_2753 : K41.S 2753 = (16, 0) := by
  rw [S_eq_ch 2753 [1000, 1000, 752] (by decide),
    show Sch 2753 0 [1000, 1000, 752] =
      gaddZ (Sblk 2753 0 1000) (gaddZ (Sblk 2753 1000 1000) (gaddZ (Sblk 2753 2000 752) ((0, 0)))) from rfl,
    Sb_2753_0, Sb_2753_1, Sb_2753_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2801_0 : Sblk 2801 0 1000 = (-24, -124) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2801_1 : Sblk 2801 1000 1000 = (94, 40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2801_2 : Sblk 2801 2000 800 = (-54, 84) := by decide +kernel

theorem S_val_2801 : K41.S 2801 = (16, 0) := by
  rw [S_eq_ch 2801 [1000, 1000, 800] (by decide),
    show Sch 2801 0 [1000, 1000, 800] =
      gaddZ (Sblk 2801 0 1000) (gaddZ (Sblk 2801 1000 1000) (gaddZ (Sblk 2801 2000 800) ((0, 0)))) from rfl,
    Sb_2801_0, Sb_2801_1, Sb_2801_2]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2473' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2473

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2609' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2609

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2753' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2753

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2801' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2801
