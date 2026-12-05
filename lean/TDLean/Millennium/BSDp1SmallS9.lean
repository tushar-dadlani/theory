import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 4057, 4129, 4153 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_4057_0 : Sblk 4057 0 1000 = (118, 56) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4057_1 : Sblk 4057 1000 1000 = (90, 48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4057_2 : Sblk 4057 2000 1000 = (78, -24) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4057_3 : Sblk 4057 3000 1000 = (106, -80) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4057_4 : Sblk 4057 4000 56 = (8, 0) := by decide +kernel

theorem S_val_4057 : K41.S 4057 = (400, 0) := by
  rw [S_eq_ch 4057 [1000, 1000, 1000, 1000, 56] (by decide),
    show Sch 4057 0 [1000, 1000, 1000, 1000, 56] =
      gaddZ (Sblk 4057 0 1000) (gaddZ (Sblk 4057 1000 1000) (gaddZ (Sblk 4057 2000 1000) (gaddZ (Sblk 4057 3000 1000) (gaddZ (Sblk 4057 4000 56) ((0, 0)))))) from rfl,
    Sb_4057_0, Sb_4057_1, Sb_4057_2, Sb_4057_3, Sb_4057_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4129_0 : Sblk 4129 0 1000 = (-36, -48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4129_1 : Sblk 4129 1000 1000 = (42, 40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4129_2 : Sblk 4129 2000 1000 = (8, -72) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4129_3 : Sblk 4129 3000 1000 = (-34, 104) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4129_4 : Sblk 4129 4000 128 = (36, -24) := by decide +kernel

theorem S_val_4129 : K41.S 4129 = (16, 0) := by
  rw [S_eq_ch 4129 [1000, 1000, 1000, 1000, 128] (by decide),
    show Sch 4129 0 [1000, 1000, 1000, 1000, 128] =
      gaddZ (Sblk 4129 0 1000) (gaddZ (Sblk 4129 1000 1000) (gaddZ (Sblk 4129 2000 1000) (gaddZ (Sblk 4129 3000 1000) (gaddZ (Sblk 4129 4000 128) ((0, 0)))))) from rfl,
    Sb_4129_0, Sb_4129_1, Sb_4129_2, Sb_4129_3, Sb_4129_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4153_0 : Sblk 4153 0 1000 = (18, -136) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4153_1 : Sblk 4153 1000 1000 = (-12, 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4153_2 : Sblk 4153 2000 1000 = (-2, -16) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4153_3 : Sblk 4153 3000 1000 = (38, 144) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4153_4 : Sblk 4153 4000 152 = (-26, -4) := by decide +kernel

theorem S_val_4153 : K41.S 4153 = (16, 0) := by
  rw [S_eq_ch 4153 [1000, 1000, 1000, 1000, 152] (by decide),
    show Sch 4153 0 [1000, 1000, 1000, 1000, 152] =
      gaddZ (Sblk 4153 0 1000) (gaddZ (Sblk 4153 1000 1000) (gaddZ (Sblk 4153 2000 1000) (gaddZ (Sblk 4153 3000 1000) (gaddZ (Sblk 4153 4000 152) ((0, 0)))))) from rfl,
    Sb_4153_0, Sb_4153_1, Sb_4153_2, Sb_4153_3, Sb_4153_4]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4057' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4057

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4129' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4129

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4153' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4153
