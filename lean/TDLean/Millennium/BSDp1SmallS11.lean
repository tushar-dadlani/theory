import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 4297, 4337, 4409 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_4297_0 : Sblk 4297 0 1000 = (64, -100) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4297_1 : Sblk 4297 1000 1000 = (16, 80) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4297_2 : Sblk 4297 2000 1000 = (72, -48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4297_3 : Sblk 4297 3000 1000 = (0, 112) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4297_4 : Sblk 4297 4000 296 = (-8, -44) := by decide +kernel

theorem S_val_4297 : K41.S 4297 = (144, 0) := by
  rw [S_eq_ch 4297 [1000, 1000, 1000, 1000, 296] (by decide),
    show Sch 4297 0 [1000, 1000, 1000, 1000, 296] =
      gaddZ (Sblk 4297 0 1000) (gaddZ (Sblk 4297 1000 1000) (gaddZ (Sblk 4297 2000 1000) (gaddZ (Sblk 4297 3000 1000) (gaddZ (Sblk 4297 4000 296) ((0, 0)))))) from rfl,
    Sb_4297_0, Sb_4297_1, Sb_4297_2, Sb_4297_3, Sb_4297_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4337_0 : Sblk 4337 0 1000 = (54, -116) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4337_1 : Sblk 4337 1000 1000 = (-8, -128) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4337_2 : Sblk 4337 2000 1000 = (2, 68) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4337_3 : Sblk 4337 3000 1000 = (106, 124) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4337_4 : Sblk 4337 4000 336 = (-10, 52) := by decide +kernel

theorem S_val_4337 : K41.S 4337 = (144, 0) := by
  rw [S_eq_ch 4337 [1000, 1000, 1000, 1000, 336] (by decide),
    show Sch 4337 0 [1000, 1000, 1000, 1000, 336] =
      gaddZ (Sblk 4337 0 1000) (gaddZ (Sblk 4337 1000 1000) (gaddZ (Sblk 4337 2000 1000) (gaddZ (Sblk 4337 3000 1000) (gaddZ (Sblk 4337 4000 336) ((0, 0)))))) from rfl,
    Sb_4337_0, Sb_4337_1, Sb_4337_2, Sb_4337_3, Sb_4337_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4409_0 : Sblk 4409 0 1000 = (18, 112) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4409_1 : Sblk 4409 1000 1000 = (6, -120) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4409_2 : Sblk 4409 2000 1000 = (12, 84) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4409_3 : Sblk 4409 3000 1000 = (-60, -144) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4409_4 : Sblk 4409 4000 408 = (40, 68) := by decide +kernel

theorem S_val_4409 : K41.S 4409 = (16, 0) := by
  rw [S_eq_ch 4409 [1000, 1000, 1000, 1000, 408] (by decide),
    show Sch 4409 0 [1000, 1000, 1000, 1000, 408] =
      gaddZ (Sblk 4409 0 1000) (gaddZ (Sblk 4409 1000 1000) (gaddZ (Sblk 4409 2000 1000) (gaddZ (Sblk 4409 3000 1000) (gaddZ (Sblk 4409 4000 408) ((0, 0)))))) from rfl,
    Sb_4409_0, Sb_4409_1, Sb_4409_2, Sb_4409_3, Sb_4409_4]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4297' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4297

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4337' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4337

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4409' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4409
