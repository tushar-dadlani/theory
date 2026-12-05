import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 3041, 3049, 3169, 3257, 3329, 3449 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_3041_0 : Sblk 3041 0 1000 = (-8, -132) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3041_1 : Sblk 3041 1000 1000 = (22, -52) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3041_2 : Sblk 3041 2000 1000 = (-28, 184) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3041_3 : Sblk 3041 3000 40 = (30, 0) := by decide +kernel

theorem S_val_3041 : K41.S 3041 = (16, 0) := by
  rw [S_eq_ch 3041 [1000, 1000, 1000, 40] (by decide),
    show Sch 3041 0 [1000, 1000, 1000, 40] =
      gaddZ (Sblk 3041 0 1000) (gaddZ (Sblk 3041 1000 1000) (gaddZ (Sblk 3041 2000 1000) (gaddZ (Sblk 3041 3000 40) ((0, 0))))) from rfl,
    Sb_3041_0, Sb_3041_1, Sb_3041_2, Sb_3041_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3049_0 : Sblk 3049 0 1000 = (22, -36) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3049_1 : Sblk 3049 1000 1000 = (-18, -8) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3049_2 : Sblk 3049 2000 1000 = (16, 60) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3049_3 : Sblk 3049 3000 48 = (-4, -16) := by decide +kernel

theorem S_val_3049 : K41.S 3049 = (16, 0) := by
  rw [S_eq_ch 3049 [1000, 1000, 1000, 48] (by decide),
    show Sch 3049 0 [1000, 1000, 1000, 48] =
      gaddZ (Sblk 3049 0 1000) (gaddZ (Sblk 3049 1000 1000) (gaddZ (Sblk 3049 2000 1000) (gaddZ (Sblk 3049 3000 48) ((0, 0))))) from rfl,
    Sb_3049_0, Sb_3049_1, Sb_3049_2, Sb_3049_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3169_0 : Sblk 3169 0 1000 = (-10, -84) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3169_1 : Sblk 3169 1000 1000 = (158, 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3169_2 : Sblk 3169 2000 1000 = (-8, 116) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3169_3 : Sblk 3169 3000 168 = (4, -44) := by decide +kernel

theorem S_val_3169 : K41.S 3169 = (144, 0) := by
  rw [S_eq_ch 3169 [1000, 1000, 1000, 168] (by decide),
    show Sch 3169 0 [1000, 1000, 1000, 168] =
      gaddZ (Sblk 3169 0 1000) (gaddZ (Sblk 3169 1000 1000) (gaddZ (Sblk 3169 2000 1000) (gaddZ (Sblk 3169 3000 168) ((0, 0))))) from rfl,
    Sb_3169_0, Sb_3169_1, Sb_3169_2, Sb_3169_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3257_0 : Sblk 3257 0 1000 = (-8, -44) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3257_1 : Sblk 3257 1000 1000 = (70, -80) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3257_2 : Sblk 3257 2000 1000 = (62, 104) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3257_3 : Sblk 3257 3000 256 = (20, 20) := by decide +kernel

theorem S_val_3257 : K41.S 3257 = (144, 0) := by
  rw [S_eq_ch 3257 [1000, 1000, 1000, 256] (by decide),
    show Sch 3257 0 [1000, 1000, 1000, 256] =
      gaddZ (Sblk 3257 0 1000) (gaddZ (Sblk 3257 1000 1000) (gaddZ (Sblk 3257 2000 1000) (gaddZ (Sblk 3257 3000 256) ((0, 0))))) from rfl,
    Sb_3257_0, Sb_3257_1, Sb_3257_2, Sb_3257_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3329_0 : Sblk 3329 0 1000 = (-20, 40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3329_1 : Sblk 3329 1000 1000 = (116, -24) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3329_2 : Sblk 3329 2000 1000 = (36, -8) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3329_3 : Sblk 3329 3000 328 = (12, -8) := by decide +kernel

theorem S_val_3329 : K41.S 3329 = (144, 0) := by
  rw [S_eq_ch 3329 [1000, 1000, 1000, 328] (by decide),
    show Sch 3329 0 [1000, 1000, 1000, 328] =
      gaddZ (Sblk 3329 0 1000) (gaddZ (Sblk 3329 1000 1000) (gaddZ (Sblk 3329 2000 1000) (gaddZ (Sblk 3329 3000 328) ((0, 0))))) from rfl,
    Sb_3329_0, Sb_3329_1, Sb_3329_2, Sb_3329_3]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_3449_0 : Sblk 3449 0 1000 = (124, -28) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3449_1 : Sblk 3449 1000 1000 = (94, 60) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3449_2 : Sblk 3449 2000 1000 = (80, -76) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_3449_3 : Sblk 3449 3000 448 = (102, 44) := by decide +kernel

theorem S_val_3449 : K41.S 3449 = (400, 0) := by
  rw [S_eq_ch 3449 [1000, 1000, 1000, 448] (by decide),
    show Sch 3449 0 [1000, 1000, 1000, 448] =
      gaddZ (Sblk 3449 0 1000) (gaddZ (Sblk 3449 1000 1000) (gaddZ (Sblk 3449 2000 1000) (gaddZ (Sblk 3449 3000 448) ((0, 0))))) from rfl,
    Sb_3449_0, Sb_3449_1, Sb_3449_2, Sb_3449_3]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3041' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3041

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3049' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3049

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3169' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3169

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3257' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3257

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3329' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3329

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_3449' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_3449
