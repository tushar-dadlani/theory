import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 17, 73, 89, 97, 193, 233, 241, 281, 401, 433, 449, 601, 617, 641, 673, 769, 929, 937, 977, 1009, 1033, 1049, 1097, 1193, 1289, 1297, 1361, 1409, 1433, 1481, 1489, 1609, 1697 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_17_0 : Sblk 17 0 16 = (16, 0) := by decide +kernel

theorem S_val_17 : K41.S 17 = (16, 0) := by
  rw [S_eq_ch 17 [16] (by decide),
    show Sch 17 0 [16] =
      gaddZ (Sblk 17 0 16) ((0, 0)) from rfl,
    Sb_17_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_73_0 : Sblk 73 0 72 = (16, 0) := by decide +kernel

theorem S_val_73 : K41.S 73 = (16, 0) := by
  rw [S_eq_ch 73 [72] (by decide),
    show Sch 73 0 [72] =
      gaddZ (Sblk 73 0 72) ((0, 0)) from rfl,
    Sb_73_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_89_0 : Sblk 89 0 88 = (16, 0) := by decide +kernel

theorem S_val_89 : K41.S 89 = (16, 0) := by
  rw [S_eq_ch 89 [88] (by decide),
    show Sch 89 0 [88] =
      gaddZ (Sblk 89 0 88) ((0, 0)) from rfl,
    Sb_89_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_97_0 : Sblk 97 0 96 = (16, 0) := by decide +kernel

theorem S_val_97 : K41.S 97 = (16, 0) := by
  rw [S_eq_ch 97 [96] (by decide),
    show Sch 97 0 [96] =
      gaddZ (Sblk 97 0 96) ((0, 0)) from rfl,
    Sb_97_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_193_0 : Sblk 193 0 192 = (16, 0) := by decide +kernel

theorem S_val_193 : K41.S 193 = (16, 0) := by
  rw [S_eq_ch 193 [192] (by decide),
    show Sch 193 0 [192] =
      gaddZ (Sblk 193 0 192) ((0, 0)) from rfl,
    Sb_193_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_233_0 : Sblk 233 0 232 = (16, 0) := by decide +kernel

theorem S_val_233 : K41.S 233 = (16, 0) := by
  rw [S_eq_ch 233 [232] (by decide),
    show Sch 233 0 [232] =
      gaddZ (Sblk 233 0 232) ((0, 0)) from rfl,
    Sb_233_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_241_0 : Sblk 241 0 240 = (16, 0) := by decide +kernel

theorem S_val_241 : K41.S 241 = (16, 0) := by
  rw [S_eq_ch 241 [240] (by decide),
    show Sch 241 0 [240] =
      gaddZ (Sblk 241 0 240) ((0, 0)) from rfl,
    Sb_241_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_281_0 : Sblk 281 0 280 = (16, 0) := by decide +kernel

theorem S_val_281 : K41.S 281 = (16, 0) := by
  rw [S_eq_ch 281 [280] (by decide),
    show Sch 281 0 [280] =
      gaddZ (Sblk 281 0 280) ((0, 0)) from rfl,
    Sb_281_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_401_0 : Sblk 401 0 400 = (16, 0) := by decide +kernel

theorem S_val_401 : K41.S 401 = (16, 0) := by
  rw [S_eq_ch 401 [400] (by decide),
    show Sch 401 0 [400] =
      gaddZ (Sblk 401 0 400) ((0, 0)) from rfl,
    Sb_401_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_433_0 : Sblk 433 0 432 = (144, 0) := by decide +kernel

theorem S_val_433 : K41.S 433 = (144, 0) := by
  rw [S_eq_ch 433 [432] (by decide),
    show Sch 433 0 [432] =
      gaddZ (Sblk 433 0 432) ((0, 0)) from rfl,
    Sb_433_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_449_0 : Sblk 449 0 448 = (16, 0) := by decide +kernel

theorem S_val_449 : K41.S 449 = (16, 0) := by
  rw [S_eq_ch 449 [448] (by decide),
    show Sch 449 0 [448] =
      gaddZ (Sblk 449 0 448) ((0, 0)) from rfl,
    Sb_449_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_601_0 : Sblk 601 0 600 = (16, 0) := by decide +kernel

theorem S_val_601 : K41.S 601 = (16, 0) := by
  rw [S_eq_ch 601 [600] (by decide),
    show Sch 601 0 [600] =
      gaddZ (Sblk 601 0 600) ((0, 0)) from rfl,
    Sb_601_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_617_0 : Sblk 617 0 616 = (16, 0) := by decide +kernel

theorem S_val_617 : K41.S 617 = (16, 0) := by
  rw [S_eq_ch 617 [616] (by decide),
    show Sch 617 0 [616] =
      gaddZ (Sblk 617 0 616) ((0, 0)) from rfl,
    Sb_617_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_641_0 : Sblk 641 0 640 = (16, 0) := by decide +kernel

theorem S_val_641 : K41.S 641 = (16, 0) := by
  rw [S_eq_ch 641 [640] (by decide),
    show Sch 641 0 [640] =
      gaddZ (Sblk 641 0 640) ((0, 0)) from rfl,
    Sb_641_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_673_0 : Sblk 673 0 672 = (144, 0) := by decide +kernel

theorem S_val_673 : K41.S 673 = (144, 0) := by
  rw [S_eq_ch 673 [672] (by decide),
    show Sch 673 0 [672] =
      gaddZ (Sblk 673 0 672) ((0, 0)) from rfl,
    Sb_673_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_769_0 : Sblk 769 0 768 = (16, 0) := by decide +kernel

theorem S_val_769 : K41.S 769 = (16, 0) := by
  rw [S_eq_ch 769 [768] (by decide),
    show Sch 769 0 [768] =
      gaddZ (Sblk 769 0 768) ((0, 0)) from rfl,
    Sb_769_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_929_0 : Sblk 929 0 928 = (16, 0) := by decide +kernel

theorem S_val_929 : K41.S 929 = (16, 0) := by
  rw [S_eq_ch 929 [928] (by decide),
    show Sch 929 0 [928] =
      gaddZ (Sblk 929 0 928) ((0, 0)) from rfl,
    Sb_929_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_937_0 : Sblk 937 0 936 = (16, 0) := by decide +kernel

theorem S_val_937 : K41.S 937 = (16, 0) := by
  rw [S_eq_ch 937 [936] (by decide),
    show Sch 937 0 [936] =
      gaddZ (Sblk 937 0 936) ((0, 0)) from rfl,
    Sb_937_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_977_0 : Sblk 977 0 976 = (16, 0) := by decide +kernel

theorem S_val_977 : K41.S 977 = (16, 0) := by
  rw [S_eq_ch 977 [976] (by decide),
    show Sch 977 0 [976] =
      gaddZ (Sblk 977 0 976) ((0, 0)) from rfl,
    Sb_977_0]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1009_0 : Sblk 1009 0 1000 = (8, 4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1009_1 : Sblk 1009 1000 8 = (8, -4) := by decide +kernel

theorem S_val_1009 : K41.S 1009 = (16, 0) := by
  rw [S_eq_ch 1009 [1000, 8] (by decide),
    show Sch 1009 0 [1000, 8] =
      gaddZ (Sblk 1009 0 1000) (gaddZ (Sblk 1009 1000 8) ((0, 0))) from rfl,
    Sb_1009_0, Sb_1009_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1033_0 : Sblk 1033 0 1000 = (10, 0) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1033_1 : Sblk 1033 1000 32 = (6, 0) := by decide +kernel

theorem S_val_1033 : K41.S 1033 = (16, 0) := by
  rw [S_eq_ch 1033 [1000, 32] (by decide),
    show Sch 1033 0 [1000, 32] =
      gaddZ (Sblk 1033 0 1000) (gaddZ (Sblk 1033 1000 32) ((0, 0))) from rfl,
    Sb_1033_0, Sb_1033_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1049_0 : Sblk 1049 0 1000 = (0, 4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1049_1 : Sblk 1049 1000 48 = (16, -4) := by decide +kernel

theorem S_val_1049 : K41.S 1049 = (16, 0) := by
  rw [S_eq_ch 1049 [1000, 48] (by decide),
    show Sch 1049 0 [1000, 48] =
      gaddZ (Sblk 1049 0 1000) (gaddZ (Sblk 1049 1000 48) ((0, 0))) from rfl,
    Sb_1049_0, Sb_1049_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1097_0 : Sblk 1097 0 1000 = (12, -4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1097_1 : Sblk 1097 1000 96 = (4, 4) := by decide +kernel

theorem S_val_1097 : K41.S 1097 = (16, 0) := by
  rw [S_eq_ch 1097 [1000, 96] (by decide),
    show Sch 1097 0 [1000, 96] =
      gaddZ (Sblk 1097 0 1000) (gaddZ (Sblk 1097 1000 96) ((0, 0))) from rfl,
    Sb_1097_0, Sb_1097_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1193_0 : Sblk 1193 0 1000 = (38, -52) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1193_1 : Sblk 1193 1000 192 = (-22, 52) := by decide +kernel

theorem S_val_1193 : K41.S 1193 = (16, 0) := by
  rw [S_eq_ch 1193 [1000, 192] (by decide),
    show Sch 1193 0 [1000, 192] =
      gaddZ (Sblk 1193 0 1000) (gaddZ (Sblk 1193 1000 192) ((0, 0))) from rfl,
    Sb_1193_0, Sb_1193_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1289_0 : Sblk 1289 0 1000 = (46, 20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1289_1 : Sblk 1289 1000 288 = (-30, -20) := by decide +kernel

theorem S_val_1289 : K41.S 1289 = (16, 0) := by
  rw [S_eq_ch 1289 [1000, 288] (by decide),
    show Sch 1289 0 [1000, 288] =
      gaddZ (Sblk 1289 0 1000) (gaddZ (Sblk 1289 1000 288) ((0, 0))) from rfl,
    Sb_1289_0, Sb_1289_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1297_0 : Sblk 1297 0 1000 = (118, -100) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1297_1 : Sblk 1297 1000 296 = (26, 100) := by decide +kernel

theorem S_val_1297 : K41.S 1297 = (144, 0) := by
  rw [S_eq_ch 1297 [1000, 296] (by decide),
    show Sch 1297 0 [1000, 296] =
      gaddZ (Sblk 1297 0 1000) (gaddZ (Sblk 1297 1000 296) ((0, 0))) from rfl,
    Sb_1297_0, Sb_1297_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1361_0 : Sblk 1361 0 1000 = (134, 48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1361_1 : Sblk 1361 1000 360 = (10, -48) := by decide +kernel

theorem S_val_1361 : K41.S 1361 = (144, 0) := by
  rw [S_eq_ch 1361 [1000, 360] (by decide),
    show Sch 1361 0 [1000, 360] =
      gaddZ (Sblk 1361 0 1000) (gaddZ (Sblk 1361 1000 360) ((0, 0))) from rfl,
    Sb_1361_0, Sb_1361_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1409_0 : Sblk 1409 0 1000 = (-44, -4) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1409_1 : Sblk 1409 1000 408 = (60, 4) := by decide +kernel

theorem S_val_1409 : K41.S 1409 = (16, 0) := by
  rw [S_eq_ch 1409 [1000, 408] (by decide),
    show Sch 1409 0 [1000, 408] =
      gaddZ (Sblk 1409 0 1000) (gaddZ (Sblk 1409 1000 408) ((0, 0))) from rfl,
    Sb_1409_0, Sb_1409_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1433_0 : Sblk 1433 0 1000 = (96, 48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1433_1 : Sblk 1433 1000 432 = (48, -48) := by decide +kernel

theorem S_val_1433 : K41.S 1433 = (144, 0) := by
  rw [S_eq_ch 1433 [1000, 432] (by decide),
    show Sch 1433 0 [1000, 432] =
      gaddZ (Sblk 1433 0 1000) (gaddZ (Sblk 1433 1000 432) ((0, 0))) from rfl,
    Sb_1433_0, Sb_1433_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1481_0 : Sblk 1481 0 1000 = (114, 32) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1481_1 : Sblk 1481 1000 480 = (30, -32) := by decide +kernel

theorem S_val_1481 : K41.S 1481 = (144, 0) := by
  rw [S_eq_ch 1481 [1000, 480] (by decide),
    show Sch 1481 0 [1000, 480] =
      gaddZ (Sblk 1481 0 1000) (gaddZ (Sblk 1481 1000 480) ((0, 0))) from rfl,
    Sb_1481_0, Sb_1481_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1489_0 : Sblk 1489 0 1000 = (14, -28) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1489_1 : Sblk 1489 1000 488 = (2, 28) := by decide +kernel

theorem S_val_1489 : K41.S 1489 = (16, 0) := by
  rw [S_eq_ch 1489 [1000, 488] (by decide),
    show Sch 1489 0 [1000, 488] =
      gaddZ (Sblk 1489 0 1000) (gaddZ (Sblk 1489 1000 488) ((0, 0))) from rfl,
    Sb_1489_0, Sb_1489_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1609_0 : Sblk 1609 0 1000 = (118, -84) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1609_1 : Sblk 1609 1000 608 = (26, 84) := by decide +kernel

theorem S_val_1609 : K41.S 1609 = (144, 0) := by
  rw [S_eq_ch 1609 [1000, 608] (by decide),
    show Sch 1609 0 [1000, 608] =
      gaddZ (Sblk 1609 0 1000) (gaddZ (Sblk 1609 1000 608) ((0, 0))) from rfl,
    Sb_1609_0, Sb_1609_1]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_1697_0 : Sblk 1697 0 1000 = (52, -60) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_1697_1 : Sblk 1697 1000 696 = (92, 60) := by decide +kernel

theorem S_val_1697 : K41.S 1697 = (144, 0) := by
  rw [S_eq_ch 1697 [1000, 696] (by decide),
    show Sch 1697 0 [1000, 696] =
      gaddZ (Sblk 1697 0 1000) (gaddZ (Sblk 1697 1000 696) ((0, 0))) from rfl,
    Sb_1697_0, Sb_1697_1]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_17' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_17

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_73' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_73

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_89' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_89

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_97' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_97

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_193' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_193

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_233' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_233

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_241' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_241

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_281' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_281

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_401' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_401

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_433' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_433

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_449' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_449

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_601' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_601

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_617' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_617

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_641' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_641

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_673' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_673

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_769' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_769

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_929' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_929

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_937' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_937

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_977' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_977

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1009' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1009

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1033' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1033

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1049' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1049

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1097' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1097

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1193' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1193

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1289' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1289

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1297' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1297

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1361' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1361

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1409' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1409

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1433' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1433

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1481' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1481

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1489' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1489

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1609' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1609

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_1697' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_1697
