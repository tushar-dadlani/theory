import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 2857, 2897, 2969 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_2857_0 : Sblk 2857 0 1000 = (220, 112) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2857_1 : Sblk 2857 1000 1000 = (-12, -24) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2857_2 : Sblk 2857 2000 856 = (192, -88) := by decide +kernel

theorem S_val_2857 : K41.S 2857 = (400, 0) := by
  rw [S_eq_ch 2857 [1000, 1000, 856] (by decide),
    show Sch 2857 0 [1000, 1000, 856] =
      gaddZ (Sblk 2857 0 1000) (gaddZ (Sblk 2857 1000 1000) (gaddZ (Sblk 2857 2000 856) ((0, 0)))) from rfl,
    Sb_2857_0, Sb_2857_1, Sb_2857_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2897_0 : Sblk 2897 0 1000 = (-20, 48) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2897_1 : Sblk 2897 1000 1000 = (66, -16) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2897_2 : Sblk 2897 2000 896 = (-30, -32) := by decide +kernel

theorem S_val_2897 : K41.S 2897 = (16, 0) := by
  rw [S_eq_ch 2897 [1000, 1000, 896] (by decide),
    show Sch 2897 0 [1000, 1000, 896] =
      gaddZ (Sblk 2897 0 1000) (gaddZ (Sblk 2897 1000 1000) (gaddZ (Sblk 2897 2000 896) ((0, 0)))) from rfl,
    Sb_2897_0, Sb_2897_1, Sb_2897_2]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_2969_0 : Sblk 2969 0 1000 = (10, -88) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2969_1 : Sblk 2969 1000 1000 = (12, 20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_2969_2 : Sblk 2969 2000 968 = (-6, 68) := by decide +kernel

theorem S_val_2969 : K41.S 2969 = (16, 0) := by
  rw [S_eq_ch 2969 [1000, 1000, 968] (by decide),
    show Sch 2969 0 [1000, 1000, 968] =
      gaddZ (Sblk 2969 0 1000) (gaddZ (Sblk 2969 1000 1000) (gaddZ (Sblk 2969 2000 968) ((0, 0)))) from rfl,
    Sb_2969_0, Sb_2969_1, Sb_2969_2]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2857' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2857

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2897' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2897

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_2969' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_2969
