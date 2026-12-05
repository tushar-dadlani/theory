import TDLean.Millennium.BSDp1SmallS

/-!
# Birch's sum `S_p` for the Zhao primes 4673, 4937 (kernel computation)

Each block of at most 1000 terms is its own `decide +kernel` declaration (kernel memory);
`S_val_p` assembles them by `S_eq_ch`. Used in `BSDp1SmallSAll`. Tier `[propext]`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem Sb_4673_0 : Sblk 4673 0 1000 = (50, -20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4673_1 : Sblk 4673 1000 1000 = (14, -40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4673_2 : Sblk 4673 2000 1000 = (-54, 32) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4673_3 : Sblk 4673 3000 1000 = (-42, 84) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4673_4 : Sblk 4673 4000 672 = (48, -56) := by decide +kernel

theorem S_val_4673 : K41.S 4673 = (16, 0) := by
  rw [S_eq_ch 4673 [1000, 1000, 1000, 1000, 672] (by decide),
    show Sch 4673 0 [1000, 1000, 1000, 1000, 672] =
      gaddZ (Sblk 4673 0 1000) (gaddZ (Sblk 4673 1000 1000) (gaddZ (Sblk 4673 2000 1000) (gaddZ (Sblk 4673 3000 1000) (gaddZ (Sblk 4673 4000 672) ((0, 0)))))) from rfl,
    Sb_4673_0, Sb_4673_1, Sb_4673_2, Sb_4673_3, Sb_4673_4]
  rfl

set_option maxRecDepth 100000 in
theorem Sb_4937_0 : Sblk 4937 0 1000 = (-62, -40) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4937_1 : Sblk 4937 1000 1000 = (188, -152) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4937_2 : Sblk 4937 2000 1000 = (-94, 20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4937_3 : Sblk 4937 3000 1000 = (200, 172) := by decide +kernel

set_option maxRecDepth 100000 in
theorem Sb_4937_4 : Sblk 4937 4000 936 = (-88, 0) := by decide +kernel

theorem S_val_4937 : K41.S 4937 = (144, 0) := by
  rw [S_eq_ch 4937 [1000, 1000, 1000, 1000, 936] (by decide),
    show Sch 4937 0 [1000, 1000, 1000, 1000, 936] =
      gaddZ (Sblk 4937 0 1000) (gaddZ (Sblk 4937 1000 1000) (gaddZ (Sblk 4937 2000 1000) (gaddZ (Sblk 4937 3000 1000) (gaddZ (Sblk 4937 4000 936) ((0, 0)))))) from rfl,
    Sb_4937_0, Sb_4937_1, Sb_4937_2, Sb_4937_3, Sb_4937_4]
  rfl

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4673' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4673

/-- info: 'TDLean.Millennium.BSD.ZC.S_val_4937' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_val_4937
