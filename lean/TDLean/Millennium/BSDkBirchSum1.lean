/-
  TDLean.Millennium.BSDkBirchSum1 -- **kernel evaluation of Birch's sum `S_n` for Iskra triples**, part 1:
  SK_11_59_3, SK_11_3_67, SK_3_19_43, SK_83_11_3, SK_59_3_19, SK_107_11_3, SK_3_67_19, SK_131_11_3.
  Each block `SKblk ps lo m` (at most 1000 terms) is its own `decide +kernel` declaration (memory), and
  `SK_eq_ch` assembles them. Choice-free.
-/
import TDLean.Millennium.BSDkBirchSum

namespace TDLean.Millennium.BSD.MCx

theorem blk_11_59_3_0 : SKblk [11, 59, 3] 0 1000 = (-39, 26) := by decide +kernel

theorem blk_11_59_3_1 : SKblk [11, 59, 3] 1000 946 = (39, 38) := by decide +kernel

theorem SK_11_59_3 : SK [11, 59, 3] = (0, 64) := by
  rw [SK_eq_ch [11, 59, 3] [1000, 946] (by decide),
    show SKch [11, 59, 3] 0 [1000, 946] = gaddK (SKblk [11, 59, 3] 0 1000) (gaddK (SKblk [11, 59, 3] 1000 946) ((0, 0))) from rfl, blk_11_59_3_0, blk_11_59_3_1]
  rfl

theorem blk_11_3_67_0 : SKblk [11, 3, 67] 0 1000 = (84, 52) := by decide +kernel

theorem blk_11_3_67_1 : SKblk [11, 3, 67] 1000 1000 = (-37, -22) := by decide +kernel

theorem blk_11_3_67_2 : SKblk [11, 3, 67] 2000 210 = (-47, 34) := by decide +kernel

theorem SK_11_3_67 : SK [11, 3, 67] = (0, 64) := by
  rw [SK_eq_ch [11, 3, 67] [1000, 1000, 210] (by decide),
    show SKch [11, 3, 67] 0 [1000, 1000, 210] = gaddK (SKblk [11, 3, 67] 0 1000) (gaddK (SKblk [11, 3, 67] 1000 1000) (gaddK (SKblk [11, 3, 67] 2000 210) ((0, 0)))) from rfl, blk_11_3_67_0, blk_11_3_67_1, blk_11_3_67_2]
  rfl

theorem blk_3_19_43_0 : SKblk [3, 19, 43] 0 1000 = (11, 78) := by decide +kernel

theorem blk_3_19_43_1 : SKblk [3, 19, 43] 1000 1000 = (52, -28) := by decide +kernel

theorem blk_3_19_43_2 : SKblk [3, 19, 43] 2000 450 = (-63, 14) := by decide +kernel

theorem SK_3_19_43 : SK [3, 19, 43] = (0, 64) := by
  rw [SK_eq_ch [3, 19, 43] [1000, 1000, 450] (by decide),
    show SKch [3, 19, 43] 0 [1000, 1000, 450] = gaddK (SKblk [3, 19, 43] 0 1000) (gaddK (SKblk [3, 19, 43] 1000 1000) (gaddK (SKblk [3, 19, 43] 2000 450) ((0, 0)))) from rfl, blk_3_19_43_0, blk_3_19_43_1, blk_3_19_43_2]
  rfl

theorem blk_83_11_3_0 : SKblk [83, 11, 3] 0 1000 = (-70, -16) := by decide +kernel

theorem blk_83_11_3_1 : SKblk [83, 11, 3] 1000 1000 = (41, 118) := by decide +kernel

theorem blk_83_11_3_2 : SKblk [83, 11, 3] 2000 738 = (29, -38) := by decide +kernel

theorem SK_83_11_3 : SK [83, 11, 3] = (0, 64) := by
  rw [SK_eq_ch [83, 11, 3] [1000, 1000, 738] (by decide),
    show SKch [83, 11, 3] 0 [1000, 1000, 738] = gaddK (SKblk [83, 11, 3] 0 1000) (gaddK (SKblk [83, 11, 3] 1000 1000) (gaddK (SKblk [83, 11, 3] 2000 738) ((0, 0)))) from rfl, blk_83_11_3_0, blk_83_11_3_1, blk_83_11_3_2]
  rfl

theorem blk_59_3_19_0 : SKblk [59, 3, 19] 0 1000 = (-5, 122) := by decide +kernel

theorem blk_59_3_19_1 : SKblk [59, 3, 19] 1000 1000 = (-40, 200) := by decide +kernel

theorem blk_59_3_19_2 : SKblk [59, 3, 19] 2000 1000 = (42, 240) := by decide +kernel

theorem blk_59_3_19_3 : SKblk [59, 3, 19] 3000 362 = (3, 14) := by decide +kernel

theorem SK_59_3_19 : SK [59, 3, 19] = (0, 576) := by
  rw [SK_eq_ch [59, 3, 19] [1000, 1000, 1000, 362] (by decide),
    show SKch [59, 3, 19] 0 [1000, 1000, 1000, 362] = gaddK (SKblk [59, 3, 19] 0 1000) (gaddK (SKblk [59, 3, 19] 1000 1000) (gaddK (SKblk [59, 3, 19] 2000 1000) (gaddK (SKblk [59, 3, 19] 3000 362) ((0, 0))))) from rfl, blk_59_3_19_0, blk_59_3_19_1, blk_59_3_19_2, blk_59_3_19_3]
  rfl

theorem blk_107_11_3_0 : SKblk [107, 11, 3] 0 1000 = (149, -6) := by decide +kernel

theorem blk_107_11_3_1 : SKblk [107, 11, 3] 1000 1000 = (45, 22) := by decide +kernel

theorem blk_107_11_3_2 : SKblk [107, 11, 3] 2000 1000 = (-15, 54) := by decide +kernel

theorem blk_107_11_3_3 : SKblk [107, 11, 3] 3000 530 = (-179, -6) := by decide +kernel

theorem SK_107_11_3 : SK [107, 11, 3] = (0, 64) := by
  rw [SK_eq_ch [107, 11, 3] [1000, 1000, 1000, 530] (by decide),
    show SKch [107, 11, 3] 0 [1000, 1000, 1000, 530] = gaddK (SKblk [107, 11, 3] 0 1000) (gaddK (SKblk [107, 11, 3] 1000 1000) (gaddK (SKblk [107, 11, 3] 2000 1000) (gaddK (SKblk [107, 11, 3] 3000 530) ((0, 0))))) from rfl, blk_107_11_3_0, blk_107_11_3_1, blk_107_11_3_2, blk_107_11_3_3]
  rfl

theorem blk_3_67_19_0 : SKblk [3, 67, 19] 0 1000 = (18, 60) := by decide +kernel

theorem blk_3_67_19_1 : SKblk [3, 67, 19] 1000 1000 = (121, -42) := by decide +kernel

theorem blk_3_67_19_2 : SKblk [3, 67, 19] 2000 1000 = (-142, -28) := by decide +kernel

theorem blk_3_67_19_3 : SKblk [3, 67, 19] 3000 818 = (3, 74) := by decide +kernel

theorem SK_3_67_19 : SK [3, 67, 19] = (0, 64) := by
  rw [SK_eq_ch [3, 67, 19] [1000, 1000, 1000, 818] (by decide),
    show SKch [3, 67, 19] 0 [1000, 1000, 1000, 818] = gaddK (SKblk [3, 67, 19] 0 1000) (gaddK (SKblk [3, 67, 19] 1000 1000) (gaddK (SKblk [3, 67, 19] 2000 1000) (gaddK (SKblk [3, 67, 19] 3000 818) ((0, 0))))) from rfl, blk_3_67_19_0, blk_3_67_19_1, blk_3_67_19_2, blk_3_67_19_3]
  rfl

theorem blk_131_11_3_0 : SKblk [131, 11, 3] 0 1000 = (-50, -76) := by decide +kernel

theorem blk_131_11_3_1 : SKblk [131, 11, 3] 1000 1000 = (-80, 136) := by decide +kernel

theorem blk_131_11_3_2 : SKblk [131, 11, 3] 2000 1000 = (49, 46) := by decide +kernel

theorem blk_131_11_3_3 : SKblk [131, 11, 3] 3000 1000 = (66, 0) := by decide +kernel

theorem blk_131_11_3_4 : SKblk [131, 11, 3] 4000 322 = (15, -42) := by decide +kernel

theorem SK_131_11_3 : SK [131, 11, 3] = (0, 64) := by
  rw [SK_eq_ch [131, 11, 3] [1000, 1000, 1000, 1000, 322] (by decide),
    show SKch [131, 11, 3] 0 [1000, 1000, 1000, 1000, 322] = gaddK (SKblk [131, 11, 3] 0 1000) (gaddK (SKblk [131, 11, 3] 1000 1000) (gaddK (SKblk [131, 11, 3] 2000 1000) (gaddK (SKblk [131, 11, 3] 3000 1000) (gaddK (SKblk [131, 11, 3] 4000 322) ((0, 0)))))) from rfl, blk_131_11_3_0, blk_131_11_3_1, blk_131_11_3_2, blk_131_11_3_3, blk_131_11_3_4]
  rfl

end TDLean.Millennium.BSD.MCx
