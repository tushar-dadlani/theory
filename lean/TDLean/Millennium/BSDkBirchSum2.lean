/-
  TDLean.Millennium.BSDkBirchSum2 -- **kernel evaluation of Birch's sum `S_n` for Iskra triples**, part 2:
  SK_11_3_163, SK_11_179_3, SK_107_3_19, SK_227_11_3, SK_3_19_139.
  Each block `SKblk ps lo m` (at most 1000 terms) is its own `decide +kernel` declaration (memory), and
  `SK_eq_ch` assembles them. Choice-free.
-/
import TDLean.Millennium.BSDkBirchSum

namespace TDLean.Millennium.BSD.MCx

theorem blk_11_3_163_0 : SKblk [11, 3, 163] 0 1000 = (-23, -62) := by decide +kernel

theorem blk_11_3_163_1 : SKblk [11, 3, 163] 1000 1000 = (-91, 74) := by decide +kernel

theorem blk_11_3_163_2 : SKblk [11, 3, 163] 2000 1000 = (27, 6) := by decide +kernel

theorem blk_11_3_163_3 : SKblk [11, 3, 163] 3000 1000 = (14, 112) := by decide +kernel

theorem blk_11_3_163_4 : SKblk [11, 3, 163] 4000 1000 = (78, -60) := by decide +kernel

theorem blk_11_3_163_5 : SKblk [11, 3, 163] 5000 378 = (-5, -6) := by decide +kernel

theorem SK_11_3_163 : SK [11, 3, 163] = (0, 64) := by
  rw [SK_eq_ch [11, 3, 163] [1000, 1000, 1000, 1000, 1000, 378] (by decide),
    show SKch [11, 3, 163] 0 [1000, 1000, 1000, 1000, 1000, 378] = gaddK (SKblk [11, 3, 163] 0 1000) (gaddK (SKblk [11, 3, 163] 1000 1000) (gaddK (SKblk [11, 3, 163] 2000 1000) (gaddK (SKblk [11, 3, 163] 3000 1000) (gaddK (SKblk [11, 3, 163] 4000 1000) (gaddK (SKblk [11, 3, 163] 5000 378) ((0, 0))))))) from rfl, blk_11_3_163_0, blk_11_3_163_1, blk_11_3_163_2, blk_11_3_163_3, blk_11_3_163_4, blk_11_3_163_5]
  rfl

theorem blk_11_179_3_0 : SKblk [11, 179, 3] 0 1000 = (-77, -154) := by decide +kernel

theorem blk_11_179_3_1 : SKblk [11, 179, 3] 1000 1000 = (-7, 98) := by decide +kernel

theorem blk_11_179_3_2 : SKblk [11, 179, 3] 2000 1000 = (-82, 80) := by decide +kernel

theorem blk_11_179_3_3 : SKblk [11, 179, 3] 3000 1000 = (76, 92) := by decide +kernel

theorem blk_11_179_3_4 : SKblk [11, 179, 3] 4000 1000 = (43, 46) := by decide +kernel

theorem blk_11_179_3_5 : SKblk [11, 179, 3] 5000 906 = (47, -98) := by decide +kernel

theorem SK_11_179_3 : SK [11, 179, 3] = (0, 64) := by
  rw [SK_eq_ch [11, 179, 3] [1000, 1000, 1000, 1000, 1000, 906] (by decide),
    show SKch [11, 179, 3] 0 [1000, 1000, 1000, 1000, 1000, 906] = gaddK (SKblk [11, 179, 3] 0 1000) (gaddK (SKblk [11, 179, 3] 1000 1000) (gaddK (SKblk [11, 179, 3] 2000 1000) (gaddK (SKblk [11, 179, 3] 3000 1000) (gaddK (SKblk [11, 179, 3] 4000 1000) (gaddK (SKblk [11, 179, 3] 5000 906) ((0, 0))))))) from rfl, blk_11_179_3_0, blk_11_179_3_1, blk_11_179_3_2, blk_11_179_3_3, blk_11_179_3_4, blk_11_179_3_5]
  rfl

theorem blk_107_3_19_0 : SKblk [107, 3, 19] 0 1000 = (36, 40) := by decide +kernel

theorem blk_107_3_19_1 : SKblk [107, 3, 19] 1000 1000 = (34, -24) := by decide +kernel

theorem blk_107_3_19_2 : SKblk [107, 3, 19] 2000 1000 = (23, -6) := by decide +kernel

theorem blk_107_3_19_3 : SKblk [107, 3, 19] 3000 1000 = (-4, 16) := by decide +kernel

theorem blk_107_3_19_4 : SKblk [107, 3, 19] 4000 1000 = (-72, -32) := by decide +kernel

theorem blk_107_3_19_5 : SKblk [107, 3, 19] 5000 1000 = (-7, 66) := by decide +kernel

theorem blk_107_3_19_6 : SKblk [107, 3, 19] 6000 98 = (-10, 4) := by decide +kernel

theorem SK_107_3_19 : SK [107, 3, 19] = (0, 64) := by
  rw [SK_eq_ch [107, 3, 19] [1000, 1000, 1000, 1000, 1000, 1000, 98] (by decide),
    show SKch [107, 3, 19] 0 [1000, 1000, 1000, 1000, 1000, 1000, 98] = gaddK (SKblk [107, 3, 19] 0 1000) (gaddK (SKblk [107, 3, 19] 1000 1000) (gaddK (SKblk [107, 3, 19] 2000 1000) (gaddK (SKblk [107, 3, 19] 3000 1000) (gaddK (SKblk [107, 3, 19] 4000 1000) (gaddK (SKblk [107, 3, 19] 5000 1000) (gaddK (SKblk [107, 3, 19] 6000 98) ((0, 0)))))))) from rfl, blk_107_3_19_0, blk_107_3_19_1, blk_107_3_19_2, blk_107_3_19_3, blk_107_3_19_4, blk_107_3_19_5, blk_107_3_19_6]
  rfl

theorem blk_227_11_3_0 : SKblk [227, 11, 3] 0 1000 = (136, -36) := by decide +kernel

theorem blk_227_11_3_1 : SKblk [227, 11, 3] 1000 1000 = (5, -86) := by decide +kernel

theorem blk_227_11_3_2 : SKblk [227, 11, 3] 2000 1000 = (-63, 194) := by decide +kernel

theorem blk_227_11_3_3 : SKblk [227, 11, 3] 3000 1000 = (-4, -108) := by decide +kernel

theorem blk_227_11_3_4 : SKblk [227, 11, 3] 4000 1000 = (-16, 112) := by decide +kernel

theorem blk_227_11_3_5 : SKblk [227, 11, 3] 5000 1000 = (80, 152) := by decide +kernel

theorem blk_227_11_3_6 : SKblk [227, 11, 3] 6000 1000 = (-109, -110) := by decide +kernel

theorem blk_227_11_3_7 : SKblk [227, 11, 3] 7000 490 = (-29, -54) := by decide +kernel

theorem SK_227_11_3 : SK [227, 11, 3] = (0, 64) := by
  rw [SK_eq_ch [227, 11, 3] [1000, 1000, 1000, 1000, 1000, 1000, 1000, 490] (by decide),
    show SKch [227, 11, 3] 0 [1000, 1000, 1000, 1000, 1000, 1000, 1000, 490] = gaddK (SKblk [227, 11, 3] 0 1000) (gaddK (SKblk [227, 11, 3] 1000 1000) (gaddK (SKblk [227, 11, 3] 2000 1000) (gaddK (SKblk [227, 11, 3] 3000 1000) (gaddK (SKblk [227, 11, 3] 4000 1000) (gaddK (SKblk [227, 11, 3] 5000 1000) (gaddK (SKblk [227, 11, 3] 6000 1000) (gaddK (SKblk [227, 11, 3] 7000 490) ((0, 0))))))))) from rfl, blk_227_11_3_0, blk_227_11_3_1, blk_227_11_3_2, blk_227_11_3_3, blk_227_11_3_4, blk_227_11_3_5, blk_227_11_3_6, blk_227_11_3_7]
  rfl

theorem blk_3_19_139_0 : SKblk [3, 19, 139] 0 1000 = (39, 34) := by decide +kernel

theorem blk_3_19_139_1 : SKblk [3, 19, 139] 1000 1000 = (69, 34) := by decide +kernel

theorem blk_3_19_139_2 : SKblk [3, 19, 139] 2000 1000 = (94, 100) := by decide +kernel

theorem blk_3_19_139_3 : SKblk [3, 19, 139] 3000 1000 = (-13, -134) := by decide +kernel

theorem blk_3_19_139_4 : SKblk [3, 19, 139] 4000 1000 = (18, -120) := by decide +kernel

theorem blk_3_19_139_5 : SKblk [3, 19, 139] 5000 1000 = (-114, 88) := by decide +kernel

theorem blk_3_19_139_6 : SKblk [3, 19, 139] 6000 1000 = (-60, 28) := by decide +kernel

theorem blk_3_19_139_7 : SKblk [3, 19, 139] 7000 922 = (-33, 34) := by decide +kernel

theorem SK_3_19_139 : SK [3, 19, 139] = (0, 64) := by
  rw [SK_eq_ch [3, 19, 139] [1000, 1000, 1000, 1000, 1000, 1000, 1000, 922] (by decide),
    show SKch [3, 19, 139] 0 [1000, 1000, 1000, 1000, 1000, 1000, 1000, 922] = gaddK (SKblk [3, 19, 139] 0 1000) (gaddK (SKblk [3, 19, 139] 1000 1000) (gaddK (SKblk [3, 19, 139] 2000 1000) (gaddK (SKblk [3, 19, 139] 3000 1000) (gaddK (SKblk [3, 19, 139] 4000 1000) (gaddK (SKblk [3, 19, 139] 5000 1000) (gaddK (SKblk [3, 19, 139] 6000 1000) (gaddK (SKblk [3, 19, 139] 7000 922) ((0, 0))))))))) from rfl, blk_3_19_139_0, blk_3_19_139_1, blk_3_19_139_2, blk_3_19_139_3, blk_3_19_139_4, blk_3_19_139_5, blk_3_19_139_6, blk_3_19_139_7]
  rfl

end TDLean.Millennium.BSD.MCx
