/-
  TDLean.Millennium.BSDkBirchSum3 -- **kernel evaluation of Birch's sum `S_n` for Iskra triples**, part 3:
  SK_11_251_3, SK_3_43_67, SK_19_43_11, SK_3_19_163.
  Each block `SKblk ps lo m` (at most 1000 terms) is its own `decide +kernel` declaration (memory), and
  `SK_eq_ch` assembles them. Choice-free.
-/
import TDLean.Millennium.BSDkBirchSum

namespace TDLean.Millennium.BSD.MCx

theorem blk_11_251_3_0 : SKblk [11, 251, 3] 0 1000 = (163, 2) := by decide +kernel

theorem blk_11_251_3_1 : SKblk [11, 251, 3] 1000 1000 = (15, 122) := by decide +kernel

theorem blk_11_251_3_2 : SKblk [11, 251, 3] 2000 1000 = (-1, 26) := by decide +kernel

theorem blk_11_251_3_3 : SKblk [11, 251, 3] 3000 1000 = (-67, -62) := by decide +kernel

theorem blk_11_251_3_4 : SKblk [11, 251, 3] 4000 1000 = (1, -154) := by decide +kernel

theorem blk_11_251_3_5 : SKblk [11, 251, 3] 5000 1000 = (73, -18) := by decide +kernel

theorem blk_11_251_3_6 : SKblk [11, 251, 3] 6000 1000 = (21, 126) := by decide +kernel

theorem blk_11_251_3_7 : SKblk [11, 251, 3] 7000 1000 = (-103, 66) := by decide +kernel

theorem blk_11_251_3_8 : SKblk [11, 251, 3] 8000 282 = (-102, -44) := by decide +kernel

theorem SK_11_251_3 : SK [11, 251, 3] = (0, 64) := by
  rw [SK_eq_ch [11, 251, 3] [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 282] (by decide),
    show SKch [11, 251, 3] 0 [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 282] = gaddK (SKblk [11, 251, 3] 0 1000) (gaddK (SKblk [11, 251, 3] 1000 1000) (gaddK (SKblk [11, 251, 3] 2000 1000) (gaddK (SKblk [11, 251, 3] 3000 1000) (gaddK (SKblk [11, 251, 3] 4000 1000) (gaddK (SKblk [11, 251, 3] 5000 1000) (gaddK (SKblk [11, 251, 3] 6000 1000) (gaddK (SKblk [11, 251, 3] 7000 1000) (gaddK (SKblk [11, 251, 3] 8000 282) ((0, 0)))))))))) from rfl, blk_11_251_3_0, blk_11_251_3_1, blk_11_251_3_2, blk_11_251_3_3, blk_11_251_3_4, blk_11_251_3_5, blk_11_251_3_6, blk_11_251_3_7, blk_11_251_3_8]
  rfl

theorem blk_3_43_67_0 : SKblk [3, 43, 67] 0 1000 = (7, -34) := by decide +kernel

theorem blk_3_43_67_1 : SKblk [3, 43, 67] 1000 1000 = (-6, 20) := by decide +kernel

theorem blk_3_43_67_2 : SKblk [3, 43, 67] 2000 1000 = (6, 52) := by decide +kernel

theorem blk_3_43_67_3 : SKblk [3, 43, 67] 3000 1000 = (83, -2) := by decide +kernel

theorem blk_3_43_67_4 : SKblk [3, 43, 67] 4000 1000 = (-59, 22) := by decide +kernel

theorem blk_3_43_67_5 : SKblk [3, 43, 67] 5000 1000 = (40, -32) := by decide +kernel

theorem blk_3_43_67_6 : SKblk [3, 43, 67] 6000 1000 = (-18, 84) := by decide +kernel

theorem blk_3_43_67_7 : SKblk [3, 43, 67] 7000 1000 = (-91, 14) := by decide +kernel

theorem blk_3_43_67_8 : SKblk [3, 43, 67] 8000 642 = (38, -60) := by decide +kernel

theorem SK_3_43_67 : SK [3, 43, 67] = (0, 64) := by
  rw [SK_eq_ch [3, 43, 67] [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 642] (by decide),
    show SKch [3, 43, 67] 0 [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 642] = gaddK (SKblk [3, 43, 67] 0 1000) (gaddK (SKblk [3, 43, 67] 1000 1000) (gaddK (SKblk [3, 43, 67] 2000 1000) (gaddK (SKblk [3, 43, 67] 3000 1000) (gaddK (SKblk [3, 43, 67] 4000 1000) (gaddK (SKblk [3, 43, 67] 5000 1000) (gaddK (SKblk [3, 43, 67] 6000 1000) (gaddK (SKblk [3, 43, 67] 7000 1000) (gaddK (SKblk [3, 43, 67] 8000 642) ((0, 0)))))))))) from rfl, blk_3_43_67_0, blk_3_43_67_1, blk_3_43_67_2, blk_3_43_67_3, blk_3_43_67_4, blk_3_43_67_5, blk_3_43_67_6, blk_3_43_67_7, blk_3_43_67_8]
  rfl

theorem blk_19_43_11_0 : SKblk [19, 43, 11] 0 1000 = (-68, 24) := by decide +kernel

theorem blk_19_43_11_1 : SKblk [19, 43, 11] 1000 1000 = (119, 6) := by decide +kernel

theorem blk_19_43_11_2 : SKblk [19, 43, 11] 2000 1000 = (-20, 100) := by decide +kernel

theorem blk_19_43_11_3 : SKblk [19, 43, 11] 3000 1000 = (-38, 148) := by decide +kernel

theorem blk_19_43_11_4 : SKblk [19, 43, 11] 4000 1000 = (37, 30) := by decide +kernel

theorem blk_19_43_11_5 : SKblk [19, 43, 11] 5000 1000 = (28, 168) := by decide +kernel

theorem blk_19_43_11_6 : SKblk [19, 43, 11] 6000 1000 = (-11, 70) := by decide +kernel

theorem blk_19_43_11_7 : SKblk [19, 43, 11] 7000 1000 = (-120, 8) := by decide +kernel

theorem blk_19_43_11_8 : SKblk [19, 43, 11] 8000 986 = (73, 22) := by decide +kernel

theorem SK_19_43_11 : SK [19, 43, 11] = (0, 576) := by
  rw [SK_eq_ch [19, 43, 11] [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 986] (by decide),
    show SKch [19, 43, 11] 0 [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 986] = gaddK (SKblk [19, 43, 11] 0 1000) (gaddK (SKblk [19, 43, 11] 1000 1000) (gaddK (SKblk [19, 43, 11] 2000 1000) (gaddK (SKblk [19, 43, 11] 3000 1000) (gaddK (SKblk [19, 43, 11] 4000 1000) (gaddK (SKblk [19, 43, 11] 5000 1000) (gaddK (SKblk [19, 43, 11] 6000 1000) (gaddK (SKblk [19, 43, 11] 7000 1000) (gaddK (SKblk [19, 43, 11] 8000 986) ((0, 0)))))))))) from rfl, blk_19_43_11_0, blk_19_43_11_1, blk_19_43_11_2, blk_19_43_11_3, blk_19_43_11_4, blk_19_43_11_5, blk_19_43_11_6, blk_19_43_11_7, blk_19_43_11_8]
  rfl

theorem blk_3_19_163_0 : SKblk [3, 19, 163] 0 1000 = (126, 68) := by decide +kernel

theorem blk_3_19_163_1 : SKblk [3, 19, 163] 1000 1000 = (-46, -28) := by decide +kernel

theorem blk_3_19_163_2 : SKblk [3, 19, 163] 2000 1000 = (-59, 174) := by decide +kernel

theorem blk_3_19_163_3 : SKblk [3, 19, 163] 3000 1000 = (-47, 62) := by decide +kernel

theorem blk_3_19_163_4 : SKblk [3, 19, 163] 4000 1000 = (5, 38) := by decide +kernel

theorem blk_3_19_163_5 : SKblk [3, 19, 163] 5000 1000 = (16, 68) := by decide +kernel

theorem blk_3_19_163_6 : SKblk [3, 19, 163] 6000 1000 = (30, 128) := by decide +kernel

theorem blk_3_19_163_7 : SKblk [3, 19, 163] 7000 1000 = (97, 14) := by decide +kernel

theorem blk_3_19_163_8 : SKblk [3, 19, 163] 8000 1000 = (-71, 86) := by decide +kernel

theorem blk_3_19_163_9 : SKblk [3, 19, 163] 9000 290 = (-51, -34) := by decide +kernel

theorem SK_3_19_163 : SK [3, 19, 163] = (0, 576) := by
  rw [SK_eq_ch [3, 19, 163] [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 290] (by decide),
    show SKch [3, 19, 163] 0 [1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 290] = gaddK (SKblk [3, 19, 163] 0 1000) (gaddK (SKblk [3, 19, 163] 1000 1000) (gaddK (SKblk [3, 19, 163] 2000 1000) (gaddK (SKblk [3, 19, 163] 3000 1000) (gaddK (SKblk [3, 19, 163] 4000 1000) (gaddK (SKblk [3, 19, 163] 5000 1000) (gaddK (SKblk [3, 19, 163] 6000 1000) (gaddK (SKblk [3, 19, 163] 7000 1000) (gaddK (SKblk [3, 19, 163] 8000 1000) (gaddK (SKblk [3, 19, 163] 9000 290) ((0, 0))))))))))) from rfl, blk_3_19_163_0, blk_3_19_163_1, blk_3_19_163_2, blk_3_19_163_3, blk_3_19_163_4, blk_3_19_163_5, blk_3_19_163_6, blk_3_19_163_7, blk_3_19_163_8, blk_3_19_163_9]
  rfl

end TDLean.Millennium.BSD.MCx
